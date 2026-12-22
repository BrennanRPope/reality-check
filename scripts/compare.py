#!/usr/bin/env python3
"""Compare several theories side by side from their run JSON (REALITY_CHECK_JSON).

    python3 scripts/compare.py a.json b.json ... --out DIR [--summary FILE]

Writes DIR/compare.md (a table: targets met, then how many answers carry each fit label) and DIR/compare.svg
(one progress bar per theory, split by fit label, from derived to not yet). scripts/theory_pages.py uses the same pieces.

Each theory is graded on the targets in its own declared domains (docs/DOMAINS.md): its bar and its label counts
are over those, the number of domains and of targets in them is shown beside the score, and the whole-list figure
has its own column so nothing is hidden.
"""
import argparse
import html
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from report import COLOURS, OUTSIDE, TEXT_ON, choice_free, choice_known, graded, overlap_words, shown_fit, fits_of  # noqa: E402


def domain_cell(d):
    """A theory's declared domains in a few words, with how many of the domains they are."""
    doms = d.get("domains") or []
    if not doms:
        return ""
    if d.get("unifies"):
        return f"all {len(doms)} (claims to unify)"
    if not d.get("declared"):
        return f"all {len(doms)} (none declared)"
    title = {x["key"]: x["title"].lower() for x in doms}
    scope = d.get("scope", [])
    if len(scope) == len(doms):
        return f"all {len(doms)}"
    return f"{len(scope)} of {len(doms)}: " + "; ".join(title[k] for k in scope)


def tally(runs):
    """Rows (one dict per theory: name, met and total in its own domains, whole-list met and total, counts by fit
    label in its own domains, inputs, domains, overlap), the labels any row uses, and their words."""
    keys = [f["key"] for f in fits_of(runs[0])] + [None, "outside"]
    labels = {f["key"]: f["label"] for f in fits_of(runs[0])}
    labels[None] = "no answer"
    labels["outside"] = OUTSIDE
    rows = []
    for d in runs:
        count = {k: 0 for k in keys}
        for t in d["targets"]:
            count[shown_fit(t)] += 1
        ov = overlap_words(d)
        rows.append({"name": d["theory"], "met": sum(t["met"] for t in graded(d)), "total": len(graded(d)),
                     "choice_free": str(choice_free(graded(d))) if choice_known(d) else "not worked out",
                     "whole_met": sum(t["met"] for t in d["targets"]), "whole_total": len(d["targets"]),
                     "count": count, "inputs": (d.get("headline") or {}).get("inputs", 0),
                     "domains": domain_cell(d), "unifies": bool(d.get("unifies")),
                     "overlap": ov.split("; ", 1)[1] if d.get("unifies") and "; " in ov else "not asked"})
    shown = [k for k in keys if any(r["count"][k] for r in rows)]
    return rows, shown, labels


def table(rows, shown, labels, links=None):
    md = ["| Theory | Domains it declares | Met in its own domains | Of those, choice-free | Whole list | Inputs needed | "
          + " | ".join(labels[k] for k in shown) + " | Overlap tier (not counted) |",
          "|---|---|---|---|---|---|" + "---|" * len(shown) + "---|"]
    for i, r in enumerate(rows):
        cell = f"[{r['name']}]({links[i]})" if links else r["name"]
        md.append(f"| {cell} | {r['domains']} | **{r['met']} of {r['total']}** | {r['choice_free']} | {r['whole_met']} of "
                  f"{r['whole_total']} | {r['inputs']} | " + " | ".join(str(r["count"][k]) for k in shown)
                  + f" | {r['overlap']} |")
    return "\n".join(md) + "\n"


def chart(rows, shown, labels):
    """One bar per theory over the whole list: its own domains split by label, the rest hollow."""
    left = int(40 + 7.6 * max(len(f'{r["name"]} ({r["met"]} of {r["total"]})') for r in rows))
    barw, rowh, top = 560, 40, 62
    h = top + rowh * len(rows) + 82
    w = left + barw + 30
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" '
         f'font-family="Helvetica, Arial, sans-serif"><rect width="{w}" height="{h}" fill="#fff"/>',
         '<text x="20" y="30" font-size="17" font-weight="bold" fill="#222">Reality Check: progress by label, per theory'
         '</text>',
         '<text x="20" y="50" font-size="12" fill="#555">Beside each name: targets met, out of the targets in the '
         'domains the theory declares. The bar is the whole list.</text>']
    for i, r in enumerate(rows):
        y = top + i * rowh
        s.append(f'<text x="20" y="{y + 22}" font-size="14" fill="#222">{html.escape(r["name"])} '
                 f'({r["met"]} of {r["total"]})</text>')
        x = left
        for k in shown:
            n = r["count"][k]
            if n:
                bw = barw * n / r["whole_total"]
                dash = ' stroke="#aaa" stroke-dasharray="4 3"' if k == "outside" else ""
                s.append(f'<rect x="{x:.1f}" y="{y + 6}" width="{bw:.1f}" height="24" fill="{COLOURS[k]}"{dash}>'
                         f'<title>{labels[k]}: {n}</title></rect>')
                if bw >= 24:
                    ink = "#999" if k == "outside" else TEXT_ON.get(k, "#111")
                    s.append(f'<text x="{x + bw / 2:.1f}" y="{y + 23}" font-size="12" text-anchor="middle" '
                             f'fill="{ink}">{n}</text>')
                x += bw
    y = top + rowh * len(rows) + 22
    x = 20
    for k in shown:
        if x > 20 and x + 20 + 7.2 * len(labels[k]) > w - 10:
            x, y = 20, y + 22
        dash = ' stroke-dasharray="3 2"' if k == "outside" else ""
        s.append(f'<rect x="{x}" y="{y - 12}" width="14" height="14" rx="3" fill="{COLOURS[k]}" stroke="#888"{dash}/>'
                 f'<text x="{x + 20}" y="{y}" font-size="13" fill="#222">{html.escape(labels[k])}</text>')
        x += 30 + 7.2 * len(labels[k])
    s.append(f'<text x="20" y="{y + 28}" font-size="12" fill="#555">Only Derived counts: a target fully proved in Lean from the theory\'s own starting points. Hollow: outside the theory\'s declared domains, not counted.</text></svg>')
    return "\n".join(s) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="+")
    ap.add_argument("--out", required=True)
    ap.add_argument("--summary", default="")
    args = ap.parse_args()
    runs = [json.loads(pathlib.Path(p).read_text(encoding="utf-8")) for p in args.results]
    rows, shown, labels = tally(runs)
    md = table(rows, shown, labels)
    out = pathlib.Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "compare.md").write_text(md, encoding="utf-8")
    (out / "compare.svg").write_text(chart(rows, shown, labels), encoding="utf-8")
    if args.summary:
        with open(args.summary, "a", encoding="utf-8") as f:
            f.write("## Theories side by side\n\n" + md)
    print(md, end="")


if __name__ == "__main__":
    main()
