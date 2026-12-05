#!/usr/bin/env python3
"""Compare several theories side by side from their run JSON (REALITY_CHECK_JSON).

    python3 scripts/compare.py a.json b.json ... --out DIR [--summary FILE]

Writes DIR/compare.md (a table: targets met, then how many answers carry each fit label) and DIR/compare.svg
(one progress bar per theory, split by fit label, from derived to not yet). scripts/theory_pages.py uses the same pieces.
"""
import argparse
import html
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from report import COLOURS, TEXT_ON, fit_of, fits_of  # noqa: E402


def tally(runs):
    """Rows of (name, met, total, counts by fit label), the labels any row uses, and their words."""
    keys = [f["key"] for f in fits_of(runs[0])] + [None]
    labels = {f["key"]: f["label"] for f in fits_of(runs[0])}
    labels[None] = "no answer"
    rows = []
    for d in runs:
        count = {k: 0 for k in keys}
        for t in d["targets"]:
            count[fit_of(t)] += 1
        rows.append((d["theory"], sum(t["met"] for t in d["targets"]), len(d["targets"]), count,
                     (d.get("headline") or {}).get("inputs", 0)))
    shown = [k for k in keys if any(r[3][k] for r in rows)]
    return rows, shown, labels


def table(rows, shown, labels, links=None):
    md = ["| Theory | Met (derived) | Inputs needed | " + " | ".join(labels[k] for k in shown) + " |",
          "|---|---|---|" + "---|" * len(shown)]
    for i, (name, met, total, count, inputs) in enumerate(rows):
        cell = f"[{name}]({links[i]})" if links else name
        md.append(f"| {cell} | **{met} of {total}** | {inputs} | " + " | ".join(str(count[k]) for k in shown) + " |")
    return "\n".join(md) + "\n"


def chart(rows, shown, labels):
    left = int(40 + 7.6 * max(len(f'{r[0]} ({r[1]} met)') for r in rows))
    barw, rowh, top = 560, 40, 50
    h = top + rowh * len(rows) + 60
    w = left + barw + 30
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" '
         f'font-family="Helvetica, Arial, sans-serif"><rect width="{w}" height="{h}" fill="#fff"/>',
         '<text x="20" y="30" font-size="17" font-weight="bold" fill="#222">Reality Check: progress by label, per theory'
         '</text>']
    for i, (name, met, total, count, _) in enumerate(rows):
        y = top + i * rowh
        s.append(f'<text x="20" y="{y + 22}" font-size="14" fill="#222">{html.escape(name)} ({met} met)</text>')
        x = left
        for k in shown:
            if count[k]:
                bw = barw * count[k] / total
                s.append(f'<rect x="{x:.1f}" y="{y + 6}" width="{bw:.1f}" height="24" fill="{COLOURS[k]}">'
                         f'<title>{labels[k]}: {count[k]}</title></rect>')
                if bw >= 24:
                    s.append(f'<text x="{x + bw / 2:.1f}" y="{y + 23}" font-size="12" text-anchor="middle" '
                             f'fill="{TEXT_ON.get(k, "#111")}">{count[k]}</text>')
                x += bw
    y = top + rowh * len(rows) + 22
    x = 20
    for k in shown:
        s.append(f'<rect x="{x}" y="{y - 12}" width="14" height="14" rx="3" fill="{COLOURS[k]}" stroke="#888"/>'
                 f'<text x="{x + 20}" y="{y}" font-size="13" fill="#222">{html.escape(labels[k])}</text>')
        x += 30 + 7.2 * len(labels[k])
    s.append(f'<text x="20" y="{y + 28}" font-size="12" fill="#555">Only Derived counts: a target fully proved in Lean from the theory\'s own starting points.</text></svg>')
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
