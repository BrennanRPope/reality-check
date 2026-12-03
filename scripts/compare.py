#!/usr/bin/env python3
"""Compare several theories side by side from their run JSON (REALITY_CHECK_JSON).

    python3 scripts/compare.py a.json b.json ... --out DIR [--summary FILE]

Writes DIR/compare.md (a table: targets met, then how many answers at each level) and DIR/compare.svg (one bar
per theory, split by how far it gets on each target).
"""
import argparse
import html
import json
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from report import COLOURS, evidence_of  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results", nargs="+")
    ap.add_argument("--out", required=True)
    ap.add_argument("--summary", default="")
    args = ap.parse_args()
    runs = [json.loads(pathlib.Path(p).read_text(encoding="utf-8")) for p in args.results]
    evs = runs[0]["evidence"]
    keys = [e["key"] for e in evs] + [None]
    labels = {e["key"]: e["label"] for e in evs}
    labels[None] = "no answer"
    rows = []
    for d in runs:
        count = {k: 0 for k in keys}
        for t in d["targets"]:
            count[evidence_of(t)] += 1
        rows.append((d["theory"], sum(t["met"] for t in d["targets"]), len(d["targets"]), count))
    shown = [k for k in keys if any(r[3][k] for r in rows)]
    md = ["| Theory | Met | " + " | ".join(labels[k] for k in shown) + " |", "|---|---|" + "---|" * len(shown)]
    for name, met, total, count in rows:
        md.append(f"| {name} | **{met} of {total}** | " + " | ".join(str(count[k]) for k in shown) + " |")
    out = pathlib.Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    (out / "compare.md").write_text("\n".join(md) + "\n", encoding="utf-8")
    left, barw, rowh, top = 300, 600, 40, 50
    h = top + rowh * len(rows) + 60
    w = left + barw + 30
    s = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" '
         f'font-family="Helvetica, Arial, sans-serif"><rect width="{w}" height="{h}" fill="#fff"/>',
         '<text x="20" y="30" font-size="17" font-weight="bold" fill="#222">Reality Check: how far each theory gets'
         '</text>']
    for i, (name, met, total, count) in enumerate(rows):
        y = top + i * rowh
        s.append(f'<text x="20" y="{y + 22}" font-size="14" fill="#222">{html.escape(name)} ({met} met)</text>')
        x = left
        for k in shown:
            if count[k]:
                bw = barw * count[k] / total
                s.append(f'<rect x="{x:.1f}" y="{y + 6}" width="{bw:.1f}" height="24" fill="{COLOURS[k]}">'
                         f'<title>{labels[k]}: {count[k]}</title></rect>')
                x += bw
    y = top + rowh * len(rows) + 22
    x = 20
    for k in shown:
        s.append(f'<rect x="{x}" y="{y - 12}" width="14" height="14" rx="3" fill="{COLOURS[k]}"/>'
                 f'<text x="{x + 20}" y="{y}" font-size="13" fill="#222">{html.escape(labels[k])}</text>')
        x += 30 + 7.2 * len(labels[k])
    s.append(f'<text x="20" y="{y + 28}" font-size="12" fill="#555">Only a target proved in Lean counts as met.</text></svg>')
    (out / "compare.svg").write_text("\n".join(s) + "\n", encoding="utf-8")
    if args.summary:
        with open(args.summary, "a", encoding="utf-8") as f:
            f.write("## Theories side by side\n\n" + "\n".join(md) + "\n")
    print("\n".join(md))


if __name__ == "__main__":
    main()
