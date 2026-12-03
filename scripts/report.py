#!/usr/bin/env python3
"""Turn a run's JSON (REALITY_CHECK_JSON) into a score page, a picture, a badge and a short summary.

    python3 scripts/report.py results.json --out DIR [--repo owner/name] [--branch reality-check-results]
                              [--summary FILE] [--state KEY=VALUE ...]

Writes into DIR:
  REALITY-CHECK.md   every target with the theory's answer, grouped by area, with the picture and a tally
  reality-check.svg  one square per target, coloured by how far the theory gets
  badge.json         a shields.io endpoint badge, "Reality Check: N of M"
  state.json         the score and any --state values (the workflow keeps commit ids here)
"""
import argparse
import html
import json
import pathlib
import sys
import urllib.parse

COLOURS = {
    "proved": "#2e7d32", "checked": "#26a69a", "partly": "#f9a825", "borrowed": "#8e6cc0",
    "forcedFit": "#e57357", "notYet": "#b0b0b0", "ruledOut": "#c62828", None: "#e0e0e0",
}
TARGETS_URL = "https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md"


def evidence_of(t):
    return t["answer"]["evidence"] if t["answer"] else None


def svg(data, labels):
    targets, areas = data["targets"], data["areas"]
    cell, gap, left, top = 46, 6, 250, 46
    rows = [(a, [t for t in targets if t["area"] == a["key"]]) for a in areas]
    rows = [r for r in rows if r[1]]
    widest = max(len(ts) for _, ts in rows)
    width = int(left + widest * (cell + gap) + 20)
    height = top + len(rows) * (cell + gap) + 70
    met = sum(t["met"] for t in targets)
    p = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">',
         f'<rect width="{width}" height="{height}" fill="#ffffff"/>',
         f'<text x="20" y="28" font-size="18" font-weight="bold" fill="#222">'
         f'{html.escape(data["theory"])}: {met} of {len(targets)} targets met</text>']
    for r, (area, ts) in enumerate(rows):
        y = top + r * (cell + gap)
        p.append(f'<text x="20" y="{y + cell / 2 + 5}" font-size="14" fill="#222">{html.escape(area["title"])}</text>')
        for c, t in enumerate(ts):
            x = left + c * (cell + gap)
            ev = evidence_of(t)
            word = labels.get(ev, "no answer")
            ring = ' stroke="#111" stroke-width="3"' if t["met"] else ""
            p.append(f'<g><title>{t["id"]} ({html.escape(word)}): {html.escape(t["observed"])}</title>'
                     f'<rect x="{x}" y="{y}" width="{cell}" height="{cell}" rx="6" fill="{COLOURS[ev]}"{ring}/>'
                     f'<text x="{x + cell / 2}" y="{y + cell / 2 + 5}" font-size="13" text-anchor="middle" '
                     f'fill="#111">{t["id"]}</text></g>')
    y = top + len(rows) * (cell + gap) + 24
    x = 20
    for e in data["evidence"]:
        p.append(f'<rect x="{x}" y="{y - 12}" width="14" height="14" rx="3" fill="{COLOURS[e["key"]]}"/>'
                 f'<text x="{x + 20}" y="{y}" font-size="13" fill="#222">{html.escape(e["label"])}</text>')
        x += 30 + 7.2 * len(e["label"])
    p.append(f'<text x="20" y="{y + 28}" font-size="12" fill="#555">Only a target proved in Lean counts as met. '
             f'Targets: github.com/BrennanRPope/reality-check</text>')
    p.append("</svg>")
    return "\n".join(p) + "\n"


def cell_text(s):
    return s.replace("|", "/").replace("\n", " ")


def page(data, labels):
    targets = data["targets"]
    met = sum(t["met"] for t in targets)
    tally = {}
    for t in targets:
        tally[evidence_of(t)] = tally.get(evidence_of(t), 0) + 1
    lines = [
        f"# Reality Check: {data['theory']}",
        "",
        f"**{met} of {len(targets)} targets met.** A target counts only when the theory proves it in Lean "
        f"(and any number it predicts lands in the measured range). The targets and their sources are in "
        f"[TARGETS.md]({TARGETS_URL}). This page is written by Reality Check's workflow on every run.",
        "",
    ]
    if data.get("about"):
        lines += [data["about"], ""]
    lines += [
        "![One square per target, coloured by how far the theory gets](reality-check.svg)",
        "",
        "| How far | Targets |",
        "|---|---|",
    ]
    for e in data["evidence"]:
        if tally.get(e["key"]):
            lines.append(f"| {e['label']} | {tally[e['key']]} |")
    if tally.get(None):
        lines.append(f"| no answer | {tally[None]} |")
    for area in data["areas"]:
        ts = [t for t in targets if t["area"] == area["key"]]
        if not ts:
            continue
        lines += ["", f"## {area['title']}", "", "| Id | What reality shows | How far | Where it stands |", "|---|---|---|---|"]
        for t in ts:
            a = t["answer"]
            note = a["note"] if a else ""
            if a and a["proofs"]:
                note = (note + " " if note else "") + "Lean: " + ", ".join(f"`{n}`" for n in a["proofs"]) + "."
            if a and a["value"] is not None and t["goal"]["kind"] == "interval":
                g = t["goal"]
                note += f" Predicts {a['value']} {g['unit']} (measured range {g['lo']} to {g['hi']})."
            mark = "**met**" if t["met"] else labels.get(evidence_of(t), "no answer")
            lines.append(f"| {t['id']} | {cell_text(t['observed'])} | {mark} | {cell_text(note.strip())} |")
    return "\n".join(lines) + "\n"


def badge(data):
    targets = data["targets"]
    met = sum(t["met"] for t in targets)
    frac = met / len(targets) if targets else 0
    colour = "brightgreen" if frac == 1 else "yellowgreen" if frac >= 0.5 else "yellow" if frac > 0 else "lightgrey"
    return {"schemaVersion": 1, "label": "Reality Check", "message": f"{met} of {len(targets)}", "color": colour}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("results")
    ap.add_argument("--out", required=True)
    ap.add_argument("--repo", default="")
    ap.add_argument("--branch", default="reality-check-results")
    ap.add_argument("--summary", default="")
    ap.add_argument("--state", nargs="*", default=[])
    args = ap.parse_args()
    data = json.loads(pathlib.Path(args.results).read_text(encoding="utf-8"))
    labels = {e["key"]: e["label"] for e in data["evidence"]}
    out = pathlib.Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    met = sum(t["met"] for t in data["targets"])
    total = len(data["targets"])
    (out / "REALITY-CHECK.md").write_text(page(data, labels), encoding="utf-8")
    (out / "reality-check.svg").write_text(svg(data, labels), encoding="utf-8")
    (out / "badge.json").write_text(json.dumps(badge(data)) + "\n", encoding="utf-8")
    state = {"theory": data["theory"], "met": met, "total": total}
    for kv in args.state:
        k, _, v = kv.partition("=")
        state[k] = v
    (out / "state.json").write_text(json.dumps(state, indent=1) + "\n", encoding="utf-8")
    if args.summary:
        lines = [f"## Reality Check: {data['theory']}", "", f"**{met} of {total} targets met.**", ""]
        if args.repo:
            raw = f"https://raw.githubusercontent.com/{args.repo}/{args.branch}/badge.json"
            img = "https://img.shields.io/endpoint?url=" + urllib.parse.quote(raw, safe="")
            pagelink = f"https://github.com/{args.repo}/blob/{args.branch}/REALITY-CHECK.md"
            lines += [f"Full page: {pagelink}", "", "Badge for your README:", "", "```",
                      f"[![Reality Check]({img})]({pagelink})", "```", ""]
        with open(args.summary, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
    print(f"{met} of {total} targets met")


if __name__ == "__main__":
    sys.exit(main())
