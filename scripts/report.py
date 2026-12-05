#!/usr/bin/env python3
"""Turn a run's JSON (REALITY_CHECK_JSON) into a score page, a picture, a badge and a short summary.

    python3 scripts/report.py results.json --out DIR [--repo owner/name] [--branch reality-check-results]
                              [--summary FILE] [--state KEY=VALUE ...]

Writes into DIR:
  REALITY-CHECK.md   every target with the theory's answer, grouped by area, with the picture and a tally
  reality-check.svg  a progress bar split by fit label, then one square per target in its label's colour
  fit-*.svg          small colour swatches the page's table uses
  badge.json         a shields.io endpoint badge, "Reality Check: N of M derived"
  state.json         the score and any --state values (the workflow keeps commit ids here)
"""
import argparse
import html
import json
import pathlib
import sys
import urllib.parse

# Fit labels, from the theory's own (derived) to taken from elsewhere. Colours are the Okabe-Ito palette, chosen to
# stay distinct with colour blindness: blues for what the theory derives itself, warm colours for what it takes
# from outside, grey for nothing yet. The words are always shown too, so no colour carries meaning alone.
FITS = [
    {"key": "derived", "label": "Derived",
     "means": "fully proved in Lean from the theory's own starting points; the only label that counts"},
    {"key": "notInLean", "label": "Not yet in Lean",
     "means": "true of the theory: derived in the published literature (the answer says where), not yet proved "
              "in Lean here"},
    {"key": "partlyDerived", "label": "Partly derived",
     "means": "some steps are the theory's own (in Lean, or checked by a script); the rest is open"},
    {"key": "input", "label": "Input",
     "means": "a measured constant the theory takes as given, not claimed as a prediction"},
    {"key": "adapted", "label": "Adapted",
     "means": "made to fit: an outside idea reworked into the theory's terms, or a piece chosen to match"},
    {"key": "unproven", "label": "Unproven",
     "means": "leaned on without proof here: another theory's result, data processed through another theory, "
              "or an unproved guess"},
    {"key": "doesNotApply", "label": "Does not apply (refit)",
     "means": "the theory has no such quantity: the number is inferred through another theory's model, and the "
              "answer names the raw data it would refit"},
    {"key": "ruledOut", "label": "Ruled out",
     "means": "the theory gets it wrong: it predicts something outside what was measured"},
    {"key": "notYet", "label": "Not yet", "means": "nothing yet"},
]
COLOURS = {
    "derived": "#0072B2", "notInLean": "#009E73", "partlyDerived": "#56B4E9", "input": "#CC79A7", "adapted": "#F0E442", "unproven": "#E69F00",
    "doesNotApply": "#999999", "ruledOut": "#D55E00", "notYet": "#D4D4D4", None: "#F2F2F2",
}
TEXT_ON = {"derived": "#ffffff", "notInLean": "#ffffff"}
# For run JSON written before fit labels existed: each kind of evidence's label.
EVIDENCE_FIT = {
    "proved": "derived", "established": "notInLean", "input": "input", "checked": "partlyDerived", "partly": "partlyDerived", "adapted": "adapted",
    "forcedFit": "adapted", "borrowed": "unproven", "unproven": "unproven", "notYet": "notYet", "ruledOut": "ruledOut", "notApplicable": "doesNotApply",
}
FORMS = {"S": "structure", "W": "window", "D": "derived number"}


def headline(data):
    """The four figures, in order. Only the first is the score."""
    h = data.get("headline")
    if not h:
        met = sum(t["met"] for t in data["targets"])
        return f"Met {met} of {len(data['targets'])}"
    return (f"Met {h['met']} of {h['of']} · true but not yet in Lean {h['notInLean']} · "
            f"inputs needed {h['inputs']} · ruled out {h['ruledOut']}")


def input_value(i):
    v = str(i["num"]) if i.get("den", 1) == 1 else f"{i['num']}/{i['den']}"
    if i.get("sigma"):
        v += f" ± {i['sigma']}" if i.get("den", 1) == 1 else f" ± {i['sigma']}/{i['den']}"
    return (v + " " + i.get("unit", "")).strip()


TARGETS_URL = "https://github.com/BrennanRPope/reality-check/blob/main/TARGETS.md"


def evidence_of(t):
    return t["answer"]["evidence"] if t["answer"] else None


def fit_of(t):
    """A target's fit label: derived only when met, so the derived count is the score."""
    if "fit" in t:
        return "unproven" if t["fit"] == "borrowed" else t["fit"]
    ev = evidence_of(t)
    if ev is None:
        return None
    if ev == "proved" and not t["met"]:
        return "partlyDerived"
    return EVIDENCE_FIT[ev]


def fits_of(data):
    return data.get("fits") or FITS


def fit_counts(data):
    count = {}
    for t in data["targets"]:
        count[fit_of(t)] = count.get(fit_of(t), 0) + 1
    return count


def bar(x, y, width, height, data):
    """A progress bar split by fit label, in order from derived to not yet."""
    total = len(data["targets"]) or 1
    count = fit_counts(data)
    p = [f'<rect x="{x}" y="{y}" width="{width}" height="{height}" rx="4" fill="{COLOURS[None]}" stroke="#999"/>']
    cx = x
    for f in fits_of(data):
        n = count.get(f["key"], 0)
        if not n:
            continue
        w = width * n / total
        p.append(f'<rect x="{cx:.1f}" y="{y}" width="{w:.1f}" height="{height}" fill="{COLOURS[f["key"]]}">'
                 f'<title>{html.escape(f["label"])}: {n} of {total}</title></rect>')
        if w >= 26:
            p.append(f'<text x="{cx + w / 2:.1f}" y="{y + height / 2 + 5}" font-size="13" text-anchor="middle" '
                     f'fill="{TEXT_ON.get(f["key"], "#111")}">{n}</text>')
        cx += w
    p.append(f'<rect x="{x}" y="{y}" width="{width}" height="{height}" rx="4" fill="none" stroke="#666"/>')
    return p


def swatch(key):
    return (f'<svg xmlns="http://www.w3.org/2000/svg" width="14" height="14" viewBox="0 0 14 14">'
            f'<rect x="0.5" y="0.5" width="13" height="13" rx="3" fill="{COLOURS[key]}" stroke="#666"/></svg>\n')


def swatch_md(key):
    return f"![]({'fit-' + (key or 'none')}.svg)"


def svg(data, labels=None):
    targets, areas = data["targets"], data["areas"]
    cell, gap, left = 46, 6, 250
    bar_top, bar_h = 44, 26
    top = bar_top + bar_h + 34
    rows = [(a, [t for t in targets if t["area"] == a["key"]]) for a in areas]
    rows = [r for r in rows if r[1]]
    widest = max(len(ts) for _, ts in rows)
    width = int(left + widest * (cell + gap) + 20)
    height = top + len(rows) * (cell + gap) + 96
    met = sum(t["met"] for t in targets)
    fits = fits_of(data)
    flabel = {f["key"]: f["label"] for f in fits}
    p = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">',
         f'<rect width="{width}" height="{height}" fill="#ffffff"/>',
         f'<text x="20" y="28" font-size="18" font-weight="bold" fill="#222">'
         f'{html.escape(data["theory"])}: {met} of {len(targets)} targets met (derived)</text>',
         f'<text x="20" y="{bar_top + bar_h / 2 + 5}" font-size="14" fill="#222">Progress, by label</text>']
    p += bar(left, bar_top, width - left - 20, bar_h, data)
    for r, (area, ts) in enumerate(rows):
        y = top + r * (cell + gap)
        p.append(f'<text x="20" y="{y + cell / 2 + 5}" font-size="14" fill="#222">{html.escape(area["title"])}</text>')
        for c, t in enumerate(ts):
            x = left + c * (cell + gap)
            fk = fit_of(t)
            word = flabel.get(fk, "no answer")
            ring = ' stroke="#111" stroke-width="3"' if t["met"] else ' stroke="#888" stroke-width="1"'
            p.append(f'<g><title>{t["id"]} ({html.escape(word)}): {html.escape(t["observed"])}</title>'
                     f'<rect x="{x}" y="{y}" width="{cell}" height="{cell}" rx="6" fill="{COLOURS[fk]}"{ring}/>'
                     f'<text x="{x + cell / 2}" y="{y + cell / 2 + 5}" font-size="13" text-anchor="middle" '
                     f'fill="{TEXT_ON.get(fk, "#111")}">{t["id"]}</text></g>')
    y = top + len(rows) * (cell + gap) + 24
    x = 20
    count = fit_counts(data)
    for f in fits:
        text = f'{f["label"]} ({count.get(f["key"], 0)})'
        p.append(f'<rect x="{x}" y="{y - 12}" width="14" height="14" rx="3" fill="{COLOURS[f["key"]]}" stroke="#888"/>'
                 f'<text x="{x + 20}" y="{y}" font-size="13" fill="#222">{html.escape(text)}</text>')
        x += 34 + 7.2 * len(text)
    p.append(f'<text x="20" y="{y + 28}" font-size="12" fill="#555">Only Derived counts: a target fully proved in Lean '
             f'from the theory\'s own starting points. Blues are the theory\'s own; warm colours come from outside.</text>')
    p.append(f'<text x="20" y="{y + 48}" font-size="12" fill="#555">Targets: github.com/BrennanRPope/reality-check</text>')
    p.append("</svg>")
    return "\n".join(p) + "\n"


def cell_text(s):
    return s.replace("|", "/").replace("\n", " ")


def page(data, labels):
    targets = data["targets"]
    met = sum(t["met"] for t in targets)
    fits = fits_of(data)
    flabel = {f["key"]: f["label"] for f in fits}
    count = fit_counts(data)
    lines = [
        f"# Reality Check: {data['theory']}",
        "",
        f"**{headline(data)}.** Only the first figure is the score: a target is met only when the theory proves "
        f"its goal in Lean from its own starting points (for a derived number: a formula in declared measured "
        f"inputs, proved to land in the measured range). \"True but not yet in Lean\" counts answers the "
        f"published literature derives and nobody has formalized here; \"inputs needed\" counts the measured "
        f"constants the theory takes as given; \"ruled out\" counts where the theory gets it wrong. The targets "
        f"and their sources are in [TARGETS.md]({TARGETS_URL}). This page is written by Reality Check's workflow "
        f"on every run.",
        "",
    ]
    if data.get("about"):
        lines += [data["about"], ""]
    lines += [
        "![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)",
        "",
        "**Progress, by label.** Every answer gets one coloured label for how much of it is the theory's own. "
        "The score counts only Derived; the rest show how far along each journey is. An idea that came from "
        "another theory counts as Derived once it is proved in Lean from this theory's own starting points, "
        "and keeps a credit note saying where it came from; it stays Unproven while it is put in by hand or "
        "rests on outside results.",
        "",
        "| | Label | Targets | Means | Answers |",
        "|---|---|---|---|---|",
    ]
    for f in fits:
        n = count.get(f["key"], 0)
        per = [(sum(1 for t in targets if fit_of(t) == f["key"] and evidence_of(t) == e["key"]), e["label"])
               for e in data["evidence"]]
        detail = ", ".join(f"{k} {lab}" for k, lab in per if k)
        lines.append(f"| {swatch_md(f['key'])} | **{f['label']}** | {n} | {f['means']} | {detail} |")
    if count.get(None):
        lines.append(f"| {swatch_md(None)} | no answer | {count[None]} | | |")
    if data.get("inputs"):
        lines += ["", "## Declared inputs", "",
                  "Measured constants this theory takes as given. A derived number may use them; it may not use the "
                  "target's own measurement.", "",
                  "| Name | Value | Source | Used by |", "|---|---|---|---|"]
        for i in data["inputs"]:
            lines.append(f"| `{i['name']}` | {cell_text(input_value(i))} | {cell_text(i.get('source', ''))} | "
                         f"{', '.join(i.get('usedBy', []))} |")
    for area in data["areas"]:
        ts = [t for t in targets if t["area"] == area["key"]]
        if not ts:
            continue
        lines += ["", f"## {area['title']}", ""]
        if area["key"] == "numbers":
            lines += ["Numbers no theory yet predicts; taking one as an input is not a failure.", ""]
        lines += ["| Id | What reality shows | Label | Where it stands |", "|---|---|---|---|"]
        for t in ts:
            a = t["answer"]
            note = a["note"] if a else ""
            if a and a.get("origin"):
                note = (note + " " if note else "") + f"Originally from {a['origin'].rstrip('.')}."
            if a and a["proofs"]:
                note = (note + " " if note else "") + "Lean: " + ", ".join(f"`{n}`" for n in a["proofs"]) + "."
            if a and a["value"] is not None and t["goal"]["kind"] == "interval":
                g = t["goal"]
                note += f" Predicts {a['value']} {g['unit']} (measured range {g['lo']} to {g['hi']})."
            for dv in t.get("derivation") or []:
                note += f" Formula: `{dv['formula']}`" + (f" ({dv['note']})." if dv.get("note") else ".")
            if t.get("provisional"):
                note += f" *Provisional target: {t['provisional']}*"
            fk = fit_of(t)
            word = flabel.get(fk, "no answer")
            if t["met"]:
                word = f"**{word}** (met)"
            elif a:
                ev_word = labels.get(evidence_of(t), evidence_of(t))
                if ev_word.lower() != word.lower():
                    word = f"{word} ({ev_word})"
            lines.append(f"| {t['id']} | {cell_text(t['observed'])} | {swatch_md(fk)} {word} | {cell_text(note.strip())} |")
    if data.get("retired"):
        lines += ["", "## Merged targets (not counted)", "", "| Id | What was observed | What happened |",
                  "|---|---|---|"]
        for r in data["retired"]:
            lines.append(f"| {r['id']} | {cell_text(r['observed'])} | {cell_text(r['why'])} |")
    return "\n".join(lines) + "\n"


def write_swatches(out):
    for key in COLOURS:
        (out / f"fit-{key or 'none'}.svg").write_text(swatch(key), encoding="utf-8")


def badge(data):
    targets = data["targets"]
    met = sum(t["met"] for t in targets)
    frac = met / len(targets) if targets else 0
    colour = "brightgreen" if frac == 1 else COLOURS["derived"].lstrip("#") if frac > 0 else "lightgrey"
    return {"schemaVersion": 1, "label": "Reality Check", "message": f"{met} of {len(targets)} derived",
            "color": colour}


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
    write_swatches(out)
    (out / "badge.json").write_text(json.dumps(badge(data)) + "\n", encoding="utf-8")
    state = {"theory": data["theory"], "met": met, "total": total}
    for kv in args.state:
        k, _, v = kv.partition("=")
        state[k] = v
    (out / "state.json").write_text(json.dumps(state, indent=1) + "\n", encoding="utf-8")
    if args.summary:
        count = fit_counts(data)
        split = ", ".join(f"{f['label']} {count.get(f['key'], 0)}" for f in fits_of(data))
        lines = [f"## Reality Check: {data['theory']}", "", f"**{headline(data)}.** {split}.", ""]
        if args.repo:
            raw = f"https://raw.githubusercontent.com/{args.repo}/{args.branch}/badge.json"
            img = "https://img.shields.io/endpoint?url=" + urllib.parse.quote(raw, safe="")
            pagelink = f"https://github.com/{args.repo}/blob/{args.branch}/REALITY-CHECK.md"
            lines += [f"Full page: {pagelink}", "", "Badge for your README:", "", "```",
                      f"[![Reality Check]({img})]({pagelink})", "```", ""]
        with open(args.summary, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
    print(f"{met} of {total} targets met (derived)")


if __name__ == "__main__":
    sys.exit(main())
