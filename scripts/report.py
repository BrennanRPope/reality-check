#!/usr/bin/env python3
"""Turn a run's JSON (REALITY_CHECK_JSON) into a score page, a picture, a badge and a short summary.

    python3 scripts/report.py results.json --out DIR [--repo owner/name] [--branch reality-check-results]
                              [--summary FILE] [--state KEY=VALUE ...]

Writes into DIR:
  REALITY-CHECK.md   every target with the theory's answer, grouped by area, with the picture and a tally
  reality-check.svg  a progress bar split by fit label, then one square per target in its label's colour
  fit-*.svg          small colour swatches the page's table uses
  badge.json         a shields.io endpoint badge, "Reality Check: N of M derived, K choice-free"
  state.json         the score and any --state values (the workflow keeps commit ids here)

A theory is graded on the targets in the domains it declares (docs/DOMAINS.md). The score, the bar and the label
counts are over those targets; the rest are drawn hollow and listed as "outside its domain", with the sheet's own
answer still shown, and the whole-list figure is printed beside the headline. The overlap tier gets its own
section and is never counted.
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
    "outside": "#FFFFFF",
}
OUTSIDE = "Outside its domain"
TEXT_ON = {"derived": "#ffffff", "notInLean": "#ffffff"}
# For run JSON written before fit labels existed: each kind of evidence's label.
EVIDENCE_FIT = {
    "proved": "derived", "established": "notInLean", "input": "input", "checked": "partlyDerived", "partly": "partlyDerived", "adapted": "adapted",
    "forcedFit": "adapted", "borrowed": "unproven", "unproven": "unproven", "notYet": "notYet", "ruledOut": "ruledOut", "notApplicable": "doesNotApply",
}
FORMS = {"S": "structure", "W": "window", "D": "derived number"}


def in_domain(t):
    """Whether the theory is graded on this target (run JSON from before domains existed: always)."""
    return t.get("inDomain", True)


def graded(data):
    """The targets the theory is graded on: the ones in its own domains."""
    return [t for t in data["targets"] if in_domain(t)]


def scope_words(data):
    """The theory's domains in words, with how many of the domains they are."""
    doms = data.get("domains")
    if not doms:
        return ""
    title = {d["key"]: d["title"] for d in doms}
    scope = data.get("scope", [])
    if data.get("unifies"):
        return f"every domain ({len(doms)} of {len(doms)}; it claims to unify everything)"
    if not data.get("declared"):
        return f"every domain ({len(doms)} of {len(doms)}; it declares none, so it is graded on the whole list)"
    names = [title[k] for k in scope]
    names = [names[0]] + [n[0].lower() + n[1:] for n in names[1:]]
    return "; ".join(names) + f" ({len(scope)} of {len(doms)} domains)"


def choice_known(data):
    """Whether the run worked out which proofs do without the axiom of choice (runs from before Dec 22, 2026 didn't)."""
    return bool(data.get("choiceFreeKnown"))


def choice_free(ts):
    """How many of these targets are met without the axiom of choice."""
    return sum(1 for t in ts if t["met"] and t.get("choiceFree"))


def figures(h, where="", choice=False):
    second = f", of which {h['choiceFree']} choice-free" if choice else ""
    return (f"met {h['met']} of {h['of']}{where}{second} · true but not yet in Lean {h['notInLean']} · "
            f"inputs needed {h['inputs']} · ruled out {h['ruledOut']}")


def headline(data):
    """The four figures over the theory's own domains, in order. Only the first is the score."""
    h = data.get("headline")
    if not h:
        met = sum(t["met"] for t in data["targets"])
        return f"Met {met} of {len(data['targets'])}"
    if not data.get("domains"):
        return "M" + figures(h, choice=choice_known(data))[1:]
    where = "across every domain" if len(data.get("scope", [])) == len(data["domains"]) else "in its own domains"
    return "M" + figures(h, " " + where, choice_known(data))[1:]


def whole_list(data):
    """The same four figures over the whole list, labelled as such."""
    w = data.get("wholeList")
    return "Whole list: " + figures(w, choice=choice_known(data)) if w else ""


def choice_words(data):
    """What the second figure means, for the page's opening paragraph."""
    if not choice_known(data):
        return ""
    words = ("\"Choice-free\" counts the met targets whose proofs do without the axiom of choice, so each could in "
             "principle be run to produce what it promises. Lean works it out from the proofs, and it changes nothing "
             "about what is met. ")
    if data.get("logic") == "constructive":
        words += "This theory asks for the strict bar: its sheet is turned down if anything in it uses choice. "
    return words


def overlap_words(data):
    """One line on the overlap tier, shown apart from the score."""
    ov = data.get("overlap") or []
    if not ov:
        return ""
    if not data.get("unifies"):
        return "Overlap tier: not asked (it does not claim to unify everything)"
    labels = {f["key"]: f["label"] for f in fits_of(data)}
    parts = [f"{r['id']} {labels.get(r.get('fit'), 'no answer').lower()}" for r in ov]
    return f"Overlap tier (consistency requirements, not counted): 0 of {len(ov)} met; " + ", ".join(parts)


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


def shown_fit(t):
    """The label a target is drawn with: its fit label inside the theory's domains, "outside" elsewhere."""
    return fit_of(t) if in_domain(t) else "outside"


def fit_counts(data):
    """Targets under each label, over the theory's own domains; the rest are counted under "outside"."""
    count = {}
    for t in data["targets"]:
        count[shown_fit(t)] = count.get(shown_fit(t), 0) + 1
    return count


def bar(x, y, width, height, data):
    """A progress bar over the theory's own domains, split by fit label, in order from derived to not yet."""
    total = len(graded(data)) or 1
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
    met = sum(t["met"] for t in graded(data))
    fits = fits_of(data)
    flabel = {f["key"]: f["label"] for f in fits}
    flabel["outside"] = OUTSIDE
    n_out = len(targets) - len(graded(data))
    where = " in its own domains" if n_out else ""
    title = f'{data["theory"]}: {met} of {len(graded(data))} targets met{where} (derived)'
    if choice_known(data):
        title += f", {choice_free(graded(data))} choice-free"
    width = max(width, int(60 + 9.6 * len(title)))
    p = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
         f'viewBox="0 0 {width} {height}" font-family="Helvetica, Arial, sans-serif">',
         f'<rect width="{width}" height="{height}" fill="#ffffff"/>',
         f'<text x="20" y="28" font-size="18" font-weight="bold" fill="#222">'
         f'{html.escape(title)}</text>',
         f'<text x="20" y="{bar_top + bar_h / 2 + 5}" font-size="14" fill="#222">Progress, by label</text>']
    p += bar(left, bar_top, width - left - 20, bar_h, data)
    for r, (area, ts) in enumerate(rows):
        y = top + r * (cell + gap)
        p.append(f'<text x="20" y="{y + cell / 2 + 5}" font-size="14" fill="#222">{html.escape(area["title"])}</text>')
        for c, t in enumerate(ts):
            x = left + c * (cell + gap)
            fk = shown_fit(t)
            word = flabel.get(fk, "no answer")
            ring = ' stroke="#111" stroke-width="3"' if t["met"] and fk != "outside" else ' stroke="#888" stroke-width="1"'
            if fk == "outside":
                ring = ' stroke="#aaa" stroke-width="1" stroke-dasharray="4 3"'
            ink = "#999" if fk == "outside" else TEXT_ON.get(fk, "#111")
            p.append(f'<g><title>{t["id"]} ({html.escape(word)}): {html.escape(t["observed"])}</title>'
                     f'<rect x="{x}" y="{y}" width="{cell}" height="{cell}" rx="6" fill="{COLOURS[fk]}"{ring}/>'
                     f'<text x="{x + cell / 2}" y="{y + cell / 2 + 5}" font-size="13" text-anchor="middle" '
                     f'fill="{ink}">{t["id"]}</text>'
                     + (f'<circle cx="{x + cell - 8}" cy="{y + 8}" r="3.5" fill="{ink}"/>'
                        if t["met"] and t.get("choiceFree") else "") + '</g>')
    y = top + len(rows) * (cell + gap) + 24
    x = 20
    count = fit_counts(data)
    legend = [(f["key"], f["label"]) for f in fits] + ([("outside", OUTSIDE)] if n_out else [])
    for key, lab in legend:
        text = f'{lab} ({count.get(key, 0)})'
        if x > 20 and x + 20 + 7.2 * len(text) > width - 10:
            x, y = 20, y + 22
        dash = ' stroke-dasharray="3 2"' if key == "outside" else ""
        p.append(f'<rect x="{x}" y="{y - 12}" width="14" height="14" rx="3" fill="{COLOURS[key]}" stroke="#888"{dash}/>'
                 f'<text x="{x + 20}" y="{y}" font-size="13" fill="#222">{html.escape(text)}</text>')
        x += 34 + 7.2 * len(text)
    p.append(f'<text x="20" y="{y + 28}" font-size="12" fill="#555">Only Derived counts: a target fully proved in Lean '
             f'from the theory\'s own starting points. Blues are the theory\'s own; warm colours come from outside.</text>')
    dot = "A dot marks a target met without the axiom of choice. " if choice_free(targets) else ""
    note = dot + "Hollow squares are outside the theory\'s declared domains: not counted for or against it. " if n_out else dot
    p.append(f'<text x="20" y="{y + 48}" font-size="12" fill="#555">{note}Targets: github.com/BrennanRPope/reality-check</text>')
    p[0] = p[0].replace(f'height="{height}"', f'height="{y + 64}"').replace(f'0 0 {width} {height}', f'0 0 {width} {y + 64}')
    p[1] = f'<rect width="{width}" height="{y + 64}" fill="#ffffff"/>'
    p.append("</svg>")
    return "\n".join(p) + "\n"


def cell_text(s):
    return s.replace("|", "/").replace("\n", " ")


DOMAINS_URL = "https://github.com/BrennanRPope/reality-check/blob/main/docs/DOMAINS.md"


def answer_note(t, a):
    """The words beside a target's label: the answer's note, credit, Lean names, number and formula."""
    note = a["note"] if a else ""
    if a and a.get("origin"):
        note = (note + " " if note else "") + f"Originally from {a['origin'].rstrip('.')}."
    if a and a.get("built") and t.get("met"):
        note = (note + " " if note else "") + f"Pieces built: {a['built'].rstrip('.')}."
    if t.get("piecesWrittenIn"):
        why = t.get("weak") or "a derived number's formula is typed in, and Lean checks the arithmetic, not where it came from."
        note = (note + " " if note else "") + (f"*Met in Lean, pieces written in: {why.rstrip('.')}. It counts only "
                                               f"when the answer says where its pieces are built.*")
    if a and a["proofs"]:
        note = (note + " " if note else "") + "Lean: " + ", ".join(f"`{n}`" for n in a["proofs"]) + "."
    if a and a["value"] is not None and t.get("goal", {}).get("kind") == "interval":
        g = t["goal"]
        note += f" Predicts {a['value']} {g['unit']} (measured range {g['lo']} to {g['hi']})."
    for dv in t.get("derivation") or []:
        note += f" Formula: `{dv['formula']}`" + (f" ({dv['note']})." if dv.get("note") else ".")
    if t.get("provisional"):
        note += f" *Provisional target: {t['provisional']}*"
    return note.strip()


def label_word(t, a, flabel, labels):
    """A target's label in words, with the evidence word where it says more."""
    fk = fit_of(t)
    word = flabel.get(fk, "no answer")
    if t.get("met"):
        mark = "" if t.get("choiceFree") is None else ", choice-free" if t["choiceFree"] else ", uses choice"
        return f"**{word}** (met{mark})"
    if a:
        ev_word = labels.get(a["evidence"], a["evidence"])
        if ev_word.lower() != word.lower():
            return f"{word} ({ev_word})"
    return word


def page(data, labels):
    targets = data["targets"]
    fits = fits_of(data)
    flabel = {f["key"]: f["label"] for f in fits}
    count = fit_counts(data)
    doms = data.get("domains") or []
    dtitle = {d["key"]: d["title"] for d in doms}
    scope = data.get("scope", [])
    n_in, n_out = len(graded(data)), len(targets) - len(graded(data))
    lines = [f"# Reality Check: {data['theory']}", ""]
    if doms:
        lines += [
            f"**{headline(data)}.**",
            "",
            f"- **Its domains:** {scope_words(data)}. {n_in} of the {len(targets)} targets are in them"
            + (f"; the other {n_out} are shown as \"outside its domain\" and count neither for nor against it."
               if n_out else "."),
            f"- **{whole_list(data)}.** This is the same sheet against every target, whatever it declares, so "
            f"nothing is hidden.",
            f"- **{overlap_words(data)}.**" if overlap_words(data) else "",
            "",
            f"Only the first figure is the score: a target is met only when the theory proves "
            f"its goal in Lean from its own starting points (for a derived number: a formula in declared measured "
            f"inputs, proved to land in the measured range). On a goal that can be passed by writing the answer into a "
            f"piece (marked weak in TARGETS.md, and every derived number), the answer must also say where its "
            f"pieces are built, or it shows as \"met in Lean, pieces written in\" and doesn't count; Lean can't "
            f"check that sentence, so it is printed for readers to judge. \"True but not yet in Lean\" counts answers the "
            f"published literature derives and nobody has formalized here; \"inputs needed\" counts the measured "
            f"constants the theory takes as given; \"ruled out\" counts where the theory gets it wrong. "
            f"{choice_words(data)}A theory "
            f"is graded on the domains it claims to cover ([how domains work]({DOMAINS_URL})). The targets "
            f"and their sources are in [TARGETS.md]({TARGETS_URL}). This page is written by Reality Check's workflow "
            f"on every run.",
            "",
        ]
        lines = [x for i, x in enumerate(lines) if x or (i and lines[i - 1])]
    else:
        lines += [
            f"**{headline(data)}.** Only the first figure is the score: a target is met only when the theory proves "
            f"its goal in Lean from its own starting points (for a derived number: a formula in declared measured "
            f"inputs, proved to land in the measured range). On a goal that can be passed by writing the answer into a "
            f"piece (marked weak in TARGETS.md, and every derived number), the answer must also say where its "
            f"pieces are built, or it shows as \"met in Lean, pieces written in\" and doesn't count; Lean can't "
            f"check that sentence, so it is printed for readers to judge. \"True but not yet in Lean\" counts answers the "
            f"published literature derives and nobody has formalized here; \"inputs needed\" counts the measured "
            f"constants the theory takes as given; \"ruled out\" counts where the theory gets it wrong. "
            f"{choice_words(data)}The targets "
            f"and their sources are in [TARGETS.md]({TARGETS_URL}). This page is written by Reality Check's workflow "
            f"on every run.",
            "",
        ]
    if data.get("about"):
        lines += [data["about"], ""]
    lines += [
        "![A progress bar split by label, then one square per target in its label's colour](reality-check.svg)",
        "",
        "**Progress, by label" + (", in its own domains" if n_out else "") + ".** "
        "Every answer gets one coloured label for how much of it is the theory's own. "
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
        per = [(sum(1 for t in graded(data) if fit_of(t) == f["key"] and evidence_of(t) == e["key"]), e["label"])
               for e in data["evidence"]]
        detail = ", ".join(f"{k} {lab}" for k, lab in per if k)
        lines.append(f"| {swatch_md(f['key'])} | **{f['label']}** | {n} | {f['means']} | {detail} |")
    if count.get(None):
        lines.append(f"| {swatch_md(None)} | no answer | {count[None]} | | |")
    if n_out:
        lines.append(f"| {swatch_md('outside')} | {OUTSIDE} | {n_out} | not in a domain the theory claims to "
                     f"cover: not counted for or against it | |")
    if doms:
        lines += ["", "## Domains", "",
                  "A theory is graded on the targets in the domains it declares. The count beside each domain is "
                  "how many targets it holds (a target can sit in more than one), so a small declared domain "
                  "shows as a small test.", "",
                  "| Domain | Targets in it | Declared by this theory | Met | Not yet in Lean | Ruled out |",
                  "|---|---|---|---|---|---|"]
        for d in doms:
            here = [t for t in targets if d["key"] in t.get("domains", [])]
            yes = d["key"] in scope
            cells = [str(sum(1 for t in here if fit_of(t) == k)) for k in ("derived", "notInLean", "ruledOut")]
            if not yes:
                cells = ["outside", "outside", "outside"]
            lines.append(f"| {d['title']} | {d['count']} | {'**yes**' if yes else 'no'} | " + " | ".join(cells) + " |")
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
        if doms:
            lines += ["| Id | Domains | What reality shows | Label | Where it stands |", "|---|---|---|---|---|"]
        else:
            lines += ["| Id | What reality shows | Label | Where it stands |", "|---|---|---|---|"]
        for t in ts:
            a = t["answer"]
            note = answer_note(t, a)
            word = label_word(t, a, flabel, labels)
            if in_domain(t):
                cell = f"{swatch_md(fit_of(t))} {word}"
            else:
                cell = f"{swatch_md('outside')} {OUTSIDE}"
                note = (f"Not counted. The sheet's own answer: {word.replace('**', '')}. " + note).strip()
            dom = (", ".join(dtitle.get(k, k) for k in t.get("domains", [])) + " | ") if doms else ""
            lines.append(f"| {t['id']} | {dom}{cell_text(t['observed'])} | {cell} | {cell_text(note)} |")
    ov = data.get("overlap") or []
    if ov and not data.get("unifies"):
        lines += ["", "## Overlap tier", "",
                  "This theory does not claim to unify everything, so it is not asked for the overlap tier: the "
                  f"consistency requirements for where domains meet ({', '.join(r['id'] + ' ' + r['title'][0].lower() + r['title'][1:] for r in ov)}). "
                  f"They are not measurements and are never counted in a score. They are listed in "
                  f"[TARGETS.md]({TARGETS_URL}#overlap-tier-consistency-requirements-not-measurements)."]
    elif ov:
        lines += ["", "## Overlap tier: consistency requirements, not measurements", "",
                  "Where domains meet and data is scarce or absent. **These are not experimental targets and are "
                  "never counted in the score above.** Each is a consistency requirement, and each says what it is "
                  "grounded in. Only a theory that claims to unify everything is asked for them. None has a Lean "
                  "goal yet, so none can be shown as met.", ""]
        lines += ["| Id | Where domains meet | The requirement | Grounded in | Label | Where it stands |",
                  "|---|---|---|---|---|---|"]
        for r in ov:
            a = r.get("answer")
            rr = dict(r, met=False)
            cell = f"{swatch_md(fit_of(rr) if a else None)} {label_word(rr, a, flabel, labels)}"
            note = answer_note({}, a)
            meets = ", ".join(dtitle.get(k, k) for k in r.get("meets", []))
            lines.append(f"| {r['id']} | **{cell_text(r['title'])}** ({meets}) | {cell_text(r['requirement'])} | "
                         f"{cell_text(r['grounded'])} Sources: {cell_text(r['sources'])}. | {cell} | "
                         f"{cell_text(note)} |")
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
    """The badge: met out of the targets in the theory's own domains, saying so when that is not the whole list."""
    targets = graded(data)
    met = sum(t["met"] for t in targets)
    frac = met / len(targets) if targets else 0
    colour = "brightgreen" if frac == 1 else COLOURS["derived"].lstrip("#") if frac > 0 else "lightgrey"
    where = " in its domains" if len(targets) < len(data["targets"]) else ""
    if choice_known(data):
        where += f", {choice_free(targets)} choice-free"
    return {"schemaVersion": 1, "label": "Reality Check", "message": f"{met} of {len(targets)} derived{where}",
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
    met = sum(t["met"] for t in graded(data))
    total = len(graded(data))
    (out / "REALITY-CHECK.md").write_text(page(data, labels), encoding="utf-8")
    (out / "reality-check.svg").write_text(svg(data, labels), encoding="utf-8")
    write_swatches(out)
    (out / "badge.json").write_text(json.dumps(badge(data)) + "\n", encoding="utf-8")
    state = {"theory": data["theory"], "met": met, "total": total,
             "choice_free": choice_free(graded(data)) if choice_known(data) else None,
             "whole_met": sum(t["met"] for t in data["targets"]), "whole_total": len(data["targets"]),
             "domains": data.get("scope", []), "unifies": bool(data.get("unifies"))}
    for kv in args.state:
        k, _, v = kv.partition("=")
        state[k] = v
    (out / "state.json").write_text(json.dumps(state, indent=1) + "\n", encoding="utf-8")
    if args.summary:
        count = fit_counts(data)
        split = ", ".join(f"{f['label']} {count.get(f['key'], 0)}" for f in fits_of(data))
        if count.get("outside"):
            split += f", {OUTSIDE.lower()} {count['outside']}"
        lines = [f"## Reality Check: {data['theory']}", "", f"**{headline(data)}.** {split}.", ""]
        if data.get("domains"):
            lines += [f"Its domains: {scope_words(data)}. {whole_list(data)}."
                      + (f" {overlap_words(data)}." if overlap_words(data) else ""), ""]
        if args.repo:
            raw = f"https://raw.githubusercontent.com/{args.repo}/{args.branch}/badge.json"
            img = "https://img.shields.io/endpoint?url=" + urllib.parse.quote(raw, safe="")
            pagelink = f"https://github.com/{args.repo}/blob/{args.branch}/REALITY-CHECK.md"
            lines += [f"Full page: {pagelink}", "", "Badge for your README:", "", "```",
                      f"[![Reality Check]({img})]({pagelink})", "```", ""]
        with open(args.summary, "a", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
    second = f", of which {choice_free(graded(data))} choice-free" if choice_known(data) else ""
    print(f"{met} of {total} targets met in its own domains (derived){second}")


if __name__ == "__main__":
    sys.exit(main())
