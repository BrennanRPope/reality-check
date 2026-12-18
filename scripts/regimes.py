#!/usr/bin/env python3
"""Write docs/REGIMES.md and docs/regimes-grid.svg: every target placed on a grid of regimes of nature.

    python3 scripts/regimes.py          # rewrite both files
    python3 scripts/regimes.py --check  # fail if either is out of date (CI runs this)

The targets, their domains and the overlap tier are read from the Lean lists through scripts/targets_md.py, and
each sample sheet's declared domains and met targets are read from Theories/. The placements (which cell each
target sits in, and why) are data in this file: PLACE below. The script fails if a counted target or an overlap
requirement has no placement, or if a placement names something that isn't on the list. Standard library only.
This is documentation and a picture: it changes no target, goal or score.
"""
import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import targets_md  # noqa: E402

ROOT = targets_md.ROOT
OUT_MD = ROOT / "docs" / "REGIMES.md"
OUT_SVG = ROOT / "docs" / "regimes-grid.svg"

# The cells: (key, short label, title, what it is in a few words). The first eight are the corners of the cube.
CELLS = [
    ("0", "none", "Slow, classical, no gravity", "everyday motion; none of c, ħ, G"),
    ("c", "c", "c matters, classical, no gravity", "near light speed; fields and light"),
    ("G", "G", "Slow, classical, gravity", "falling, orbits, weak gravity"),
    ("cG", "c G", "c matters, classical, gravity", "light and clocks in gravity; waves"),
    ("h", "ħ", "Slow, quantum, no gravity", "atoms, single quanta, interference"),
    ("ch", "c ħ", "c matters, quantum, no gravity", "particles made, destroyed, decaying"),
    ("hG", "ħ G", "Slow, quantum, gravity", "quantum matter falling in gravity"),
    ("chG", "c ħ G", "c matters, quantum, gravity", "black hole insides; first instant"),
    ("N", "many", "Many bodies: heat and number", "entropy, heat, statistics (Boltzmann's k)"),
    ("U", "cosmos", "The whole universe: cosmic size", "the sky as a whole; the horizon scale"),
]
CELL = {c[0]: c for c in CELLS}

# Every counted target and overlap requirement: its cell or cells, and a reason where the placement is a
# judgment call (empty where the experiment's regime is plain).
PLACE = {
    "M1": (["ch"], ""),
    "M2": (["ch"], "Nuclei at rest, but the decay is a weak-force process that makes a fast electron and a "
                   "neutrino. The chance element alone would put it in ħ."),
    "M4": (["h"], "Bulk gas in a resonator and slow neutrons in a beam: slow, and what is counted is charge in "
                  "whole steps on atoms and neutrons. The reading about quarks belongs to M10."),
    "M5": (["h"], ""),
    "M6": (["h"], ""),
    "M7": (["h"], "Cold atoms are slow. The two-photon test uses light, but light's speed plays no part in "
                  "the result, so it is not counted as a c test."),
    "M8": (["ch"], "The trap holds a slow antiproton, but antiprotons exist only by making pairs at energies "
                   "above their rest mass, so the experiment sits on an accelerator."),
    "M9": (["ch"], ""),
    "M10": (["ch"], ""),
    "M11": (["ch"], "Laser spectroscopy of an atom, but the atom is made with a muon beam and the measured shift "
                    "(the Lamb shift) is zero without c."),
    "M14": (["ch"], "Neutrinos made in the Sun's core and caught one at a time: particles made and destroyed, "
                    "moving at very nearly c. The Sun's size and density matter, but its gravity does not."),
    "M15": (["ch"], "Slow neutrons, but the decay is a weak-force process that makes an electron and a neutrino, as "
                    "in M2."),
    "M16": (["ch"], "Read from masses at rest, but a binding energy is a mass difference times c², and the strong "
                    "force behind it needs ħ."),
    "M17": (["0"], "Slow alpha particles and a classical count. The scattering law that fits it holds no ħ and no "
                   "c, though the nucleus it reveals is a quantum object."),
    "M18": (["h"], "Inner electrons of slow atoms; the step holds ħ through the Rydberg frequency and needs no c at "
                   "this precision."),
    "M19": (["h"], "Slow electrons in atoms; the periods come from ħ and the exclusion of identical electrons, not "
                   "from c."),
    "M20": (["N"], "Bulk gases: the whole numbers come from counting very many molecules in equal volumes."),
    "M21": (["ch"], "Slow electrons, but at this precision the value holds relativistic and radiative corrections "
                    "that are zero without c."),
    "M22": (["ch"], "Slow nuclei and electrons, but at this precision the value holds relativistic and radiative "
                    "corrections that are zero without c."),
    "M23": (["N"], ""),
    "M24": (["h", "N"], "A crystal is very many atoms at a temperature, and its spacing is set by ħ and the "
                        "electron's charge and mass, with no c."),
    "M25": (["h", "N"], "As M24: a property of very many atoms, set by ħ and no c."),
    "M26": (["h", "N"], "As M24: a property of very many atoms, set by ħ and no c."),
    "M27": (["N"], ""),
    "M28": (["h", "N"], "As M24: a crystal sheet whose bonds are set by ħ."),
    "M29": (["N"], ""),
    "M12": (["U"], "Read from the sky as a whole (the afterglow and primordial deuterium). The cause lies in "
                   "c ħ, but no experiment there measures it."),
    "M13": (["ch"], ""),
    "F1": (["c"], "The 1/r² test is a slow laboratory one. The target also says light is the field's wave at a "
                  "speed fixed by the force constants, which is a statement about c with no ħ in it."),
    "F2": (["ch"], ""),
    "F3": (["ch"], ""),
    "F4": (["ch"], ""),
    "F5": (["ch"], ""),
    "F6": (["ch"], ""),
    "F7": (["ch"], "Slow neutrons, but the bound tests the mismatch of matter and antimatter in the strong force, a "
                   "particle-physics question."),
    "F8": (["ch"], "Slow molecules, but the bound tests particles' self-energy loops, which are zero without c."),
    "F9": (["ch"], "Slow plates, but the pull per area holds both ħ and c."),
    "G1": (["G"], ""),
    "G2": (["G"], ""),
    "G3": (["cG"], ""),
    "G4": (["cG"], "A slow planet, but the measured excess is of order GM/rc² and vanishes without c."),
    "G5": (["cG"], "The satellites are slow and the clocks are atomic, but the shift measured is ΔU/c², and the "
                   "atoms serve only as clocks."),
    "G6": (["cG"], ""),
    "G7": (["cG"], ""),
    "G8": (["cG"], ""),
    "G9": (["G"], "Slow gas in weak gravity at the size of a galaxy. That is far below the whole universe, so it "
                  "is not placed in the cosmic box, though its domain tags include cosmology."),
    "G10": (["cG"], ""),
    "G11": (["cG"], ""),
    "G12": (["cG"], "Slow satellite, but the turning is of order GM/rc² and vanishes without c."),
    "G13": (["hG"], "Slow neutrons, and the phase measured holds ħ and g together: 2π·λ·m²·g·A/h². Nothing in it "
                    "needs c."),
    "G14": (["hG"], "Neutrons slower than a walking pace. The height of the lowest state is set by ħ, g and the "
                    "neutron's mass."),
    "G15": (["cG"], "Slow bodies, but the binding energy tested is a mass of order GM²/(rc²)."),
    "G16": (["cG"], "Slow orbits, but the binding energy tested is a large fraction of the neutron star's mass c²."),
    "G17": (["cG"], ""),
    "G18": (["cG"], ""),
    "G19": (["cG"], ""),
    "G20": (["cG"], ""),
    "G21": (["G"], "Slow planets in weak gravity; the field tested is Newtonian in form."),
    "G22": (["cG"], ""),
    "G23": (["cG"], ""),
    "G24": (["cG"], ""),
    "G25": (["G"], "As G9: slow gas in weak gravity at the size of galaxies."),
    "G26": (["G"], ""),
    "G27": (["cG"], "As G15: slow bodies, but the binding energy tested is a mass of order GM²/(rc²)."),
    "G28": (["G"], "What drifts would be G itself, read from slow planets."),
    "G29": (["cG"], ""),
    "G30": (["cG"], ""),
    "G31": (["cG"], ""),
    "G32": (["cG", "U"], "Light bent by a cluster of galaxies, at a size near the universe's."),
    "L1": (["c"], "The source is a fast pion, but what is measured is a speed, with no quantum effect in it."),
    "L2": (["c"], ""),
    "L3": (["c", "ch"], "Three directions come from the classical inverse-square tests; the rotation left by two "
                        "boosts is read from the spin–orbit splitting in atoms, which needs c and ħ."),
    "L4": (["c"], "Neutrinos are particles, but the result is a race against light over 160,000 light years."),
    "L5": (["c"], "Fast ions and stored muons used as clocks; the slowing itself has no ħ in it."),
    "L7": (["ch"], "The statement is about c alone, but it was measured on nuclei, with gamma rays counted one "
                   "wavelength at a time."),
    "L8": (["c"], ""),
    "Q1": (["h"], ""),
    "Q2": (["h"], "The electrons are quick, but their speed plays no part in the fringes."),
    "Q3": (["h"], "Single photons; light's speed plays no part in the result."),
    "Q5": (["h"], "Photons and trapped spins; light's speed matters only for closing the signalling loophole."),
    "Q6": (["h"], ""),
    "Q7": (["h"], "The goal tests the series 1 − 1/n², which holds without c. The fine corrections would be c ħ."),
    "Q8": (["ch"], "A slow electron in a trap, but the anomaly measured is zero without c: it comes from the "
                   "electron making and taking back light."),
    "Q9": (["h"], ""),
    "Q10": (["h"], ""),
    "Q11": (["ch"], ""),
    "Q12": (["h", "N"], "Slow electrons, and the step holds ħ and no c in SI units (the paper writes hc/2e in "
                        "Gaussian units). It shows only because very many electrons pair up and act as one "
                        "state, so it also sits in the many-body box."),
    "Q13": (["h"], ""),
    "Q14": (["ch"], ""),
    "Q15": (["h"], ""),
    "Q16": (["h"], "Single photons; light's speed plays no part in the result, as in Q3."),
    "Q17": (["ch"], "A slow atom, but the shift comes from the electron making and taking back light and is zero "
                    "without c."),
    "Q18": (["ch"], "Q7's ratios hold without c; the absolute frequency to 15 digits needs relativity and radiative "
                    "corrections."),
    "Q19": (["h", "N"], "As Q12: slow electrons, and very many of them acting as one state."),
    "Q20": (["h", "N"], "As Q12: slow electrons acting as one state."),
    "Q21": (["h"], ""),
    "Q22": (["h"], "As Q2: the electrons are quick, but their speed plays no part in the angles."),
    "T2": (["N"], ""),
    "T3": (["N"], "One bead, but in a bath of very many molecules at a temperature; the result is in units of kT."),
    "T4": (["h", "ch"], "Molecule interference and spin echoes are slow quantum tests; the kaon bound is a "
                        "particle test. Spin echoes use very many spins, but what is reversed is each spin's own "
                        "motion, so it is not placed in the many-body box. Placing it there would turn that box "
                        "to \"has met targets\" through quantum mechanics' proof of T4."),
    "T5": (["N", "h"], "A heat capacity is a property of very many atoms at a temperature. What is measured is how "
                       "far it falls below the classical value, which is zero without ħ."),
    "T6": (["N", "ch"], "Heat radiation in balance at a temperature; the constant holds ħ and c."),
    "C1": (["ch"], "Tested event by event in the scattering of X-ray quanta off electrons, and by weighing "
                   "nuclei. The statement holds in every cell; the cited measurements are here."),
    "C2": (["ch"], "As C1: tested event by event in Compton scattering."),
    "C3": (["0"], "A rod on a fibre and a plate turned by light: slow, large, classical measurements. What turns "
                  "them (electron spin, polarized light) reaches into ħ and c."),
    "C4": (["ch"], ""),
    "K1": (["U"], ""),
    "K2": (["U"], ""),
    "K3": (["U", "N"], "The whole sky, and a blackbody: heat radiation in balance."),
    "K4": (["U"], "Read from old gas clouds across the sky. The nuclear reactions behind it are c ħ and thermal."),
    "K5": (["U"], ""),
    "K6": (["U"], ""),
    "K7": (["U"], "Gas in one galaxy, but what is read is the temperature of the radiation that fills all of "
                  "space, at an earlier time."),
    "K8": (["U"], ""),
    "K9": (["ch", "U"], "The constant holds c and ħ; it is read across most of the universe's age."),
    "K10": (["U"], ""),
    "N1": (["h"], "Slow atoms kicked by single photons in an atom interferometer. The constant itself contains "
                  "c, and a little c ħ theory is used on the way."),
    "N2": (["h"], "Single slow ions in a trap. The number is a property of particles, measured without making "
                  "or destroying any."),
    "N3": (["ch"], "Spectroscopy of muonium, an atom made with a muon beam that lives two microseconds."),
    "N4": (["G"], "The number compares gravity with the electric force between protons, but what is measured is "
                  "G, with slow masses on a balance."),
    "N5": (["U"], ""),
    "N6": (["ch"], ""),
    "O1": (["chG"], ""),
    "O2": (["chG", "U"], "The first instant is all three constants at once, and it is the whole universe."),
    "O3": (["chG", "N"], "An entropy, so it is also a count of very many states."),
}

# One short code per sample sheet, in the order of theory-pages/theories.tsv.
CODES = {"Newton": "Ne", "Maxwell": "Mx", "SpecialRelativity": "SR", "BohrModel": "Bo", "GeneralRelativity": "GR",
         "QuantumMechanics": "QM", "StandardModel": "SM", "LambdaCDM": "ΛC", "StandardModelGR": "SG",
         "StringTheory": "St", "LoopQuantumGravity": "LQ"}

STATUS = {
    "met": ("has met targets", "#cfe8cf", "#2e7d32"),
    "measured": ("measured checks, none met", "#fde7b0", "#a86400"),
    "consistency": ("consistency requirements only", "#ded6f3", "#5e35b1"),
    "empty": ("empty", "#ffffff", "#777777"),
}

# Measured results looked at for empty or thin cells and not added. Proposals only: nothing here is a target.
# (cell, result, what was measured, source, whether the source was checked, why it was not added on Dec 6, 2026)
PROPOSED = [
    ("hG", "Atoms in an interferometer fall as g says",
     "Cold atoms split and rejoined by light pulses measure g to parts in a billion, in agreement with a falling "
     "corner cube. The phase read out is k·g·T² (the light's wave number, g and the time between pulses), with "
     "no ħ and no mass in it, so the atoms measure the same g a falling mirror does.",
     "Kasevich and Chu, Phys. Rev. Lett. 67, 181 (1991); Peters, Chung and Chu, Nature 400, 849 (1999)",
     "checked: Kasevich and Chu against a publisher index (journal, volume, pages 181 to 184, year); Peters, "
     "Chung and Chu against Physics World's report (Nature 400, 849, and about three parts in a billion). The "
     "agreement with a falling corner cube is unconfirmed",
     "The number measured holds no ħ, so by rule 2 it is not an ħ G result"),
    ("hG", "Two kinds of atom, each in a superposition of heights, fall alike",
     "Rubidium-85 and rubidium-87 in a dual atom interferometer: the Eötvös parameter is "
     "[1.6 ± 1.8 (stat) ± 3.4 (sys)] × 10⁻¹². What is quantum is the state of the falling atoms; the number "
     "holds no ħ.",
     "Asenbaum, Overstreet, Kim, Curti and Kasevich, Phys. Rev. Lett. 125, 191101 (2020)",
     "checked against the arXiv abstract (2005.11624): authors, isotopes and the number",
     "It is G1's question asked again, and the number holds no ħ"),
    ("hG", "A matter wave's phase shifts in the gravity of a nearby mass",
     "An atom interferometer with arms far apart sees a phase from a heavy mass placed near one arm.",
     "Overstreet et al., Science 375, 226 (2022)",
     "unconfirmed: cited from memory, not opened",
     "The same question as G13, with a source not opened"),
    ("hG", "A shaken mirror drives neutrons between their gravity states",
     "Vibrating the mirror at the right frequencies moves ultracold neutrons from one bound state in Earth's "
     "gravity to another.",
     "Jenke et al., Nature Physics 7, 468 (2011)",
     "the citation is from memory; that the transitions were seen was checked against Abele and Leeb, New J. "
     "Phys. 14, 055010 (2012)",
     "The same question as G14, which is the older and simpler statement"),
    ("h", "The Hall resistance of a thin layer comes in exact steps",
     "In a strong magnetic field the Hall resistance of a two-dimensional electron gas sits on plateaus at "
     "h/e² divided by whole numbers.",
     "von Klitzing, Dorda and Pepper, Phys. Rev. Lett. 45, 494 (1980)",
     "unconfirmed: cited from memory, not opened",
     "Since 2019 the ohm is defined through it, so the step's size is no longer a free number. The part left to "
     "measure, that the step is the same in every material, is Q19 since Dec 17, 2026"),
    ("h", "A magnetic field an electron never touches shifts its fringes",
     "Electrons passing on either side of a shielded magnet interfere with a phase set by the enclosed flux.",
     "Tonomura et al., Phys. Rev. Lett. 56, 792 (1986)",
     "checked against the abstract only, which gives no number",
     "No measured number was found to set a window, and Q12 now asks about the same flux step"),
    ("h", "Photons from one atom arrive one at a time",
     "Light from a single atom shows fewer close pairs of photons than any classical wave allows.",
     "Kimble, Dagenais and Mandel, Phys. Rev. Lett. 39, 691 (1977)",
     "unconfirmed: cited from memory, not opened",
     "Close to M6, M7 and Q3, and the ħ cell is not thin"),
    ("c", "An electron's speed stops rising as its energy grows",
     "Electrons of 0.5 to 15 MeV timed over 8.4 metres, with their energy measured as heat: the speed levels "
     "off below c.",
     "Bertozzi, American Journal of Physics 32, 551 (1964)",
     "checked against an encyclopedia page only (five runs, 0.5 to 15 MeV, 8.4 m, errors of about 10%); the "
     "paper's table of speeds was not found",
     "Without the table no measured number can set a window. It is first in line once the paper is opened"),
    ("0", "Force and acceleration stay in proportion at very small accelerations",
     "A torsion pendulum follows Newton's second law down to accelerations of 5 × 10⁻¹⁴ m/s².",
     "Gundlach et al., Phys. Rev. Lett. 98, 150801 (2007)",
     "checked against the abstract (the 5 × 10⁻¹⁴ m/s² and that good agreement is reported)",
     "The abstract states no tolerance, so there is no honest window yet, and the goal would need a new kit"),
    ("0", "Work turns into heat at a fixed rate",
     "A falling weight stirs water and warms it by a fixed amount per unit of work: energy conservation (C1) "
     "measured in the everyday cell, where the list has only C3 today.",
     "Joule, Philosophical Transactions 140, 61 (1850)",
     "checked against a scan of the paper (title, journal, volume, year, pages 61 to 82)",
     "A near-duplicate of C1, and no modern number with its uncertainty was opened"),
    ("N", "Grains in water jiggle as molecules of a definite number require",
     "The spread of Brownian grains with height and time gives Avogadro's number, in agreement with other routes: "
     "heat is the motion of countable parts.",
     "Perrin, Annales de Chimie et de Physique (1909)",
     "unconfirmed: cited from memory, not re-opened",
     "The source was not opened"),
    ("N", "Liquid helium's heat capacity near its transition follows a power law",
     "Measured in orbit to within billionths of a degree of the transition; the exponent is a pure number.",
     "Lipa et al., Phys. Rev. B 68, 174518 (2003)",
     "unconfirmed: cited from memory, not opened",
     "A pure number that needs a kit for critical behaviour, and the source was not opened"),
    ("cG", "Clocks 33 centimetres apart in height tick at different rates",
     "Two aluminium-ion optical clocks, one raised by 33 cm: the higher one runs faster by the amount ΔU/c² gives.",
     "Chou, Hume, Rosenband and Wineland, Science 329, 1630 (2010)",
     "checked against Physics Today's report (authors, citation, 33 cm)",
     "A near-duplicate of G5"),
    ("cG", "The gravitational redshift across one millimetre",
     "One cloud of about 100,000 ultracold strontium atoms: the top and bottom, a millimetre apart, tick at rates "
     "that differ by about 10⁻¹⁹.",
     "Bothwell et al., Nature (2022), doi 10.1038/s41586-021-04349-7",
     "checked against NIST's announcement (authors, journal, DOI, the millimetre and 10⁻¹⁹); volume 602, page "
     "420 is unconfirmed",
     "A near-duplicate of G5"),
    ("cG", "Gamma rays climbing a tower are redshifted",
     "The redshift of gamma rays climbing a tower (Pound and Rebka). (GW150914, the double pulsar and the star S2, "
     "once in this row, are G30 and G31, G29, and G17 and G18 since Dec 17 and 18, 2026.)",
     "Pound and Rebka 1960",
     "unconfirmed: not opened for this pass",
     "A near-duplicate of G5, in a cell that is not thin"),
    ("U", "The afterglow's ripples have peaks at fixed angular sizes",
     "The acoustic peaks in the afterglow and the matching bump in how galaxies cluster.",
     "Planck 2018; Eisenstein et al. 2005",
     "unconfirmed: not opened for this pass",
     "It is the raw data behind K6 and M12, which already cite it. The galaxy bump, read through a cosmology, is "
     "K10 since Dec 18, 2026"),
]

def sheets():
    """The sample sheets, in the order of theory-pages/theories.tsv: (code, name, declared domains, unifies, met ids)."""
    rows = []
    for line in (ROOT / "theory-pages" / "theories.tsv").read_text(encoding="utf-8").splitlines()[1:]:
        stem = line.split("\t")[3]
        src = (targets_md.THEORIES / f"{stem}.lean").read_text(encoding="utf-8")
        name = re.search(r'^  name := "([^"]*)"', src, re.M).group(1)
        d = re.search(r'^  domains := \[([^\]]*)\]', src, re.M)
        m = re.search(r'^  met := \[([^\]]*)\]', src, re.M)
        if stem not in CODES:
            sys.exit(f"scripts/regimes.py has no short code for the sheet {stem}: add one to CODES")
        rows.append(dict(code=CODES[stem], name=name,
                         domains=re.findall(r'\.(\w+)', d.group(1)) if d else [],
                         unifies=bool(re.search(r'^  unifies := true', src, re.M)),
                         met=re.findall(r'⟨\.(\w+),', m.group(1)) if m else []))
    return rows


def gather():
    doms = targets_md.domains()
    live = [r for r in targets_md.read_targets() if not r["retired"]]
    overlap = targets_md.read_overlap(dict(doms))
    ids = [r["id"] for r in live]
    oids = [o[0] for o in overlap]
    missing = [i for i in ids + oids if i not in PLACE]
    extra = [i for i in PLACE if i not in ids + oids]
    if missing or extra:
        sys.exit(f"scripts/regimes.py: PLACE must cover the list exactly. Not placed: {missing}. Not on the list: {extra}.")
    for i, (cells, _) in PLACE.items():
        if not cells or any(c not in CELL for c in cells) or len(set(cells)) != len(cells):
            sys.exit(f"scripts/regimes.py: {i} is placed in an unknown, empty or repeated cell: {cells}")
        if i in ids and "chG" in cells:
            sys.exit(f"scripts/regimes.py: {i} is a measurement and can't sit in the c ħ G corner without a note here")
    ths = sheets()
    for t in ths:
        for i in t["met"]:
            if i not in ids:
                sys.exit(f"{t['name']} lists {i} as met, which is not a counted target")
    cells = {}
    for key, *_ in CELLS:
        ts = [r for r in live if key in PLACE[r["id"]][0]]
        os_ = [o for o in oids if key in PLACE[o][0]]
        # A sheet claims a cell when it claims to unify, or when a target placed there carries a domain it declares.
        claim = [t for t in ths if t["unifies"] or any(set(r["domains"]) & set(t["domains"]) for r in ts)]
        met = [(t, [r["id"] for r in ts if r["id"] in t["met"]]) for t in ths]
        met = [(t, m) for t, m in met if m]
        status = "met" if met else "measured" if ts else "consistency" if os_ else "empty"
        cells[key] = dict(targets=ts, overlap=os_, claim=claim, met=met, status=status)
    return doms, live, overlap, ths, cells


# ---------------------------------------------------------------------------------------------------------------
# The picture. Every position is worked out here, and fits() checks that no text is wider than its box.

W, H = 1240, 960
X0, CW, GAP, PAD = 150, 260, 10, 10
CH = 200
ROW_Y = [118, 328]
SIDE_Y = 566
SIDE_W = 2 * CW + GAP
MONO = "DejaVu Sans Mono, Menlo, Consolas, monospace"
SANS = "DejaVu Sans, Helvetica, Arial, sans-serif"
ID_CHARS = 32  # ids per line: 32 monospace characters at 12px is 231px, inside the 240px a cell leaves


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def width(s, size, mono=False):
    """An upper estimate of a string's width: 0.6 em a character (exact for the monospace face, generous for the
    sans face, whose average is nearer 0.5 em)."""
    return len(s) * size * 0.6


def fits(s, size, room, what):
    if width(s, size) > room:
        sys.exit(f"scripts/regimes.py: \"{s}\" ({width(s, size):.0f}px at {size}px) is wider than its {room}px box ({what})")


def wrap_ids(ids):
    lines, cur = [], ""
    for i in ids:
        if cur and len(cur) + 1 + len(i) > ID_CHARS:
            lines.append(cur)
            cur = i
        else:
            cur = f"{cur} {i}".strip()
    return lines + ([cur] if cur else [])


def text(x, y, s, size, weight="normal", fill="#111", family=SANS, anchor="start"):
    return (f'<text x="{x}" y="{y}" font-family="{family}" font-size="{size}" font-weight="{weight}" '
            f'fill="{fill}" text-anchor="{anchor}">{esc(s)}</text>')


def chips(x, y, ths, cell):
    """One slot per sheet, always in the same place: a filled chip if it has met a target here, an outlined one if
    it claims the cell and has met none, nothing if it doesn't claim it. 11 chips of 20px with 2px gaps are 240px."""
    out = []
    claim = {t["code"] for t in cell["claim"]}
    met = {t["code"] for t, _ in cell["met"]}
    if len(ths) * 22 - 2 > CW - 2 * PAD:
        sys.exit("scripts/regimes.py: too many sheets for one row of chips; make the chips narrower")
    for k, t in enumerate(ths):
        if t["code"] not in claim:
            continue
        cx = x + k * 22
        on = t["code"] in met
        out.append(f'<rect x="{cx}" y="{y}" width="20" height="15" rx="3" fill="{"#1b3a57" if on else "#ffffff"}" '
                   f'stroke="#1b3a57" stroke-width="1"/>')
        fits(t["code"], 9, 20, "chip")
        out.append(text(cx + 10, y + 11, t["code"], 9, "bold", "#ffffff" if on else "#1b3a57", MONO, "middle"))
    return out


def box(x, y, w, key, ths, cell):
    _, label, title, sub = CELL[key]
    name, fill, stroke = STATUS[cell["status"]]
    room = w - 2 * PAD
    dash = ' stroke-dasharray="6 4"' if cell["status"] == "empty" else ""
    out = [f'<rect x="{x}" y="{y}" width="{w}" height="{CH}" rx="6" fill="{fill}" stroke="{stroke}" '
           f'stroke-width="2"{dash}/>']
    fits(title, 12, room, key)
    fits(sub, 11, room, key)
    out.append(text(x + PAD, y + 21, title, 12, "bold"))
    out.append(text(x + PAD, y + 37, sub, 11, fill="#333"))
    ids = [r["id"] for r in cell["targets"]] + cell["overlap"]
    lines = wrap_ids(ids) or ["no target here"]
    if len(lines) > 4:
        sys.exit(f"scripts/regimes.py: cell {key} needs more than four lines of ids; make the cells taller")
    for n, line in enumerate(lines):
        fits(line, 12, room, f"ids in {key}")
        out.append(text(x + PAD, y + 60 + 16 * n, line, 12, "bold" if ids else "normal", family=MONO))
    nt, no = len(cell["targets"]), len(cell["overlap"])
    count = f"{nt} measured" if nt else "no measured check"
    if no:
        count += f"; {no} consistency (O)"
    nmet = len({i for _, m in cell["met"] for i in m})
    line1 = f"{count}; {nmet} met" if nt else count
    line2 = ("met: " + ", ".join(f"{t['code']} {len(m)}" for t, m in cell["met"])) if cell["met"] else name
    if cell["met"] and width(line2, 11) > room:  # many sheets met targets here: drop the separators
        line2 = "met: " + " ".join(f"{t['code']}{len(m)}" for t, m in cell["met"])
    fits(line1, 11, room, key)
    fits(line2, 11, room, key)
    out.append(text(x + PAD, y + 124, line1, 11))
    out.append(text(x + PAD, y + 140, line2, 11, "bold", stroke if cell["status"] != "empty" else "#444"))
    out.append(text(x + PAD, y + 164, "claimed by" if cell["claim"] else "claimed by no sheet", 10, fill="#444"))
    out += chips(x + PAD, y + 172, ths, cell)
    return out


def svg(ths, cells):
    o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {H}" width="{W}" height="{H}" role="img" '
         f'aria-label="The Reality Check targets placed on a grid of regimes of nature">',
         f'<rect x="0" y="0" width="{W}" height="{H}" fill="#ffffff"/>']
    head = "Reality Check on the regime grid: where the measured checks are, and where the gaps are"
    fits(head, 18, W - 40, "title")
    o.append(text(20, 32, head, 18, "bold"))
    # Column heads: two groups of two.
    for g, label in enumerate(["Gravity plays no part (GM/rc² ≈ 0)", "Gravity is what is measured"]):
        gx = X0 + g * 2 * (CW + GAP)
        fits(label, 13, SIDE_W, "column group")
        o.append(f'<line x1="{gx}" y1="76" x2="{gx + SIDE_W}" y2="76" stroke="#555" stroke-width="1"/>')
        o.append(text(gx + SIDE_W / 2, 68, label, 13, "bold", anchor="middle"))
    for k, label in enumerate(["slow (v ≪ c)", "c matters (v ~ c, or v²/c² seen)", "slow, weak (c plays no part)",
                               "c matters (GM/rc² seen)"]):
        fits(label, 12, CW, "column")
        o.append(text(X0 + k * (CW + GAP) + CW / 2, 100, label, 12, anchor="middle", fill="#333"))
    # Row labels, in the 130px to the left of the grid.
    for r, (a, b) in enumerate([("Classical", "action ≫ ħ"), ("Quantum", "action ~ ħ")]):
        fits(a, 14, 120, "row")
        fits(b, 11, 120, "row")
        o.append(text(20, ROW_Y[r] + 94, a, 14, "bold"))
        o.append(text(20, ROW_Y[r] + 112, b, 11, fill="#333"))
    for a, dy in [("Off the cube", 86), ("number and size,", 104), ("not c, ħ or G", 119)]:
        fits(a, 11, 120, "row")
        o.append(text(20, SIDE_Y + dy, a, 14 if dy == 86 else 11, "bold" if dy == 86 else "normal",
                      "#111" if dy == 86 else "#333"))
    order = [["0", "c", "G", "cG"], ["h", "ch", "hG", "chG"]]
    for r, row in enumerate(order):
        for k, key in enumerate(row):
            o += box(X0 + k * (CW + GAP), ROW_Y[r], CW, key, ths, cells[key])
    o.append(f'<line x1="20" y1="{SIDE_Y - 19}" x2="{W - 20}" y2="{SIDE_Y - 19}" stroke="#bbb" stroke-width="1"/>')
    for k, key in enumerate(["N", "U"]):
        o += box(X0 + k * (SIDE_W + GAP), SIDE_Y, SIDE_W, key, ths, cells[key])
    # Legend: four colours in one row, then the sheets' codes in two rows.
    ly = SIDE_Y + CH + 30
    o.append(text(20, ly + 12, "Colour", 12, "bold"))
    for k, key in enumerate(["met", "measured", "consistency", "empty"]):
        name, fill, stroke = STATUS[key]
        lx = X0 + k * 270
        dash = ' stroke-dasharray="6 4"' if key == "empty" else ""
        o.append(f'<rect x="{lx}" y="{ly}" width="22" height="16" rx="3" fill="{fill}" stroke="{stroke}" stroke-width="2"{dash}/>')
        fits(name, 12, 270 - 32, "legend")
        o.append(text(lx + 30, ly + 13, name, 12))
    cy = ly + 40
    o.append(text(20, cy + 12, "Sheets", 12, "bold"))
    for k, t in enumerate(ths):
        lx, yy = X0 + (k % 4) * 270, cy + (k // 4) * 24
        o.append(f'<rect x="{lx}" y="{yy}" width="20" height="15" rx="3" fill="#ffffff" stroke="#1b3a57" stroke-width="1"/>')
        o.append(text(lx + 10, yy + 11, t["code"], 9, "bold", "#1b3a57", MONO, "middle"))
        short = re.sub(r"\s*\(.*\)$", "", t["name"]).replace(", the standard model of cosmology", "")
        short = short.replace("Special relativity with Maxwell's electromagnetism", "Special relativity with Maxwell")
        fits(short, 11, 270 - 34, "legend")
        o.append(text(lx + 28, yy + 12, short, 11))
    ny = cy + 3 * 24 + 14
    notes = ["A chip marks a sheet that claims the cell: a target placed there carries a domain the sheet declares, "
             "or the sheet claims to unify.",
             "A filled chip has met at least one target there, by a typed Lean proof. O1 to O3 are consistency "
             "requirements, not measurements, and are never counted."]
    for n, s in enumerate(notes):
        fits(s, 11, W - 40, "note")
        o.append(text(20, ny + 16 * n, s, 11, fill="#333"))
    if ny + 16 + 8 > H:
        sys.exit("scripts/regimes.py: the legend runs off the bottom of the picture")
    o.append("</svg>")
    return "\n".join(o) + "\n"


# ---------------------------------------------------------------------------------------------------------------
# The page.

def plain(key):
    """A cell in words, for a sentence."""
    return {"0": "the everyday cell", "G": "slow gravity (G)", "N": "heat (many)", "U": "the cosmic box"}.get(
        key, "the " + CELL[key][1] + " cell")


def cell_name(key):
    return f"**{CELL[key][1]}**"


def page(doms, live, overlap, ths, cells):
    dtitle = dict(doms)
    cube = [c[0] for c in CELLS[:8]]
    n = {s: [k for k in CELL if cells[k]["status"] == s] for s in STATUS}
    ncube = {s: [k for k in n[s] if k in cube] for s in STATUS}
    multi = [r["id"] for r in live if len(PLACE[r["id"]][0]) > 1]
    calls = sum(1 for r in live if PLACE[r["id"]][1])
    o = [
        "# Regimes: the checks on a grid, so the gaps show",
        "",
        "Written by `scripts/regimes.py` from the Lean lists, the sample sheets and the placements in that script; "
        "edit the script, not this page.",
        "",
        "![The targets placed on a grid of regimes: slow or fast, classical or quantum, with or without gravity, "
        "plus many bodies and the whole universe](regimes-grid.svg)",
        "",
        "Added Dec 5, 2026, on the owner's yes to: \"map the checks onto a regime grid so you can see the gaps.\" "
        "This page changes no target, goal or score. It is a second way to look at the same "
        f"{len(live)} targets and {len(overlap)} overlap requirements.",
        "",
        "A domain in [DOMAINS.md](DOMAINS.md) is a subject: gravity, light, particles. A **regime** is a place in "
        "nature, set by how fast, how small and how heavy things are. Theories are built for regimes, and the "
        "famous open problems sit where regimes meet. So the grid answers a question the domains can't: in which "
        "parts of nature does the list hold measurements, and in which does it hold none?",
        "",
        "## The axes",
        "",
        "Three yes-or-no questions about the experiment, one for each of three constants of nature:",
        "",
        "| Axis | The constant | \"No\" means | \"Yes\" means |",
        "|---|---|---|---|",
        "| Speed | c, the speed of light | everything is slow, and the result would be the same if light were "
        "infinitely fast | something moves near c, or mass turns to energy, or an effect of size v²/c² or GM/rc² "
        "is itself what is measured |",
        "| Action | ħ, Planck's constant | large and classical: the result would be the same if ħ were zero | the "
        "result needs quanta: one particle interfering, discrete states, spin, chance, entanglement |",
        "| Gravity | G, Newton's constant | gravity plays no part in the result | gravity is what is measured |",
        "",
        "Three questions make eight cells, the corners of a cube. Each corner is named here by the constants that "
        "matter in it: none, c, ħ, G, c ħ, c G, ħ G and c ħ G.",
        "",
        "**Why these three.** Each constant marks a border that experiments found: below it the older, simpler "
        "description works, and past it it fails. They are also the three that the leading theories are built on. "
        "The picture is known as the cube of theories, or the cGh cube. L. B. Okun's note \"Cube or hypercube of "
        "natural units\" (arXiv hep-ph/0112339, 2001; in the Marinov memorial volume, World Scientific 2002) traces "
        "it to a 1928 article by Gamow, Ivanenko and Landau and says Bronstein (1933, 1936) and Zelmanov (1967, "
        "1969) developed it. That credit was checked against Okun's note only; the earlier papers were not "
        "re-opened.",
        "",
        "**Two regimes that are not on the cube.** The cube has no place for two things the list measures, so they "
        "get boxes of their own beside it:",
        "",
        "- **Many bodies: heat and number.** Entropy, heat and the cost of erasing are about very many parts at a "
        "temperature. The constant is Boltzmann's k. Okun's note points out that Planck's natural units were four "
        "(h, c, G and k), which is why its title asks \"cube or hypercube\". Here it is kept as one box and not a "
        "fourth axis, because the list has only a handful of thermal targets and doubling the grid to sixteen cells "
        "would leave most of them empty for no gain.",
        "- **The whole universe: cosmic size.** Cosmology is a regime of size, with no constant of its own: the "
        "same laws, asked about everything at once, where only the sky can be the experiment.",
        "",
        "**What the grid does not show: energy.** Energy is not an axis here, and c and ħ together do not stand in "
        "for it. The c ħ cell runs from one cold electron in a trap (Q8) to the Higgs boson at 125 GeV (N6), and "
        "the grid draws all of that as one box. Inside it the forces change with energy: the strong force is weak "
        "at high energy (F3) and strong at low energy, where it binds quarks (M10), and no laboratory collision has "
        "been made above about 14,000 GeV. So the count for c ħ does not say the cell is evenly covered. The same "
        "holds for gravity: the c G cell holds weak fields (the Sun, the Earth) and strong ones (merging neutron "
        "stars, a black hole's shadow) in one box. A ladder of energy inside c ħ, and of field strength inside c G, "
        "would show this. Neither is drawn.",
        "",
        "## The rule for placing a target",
        "",
        "1. **Place by the regime of the experiment that measured it, not by which theory explains it.** Mercury's "
        "orbit (G4) is in c G because the measured excess vanishes if c is infinite, not because general relativity "
        "explains it.",
        "2. **A constant counts only if the result depends on it.** Photons move at c, but two photons leaving a "
        "beam splitter together (M7) would do the same at any speed, so that is not a test of c. An atomic clock is "
        "a quantum device, but a clock compared at two heights (G5) tests gravity and c, and the atoms only keep "
        "time.",
        "3. **A target can sit in more than one cell** when its cited measurements do "
        f"({', '.join(multi)} do).",
        "4. **Never place to help or hurt a theory**, the same rule as for domains.",
        f"5. **Say when it is a judgment call.** {calls} of the {len(live)} placements carry a reason below. They "
        "are a first pass by one reader, open to correction.",
        "",
        "## The count",
        "",
        f"Ten boxes: the eight cells of the cube and the two beside it.",
        "",
        "| | All ten | The cube's eight | Which |",
        "|---|---|---|---|",
    ]
    for s in ["met", "measured", "consistency", "empty"]:
        o.append(f"| {STATUS[s][0].capitalize()} | {len(n[s])} | {len(ncube[s])} | "
                 + (", ".join(CELL[k][1] for k in n[s]) or "none") + " |")
    o += ["",
          "## Coverage, cell by cell",
          "",
          "**Claimed by** is worked out from each sheet's declared domains: a sheet claims a cell when some target "
          "placed there carries a domain the sheet declares, or when the sheet claims to unify. **Met** counts only "
          "typed Lean proofs, as everywhere in Reality Check.",
          "",
          "| Cell | What it is | Measured checks | Consistency requirements | Status | Claimed by | Met there |",
          "|---|---|---|---|---|---|---|"]
    for key, label, title, sub in CELLS:
        c = cells[key]
        ts = ", ".join(r["id"] for r in c["targets"]) or "none"
        met = "; ".join(f"{t['name']}: {', '.join(m)}" for t, m in c["met"]) or "none"
        claim = "; ".join(re.sub(r"\s*\(.*\)$", "", t["name"]) for t in c["claim"]) or "no sheet"
        o.append(f"| {cell_name(key)} | {title}: {sub} | {len(c['targets'])}: {ts} | "
                 f"{', '.join(c['overlap']) or 'none'} | {STATUS[c['status']][0]} | {claim} | {met} |")
    o += ["",
          "Met counts per theory per cell (blank where a theory has met nothing there):",
          "",
          "| Theory | " + " | ".join(CELL[k][1] for k in CELL) + " | All cells |",
          "|---|" + "---|" * (len(CELLS) + 1)]
    for t in ths:
        row = []
        for key in CELL:
            m = [i for tt, mm in cells[key]["met"] if tt is t for i in mm]
            mark = "·" if t in cells[key]["claim"] else ""
            row.append(str(len(m)) if m else mark)
        o.append(f"| {t['name']} | " + " | ".join(row) + f" | {len(t['met'])} |")
    o += ["",
          "A dot is a cell the sheet claims and has met nothing in. A target placed in two cells is counted in "
          "both, so a row can add up to more than the last column.",
          "",
          "In the one cell with no measured check, c ħ G, only the sheets that claim to unify are "
          "shown as claiming, because a claim to unify is a claim on every cell. Standard Model + general "
          "relativity declares all seven domains, but there is no target there to grade it on, and the pair is "
          "known not to fit together where gravity and quanta meet. In ħ G the two neutron targets carry the "
          "gravity and the quantum tags, so every sheet that declares either is graded there.",
          "",
          "Three things stand out:",
          "",
          "- **Claiming by subject reaches cells a theory was never built for.** Newton's sheet declares gravity and "
          "motion, so it is graded on light bending past the Sun (c G) and on Compton scattering (c ħ). That is how "
          "the scoring is meant to work: Newton's laws do speak about gravity and motion everywhere, and they are "
          "wrong there. But it shows that a domain is not a regime.",
          "- **A theory can meet a target in a cell far from home.** Newton's two met targets, energy and momentum "
          "conservation (C1, C2), are placed in c ħ, because the cited tests are event by event in Compton "
          "scattering. The proofs are about Newton's own collisions. The statement holds in every cell; the "
          "placement only says where it was measured."
          + (" All the targets met in c ħ (C1, C2 and T4) are statements of that kind, true in every cell. No sheet "
             "has yet met a target about particles being made or destroyed, so that cell's green says less than the "
             "green of c, c G or ħ." if sorted({i for _, m in cells["ch"]["met"] for i in m}) == ["C1", "C2", "T4"]
             else ""),
          "- **No sheet has met anything in " + ", ".join(plain(k) for k in n["measured"]) + ".** "
          + ("Those boxes hold" if len(n["measured"]) != 1 else "That box holds")
          + " measured checks and no Lean proof from any sample theory yet."
          + (" The cosmic box turned green on Dec 6, 2026 through one thin pass: ΛCDM's number for K7 is one "
             "multiplication." if [i for _, m in cells["U"]["met"] for i in m] == ["K7"] else ""),
          "",
          "## Every target and its cell",
          "",
          "| Id | What is observed | Domains | Cell | Why there, when it is a judgment call |",
          "|---|---|---|---|---|"]
    for r in live:
        cs, why = PLACE[r["id"]]
        obs = r["observed"].split(". ")[0].split(": ")[0].rstrip(".")
        o.append(f"| {r['id']} | {obs} | {', '.join(dtitle[k] for k in r['domains'])} | "
                 f"{', '.join(CELL[k][1] for k in cs)} | {why} |")
    o += ["",
          "The overlap tier. These are consistency requirements, **not measurements**, and are never counted:",
          "",
          "| Id | Where domains meet | Cell | Why there |",
          "|---|---|---|---|"]
    for oid, meets, title, *_ in overlap:
        cs, why = PLACE[oid]
        o.append(f"| {oid} | {title} ({', '.join(dtitle[k] for k in meets)}) | {', '.join(CELL[k][1] for k in cs)} | "
                 f"{why or 'All three constants at once: strong gravity, quanta and light speed together.'} |")
    o += ["",
          "## How the seven domains sit on the grid",
          "",
          "A domain is a **subject**: a kind of thing or force that targets are about. A regime is a **place in "
          "nature**. The table counts each domain's targets by the cell they were measured in.",
          "",
          "| Domain | " + " | ".join(CELL[k][1] for k in CELL) + " | What that says |",
          "|---|" + "---|" * (len(CELLS) + 1)]
    says = {
        "gravity": "G and c G, the gravity columns of the classical row, and since Dec 6, 2026 two neutron results in ħ G.",
        "light": "No home cell. Five targets spread over five boxes: light is a subject that shows up in most regimes.",
        "quantum": "Nearly a regime: the ħ cell, with a few targets that also need c, two that need g, and two shared "
                   "with the many-body box.",
        "particles": "Mostly the c ħ cell, where particles are made and destroyed, with slow trapped-particle "
                     "measurements in ħ.",
        "thermal": "The many-body box, plus T4, which was measured on quantum systems, and T5, which needs ħ.",
        "cosmology": "The cosmic box, plus galaxy rotation (G9), which is a galaxy and not the universe.",
        "motion": "Mostly the c cell and c ħ. Its conservation targets hold everywhere and were measured in c ħ.",
    }
    for k, title in doms:
        row = []
        for key in CELL:
            m = sum(1 for r in cells[key]["targets"] if k in r["domains"])
            row.append(str(m) if m else "")
        if k not in says:
            sys.exit(f"scripts/regimes.py: say how the new domain .{k} sits on the grid (the `says` table)")
        o.append(f"| {title} | " + " | ".join(row) + f" | {says[k]} |")
    o += ["",
          "**Special relativity, quantum mechanics and the rest are theories, not domains and not regimes.** A "
          "theory is a set of rules. It claims cells, and it is right in some and wrong in others. The usual home of "
          "each, by the regime it was built for (this is textbook physics, not something the scoring uses):",
          "",
          "| Theory | Built for | Fails or says nothing in |",
          "|---|---|---|",
          "| Newton's mechanics and gravity | none and G: slow, classical, with or without gravity | every cell where "
          "c or ħ matters |",
          "| Maxwell's electromagnetism | c, as a classical field | every quantum cell (the blackbody curve, K3) |",
          "| Special relativity | c: how moving frames relate | cells with gravity; it has no quanta of its own |",
          "| Bohr's atom, and quantum mechanics | ħ: slow and small | cells where c matters (particles made and "
          "destroyed) and cells with gravity |",
          "| The Standard Model (quantum field theory) | c ħ, with c and ħ as its slow and its large limits | every "
          "cell with gravity |",
          "| General relativity | c G, with G as its slow limit; with ΛCDM, the cosmic box | every quantum cell |",
          "| String theory, loop quantum gravity | c ħ G, and through it every other cell | not known: no "
          "measurement reaches c ħ G |",
          "",
          "Each theory on a corner of the cube is meant to give back its neighbours when a constant is switched "
          "off: let c go to infinity, ħ to zero or G to zero and the simpler theory should come out. That is why "
          "special relativity is not a domain. \"Spacetime and motion\" is the subject. The c cell is the regime. "
          "Special relativity is one theory's rules for that cell, and those rules are then carried into c ħ and "
          "c G by the theories built on it.",
          "",
          "## The gaps",
          "",
          "- **ħ G held nothing until Dec 6, 2026.** It now holds two neutron results, G13 (gravity shifts a "
          "neutron wave's phase) and G14 (a neutron above a mirror has discrete states), and no sheet has met "
          "either. It is the only place where a quantum theory and a theory of gravity can be asked the same "
          "measured question today. Both results are in weak, slow gravity: nothing here needs gravity itself to "
          "be quantum.",
          "- **c ħ G has no detection, only bounds.** It holds only O1 to O3. No experiment reaches it directly: the "
          "Planck energy is some fifteen powers of ten above any accelerator. What the literature has is searches "
          "that saw nothing. One example: gamma rays of very different energies from a distant burst arrived "
          "together, which puts the scale of any first-order change of light's speed with energy above 1.2 Planck "
          "energies (Abdo et al., the Fermi telescope, Nature 462, 331 (2009); the bound was checked against the "
          "abstract, the page number was not). A bound like that tests one kind of proposal, not the corner as a "
          "whole, and none is proposed as a target here. So this gap can't be filled with a detection from the "
          "literature. The proposed overlap requirements O4 to O6 in [TARGETS.md](../TARGETS.md) would also sit "
          "here; O5 (the gravity of a mass in two places at once) would sit in ħ G and would become a measurement if "
          "the experiment is ever done.",
          "- **The everyday cell is still thin.** One target, C3. Energy and momentum conservation are stated for "
          "every cell, but their cited measurements are in c ħ. Two results were looked at for it on Dec 6, 2026 "
          "and not added; the table below says why.",
          "- **The quantum row meets gravity only in ħ G.** Every other gravity target is classical, and no "
          "measurement reaches c ħ G. That is the list's version of the best-known gap in physics.",
          f"- **Heat is still thin.** {len(cells['N']['targets'])} targets, none met by any sheet. Two were added on "
          "Dec 6, 2026, both quantum matter in bulk: the flux step in a superconductor (Q12) and diamond's heat "
          "capacity (T5). Quantum many-body matter has no box of its own; those two sit in both ħ and many.",
          "- **The c ħ cell gained two major results it lacked:** neutrinos changing kind (M14) and the weak "
          "force telling matter from antimatter (F6).",
          "- **" + (lambda t: t[:1].upper() + t[1:])(", ".join(plain(k) for k in n["measured"])) + " hold measurements that no sample sheet has "
          "met.** Those are gaps in the proofs, not in the list.",
          "",
          "### Added on Dec 6, 2026",
          "",
          "The owner's word was \"Add the gaps first\". Seven measured results became targets that day: G13 and "
          "G14 in ħ G, M14 and F6 in c ħ, Q12 and T5 in ħ and many, and K7 in the cosmic box. "
          "[CHANGELOG.md](../CHANGELOG.md) gives each one's source and window.",
          "",
          "### Still proposed, with the reason each was not added",
          "",
          "Not targets. None of these counts, none has an id, a Lean goal or a window, and nothing here changes "
          "any score. They are measured results that were looked at for the empty and thin cells and left out, "
          "each for the reason in the last column. The rule was to keep the list one idea and not a catalog: add "
          "a result if it fills an empty or thin regime or is a major fact no target covers, and skip "
          "near-duplicates. \"Unconfirmed\" means the source was cited from memory and not opened for this page.",
          "",
          "| Cell | Result | What was measured | Source | Was the source checked? | Why it was not added |",
          "|---|---|---|---|---|---|"]
    for key, name, what, src, chk, why in PROPOSED:
        o.append(f"| {cell_name(key)} | {name} | {what} | {src} | {chk} | {why} |")
    o += [
          "",
          "## A first target for Root Composition",
          "",
          "**Update, Dec 6, 2026:** the recommendation was taken. Root Composition derived the speed ruler and, on the "
          "owner's yes, widened its axiom 2 to the relativity principle (with one observed fact, a finite invariant speed, picking Einstein's case over Galileo's), so L1 and L5 now count as met (2 targets, both in "
          "the c cell). The rest of this section is kept as written on Dec 5.",
          "",
          "[Root Composition](https://github.com/BrennanRPope/root-composition) is the owner's own theory, built on "
          "one operation, a ∘ₖ b = a + b + k·ab, read as lines y = mx + b. It claims to unify, so it is graded on all "
          f"{len(live)} targets, and on Dec 5, 2026 it has met none. The owner's question was which regime it can "
          "claim first: \"I'm trying to cover both the small and the large, but we have 0 right now.\" What follows "
          "is read from its answer sheet and its own status page on that day. It is advice, not a score.",
          "",
          "**Nothing is close in the sense of needing only more Lean.** Its own survey says no target can count "
          "today without a flag coming off an axiom or a new core result. So the honest question is which is least "
          "far.",
          "",
          "**Recommended first cell: c (c matters, classical, no gravity). Targets: L1 first, then L5.**",
          "",
          "- *Why this cell.* It is the one regime where the operation is the physics and not a reading laid over "
          "it: composing two speeds is the operation, and the operation's wall is light speed. That core result "
          "rests on no flagged axiom. Nowhere else on the grid does the theory stand on unflagged ground.",
          "- *L1 (light's speed is the same for all, and slower speeds don't simply add).* The sheet already carries "
          "a Lean proof of Reality Check's own L1 goal for the pieces it hands over. It is labelled adapted, not "
          "derived, because the proof is special relativity's Doppler algebra line for line, and the step that "
          "ties it to the operation is not used in it.",
          "- *What L1 still needs.* One new core result: derive the velocity kit from the axioms. That means "
          "showing that frames along a line, related by straight-line maps that chain, must compose by the "
          "operation (the theory has this), and then deriving the ruler that turns a slope into a speed from a "
          "frame's own clock and rulers, where today it is taken from Einstein and Bondi. The sign of the dial (a "
          "speed limit, not a circle) would still come from observation. A core result needs the owner's yes.",
          "- *L5 (moving clocks run slow) comes second.* The clock rate is put in today, and since the goal was "
          "restated it also asks for boosts, which the sheet does not hand over. The same core result that derives "
          "the ruler should give the clock rate; boosts are extra work.",
          "- *What it would and wouldn't show.* It would be an honest first met target, in the theory's home cell. "
          "It would not be the small or the large. The c cell is the speed axis only.",
          "",
          "**The nearest single target by steps left is T4, in the ħ cell, with a caution.** The sheet has a Lean "
          "proof of T4's goal (a closed log whose tick can always be run backwards). It is labelled partly derived "
          "because the tick's two-entry form is the flagged part of the theory's axiom 6. Its status page says the "
          "flag will not come off by derivation as things stand, so T4 would count only on the owner's decision "
          "about that flag, not on a new proof. And T4 sits in the ħ cell because of where it was measured (spin "
          "echoes, molecules, kaons). The theory's proof is about a reversible log with nothing quantum in it. "
          "Meeting T4 would put a mark in the small cell without the theory having covered the small.",
          "",
          "**The small (ħ and c ħ), honestly.** Past T4, the best is Bell's limit (Q5): proved in Lean, but resting "
          "on two flagged axioms (the tick, and complex values). Everything about particles waits on something that "
          "lasts and moves, which its page calls half done. Not close.",
          "",
          "**The large (G, c G and the cosmic box), honestly.** Every gravity answer is labelled unproven or not "
          "yet, and every cosmology answer is not yet. The least far is clocks running slower lower down (G5): the "
          "price of energy at a place being its clock rate is proved in Lean, but that every mass slows clocks the "
          "same way is put in by hand. The light-bending number (G3) comes out at 1.751 arcseconds, but on a working "
          "assumption its own sheet says makes the theory general relativity at that order, so the sheet says a "
          "proof of the number would not make it count. Not close.",
          "",
          "**Where small and large would first meet.** The ħ G cell is worth the owner's eye for this "
          "theory in particular. Its gravity is a clock rate at each place and its quantum side is a turning rate, "
          "and the neutron interferometer phase is exactly a difference of clock rates read as a turn. That is a "
          "pointer, not a claim: today it would need the energy-as-turning-rate reading (labelled adapted) and the "
          "hand-added coupling of energy to clocks (labelled unproven), so it is further off than L1. But it is the "
          "only measured place where the theory's two halves could be tested together, and since Dec 6, 2026 the "
          "list asks about it (G13 and G14).",
          "",
          "## What is a judgment here",
          "",
          "- The placements are a first pass by one reader, under the rule above. The reasons are in the table so "
          "each can be argued with.",
          "- \"Claimed by\" is worked out from declared domains. It is not a statement by any theory about regimes.",
          "- The proposals are not audited the way targets are. Each needs its source re-opened and a window "
          "taken from it before it could be a target.",
          "- The Root Composition section reads that theory's own pages as they stood on Dec 5, 2026, and will go "
          "stale as its work moves.",
          ""]
    return "\n".join(o)


def main():
    doms, live, overlap, ths, cells = gather()
    out = {OUT_SVG: svg(ths, cells), OUT_MD: page(doms, live, overlap, ths, cells)}
    if "--check" in sys.argv:
        stale = [p.name for p, s in out.items() if not p.exists() or p.read_text(encoding="utf-8") != s]
        if stale:
            sys.exit(f"{', '.join(stale)} out of date: run python3 scripts/regimes.py")
        print("docs/REGIMES.md and docs/regimes-grid.svg are current")
        return
    for p, s in out.items():
        p.write_text(s, encoding="utf-8")
        print(f"wrote docs/{p.name}")
    for key, label, *_ in CELLS:
        c = cells[key]
        print(f"  {label:7} {STATUS[c['status']][0]:30} {len(c['targets']):2} measured, {len(c['overlap'])} consistency")


if __name__ == "__main__":
    main()
