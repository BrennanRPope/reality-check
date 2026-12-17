#!/usr/bin/env python3
"""Writes docs/PREDICTIONS.md and docs/predictions-timeline.svg from the rows below.

    python3 scripts/predictions.py           # write both files
    python3 scripts/predictions.py --check   # fail if either file is out of date

Standard library only. Each row records the history of one target: whether a theory
predicted the result before it was measured, or the measurement came first. Edit the
rows here, not the two files this writes. Documentation only: nothing here is scored.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import targets_md  # noqa: E402  the one reader of RealityCheck/Targets.lean

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MD = os.path.join(ROOT, "docs", "PREDICTIONS.md")
SVG = os.path.join(ROOT, "docs", "predictions-timeline.svg")

W = "https://en.wikipedia.org/wiki/"
N = "https://www.nobelprize.org/prizes/physics/"
SRC = {
    "w-proton-decay": ("Wikipedia, Proton decay", W + "Proton_decay"),
    "rutherford-1900": ("Rutherford 1900, Phil. Mag. 49, 1 (excerpt)", "https://web.lemoyne.edu/giunta/classicalcs/rutherhalf.html"),
    "w-radioactive": ("Wikipedia, Radioactive decay", W + "Radioactive_decay"),
    "w-alpha": ("Wikipedia, Alpha decay", W + "Alpha_decay"),
    "w-charge": ("Wikipedia, Elementary charge", W + "Elementary_charge"),
    "ar-4pi": ("Sponar et al., arXiv:1601.07053", "https://arxiv.org/abs/1601.07053"),
    "w-hbt": ("Wikipedia, Hanbury Brown and Twiss effect", W + "Hanbury_Brown_and_Twiss_effect"),
    "w-pauli": ("Wikipedia, Pauli exclusion principle", W + "Pauli_exclusion_principle"),
    "jeltes": ("Jeltes et al., Nature 445, 402 (2007)", "https://arxiv.org/abs/cond-mat/0612278"),
    "w-bec": ("Wikipedia, Bose–Einstein condensate", W + "Bose%E2%80%93Einstein_condensate"),
    "w-hom": ("Wikipedia, Hong–Ou–Mandel effect", W + "Hong%E2%80%93Ou%E2%80%93Mandel_effect"),
    "n-1933": ("Nobel Prize 1933, Dirac", N + "1933/dirac/facts/"),
    "n-1936": ("Nobel Prize 1936, Anderson", N + "1936/anderson/facts/"),
    "w-muon": ("Wikipedia, Muon", W + "Muon"),
    "w-tau": ("Wikipedia, Tau (particle)", W + "Tau_(particle)"),
    "w-bottom": ("Wikipedia, Bottom quark", W + "Bottom_quark"),
    "w-top": ("Wikipedia, Top quark", W + "Top_quark"),
    "w-generation": ("Wikipedia, Generation (particle physics)", W + "Generation_(particle_physics)"),
    "w-quark": ("Wikipedia, Quark", W + "Quark"),
    "w-qcd": ("Wikipedia, Quantum chromodynamics", W + "Quantum_chromodynamics"),
    "w-gluon": ("Wikipedia, Gluon", W + "Gluon"),
    "ali-kramer": ("Ali and Kramer, arXiv:1012.2288", "https://arxiv.org/abs/1012.2288"),
    "lindau-hof": ("Lindau Nobel Mediatheque, Hofstadter", "https://www.mediatheque.lindau-nobel.org/research-profile/laureate-hofstadter"),
    "w-radius": ("Wikipedia, Proton radius puzzle", W + "Proton_radius_puzzle"),
    "w-baryon": ("Wikipedia, Baryon asymmetry", W + "Baryon_asymmetry"),
    "w-coulomb": ("Wikipedia, Coulomb's law", W + "Coulomb%27s_law"),
    "w-maxwell": ("Wikipedia, History of Maxwell's equations", W + "History_of_Maxwell%27s_equations"),
    "w-wu": ("Wikipedia, Wu experiment", W + "Wu_experiment"),
    "n-1957": ("Nobel Prize 1957, presentation speech", N + "1957/ceremony-speech/"),
    "n-2004": ("Nobel Prize 2004, popular information", N + "2004/popular-information/"),
    "w-wz": ("Wikipedia, W and Z bosons", W + "W_and_Z_bosons"),
    "n-1984": ("Nobel Prize 1984, press release", N + "1984/press-release/"),
    "n-2013": ("Nobel Prize 2013, press release", N + "2013/press-release/"),
    "w-higgs": ("Wikipedia, Higgs boson", W + "Higgs_boson"),
    "w-ep": ("Wikipedia, Equivalence principle", W + "Equivalence_principle"),
    "w-newton": ("Wikipedia, Newton's law of universal gravitation", W + "Newton%27s_law_of_universal_gravitation"),
    "w-kepler": ("Wikipedia, Kepler's laws of planetary motion", W + "Kepler%27s_laws_of_planetary_motion"),
    "w-tests-gr": ("Wikipedia, Tests of general relativity", W + "Tests_of_general_relativity"),
    "w-eddington": ("Wikipedia, Eddington experiment", W + "Eddington_experiment"),
    "w-redshift": ("Wikipedia, Gravitational redshift", W + "Gravitational_redshift"),
    "will-2014": ("Will, Living Rev. Relativ. 17, 4 (2014)", "https://link.springer.com/article/10.12942/lrr-2014-4"),
    "w-gw": ("Wikipedia, Gravitational wave", W + "Gravitational_wave"),
    "n-2017": ("Nobel Prize 2017, press release", N + "2017/press-release/"),
    "n-1993": ("Nobel Prize 1993, press release", N + "1993/press-release/"),
    "w-bh": ("Wikipedia, Black hole", W + "Black_hole"),
    "falcke": ("Falcke, Melia and Agol, arXiv:astro-ph/9912263", "https://arxiv.org/abs/astro-ph/9912263"),
    "w-sgra": ("Wikipedia, Sagittarius A*", W + "Sagittarius_A*"),
    "n-2020": ("Nobel Prize 2020, press release", N + "2020/press-release/"),
    "w-frame": ("Wikipedia, Frame-dragging", W + "Frame-dragging"),
    "w-rotation": ("Wikipedia, Galaxy rotation curve", W + "Galaxy_rotation_curve"),
    "w-fizeau": ("Wikipedia, Fizeau experiment", W + "Fizeau_experiment"),
    "w-emission": ("Wikipedia, Emission theory (relativity)", W + "Emission_theory_(relativity)"),
    "w-mm": ("Wikipedia, Michelson–Morley experiment", W + "Michelson%E2%80%93Morley_experiment"),
    "w-thomas": ("Wikipedia, Thomas precession", W + "Thomas_precession"),
    "w-sg": ("Wikipedia, Stern–Gerlach experiment", W + "Stern%E2%80%93Gerlach_experiment"),
    "w-sr": ("Wikipedia, Special relativity", W + "Special_relativity"),
    "w-ftl": ("Wikipedia, Faster-than-light", W + "Faster-than-light"),
    "w-energy-tests": ("Wikipedia, Tests of relativistic energy and momentum", W + "Tests_of_relativistic_energy_and_momentum"),
    "w-dilation": ("Wikipedia, Time dilation", W + "Time_dilation"),
    "w-ives": ("Wikipedia, Ives–Stilwell experiment", W + "Ives%E2%80%93Stilwell_experiment"),
    "w-uncertainty": ("Wikipedia, Uncertainty principle", W + "Uncertainty_principle"),
    "pw-ozawa": ("Physics World, 20 Jan 2012", "https://physicsworld.com/a/neutrons-revive-heisenbergs-first-take-on-uncertainty/"),
    "n-1929": ("Nobel Prize 1929, de Broglie", N + "1929/broglie/facts/"),
    "w-double": ("Wikipedia, Double-slit experiment", W + "Double-slit_experiment"),
    "sorkin": ("Sorkin, arXiv:gr-qc/9401003 (1994)", "https://arxiv.org/abs/gr-qc/9401003"),
    "sinha": ("Sinha et al., arXiv:1007.4193 (Science, 2010)", "https://arxiv.org/abs/1007.4193"),
    "sep-bell": ("Stanford Encyclopedia, Bell's Theorem", "https://plato.stanford.edu/entries/bell-theorem/"),
    "w-collapse": ("Wikipedia, Wave function collapse", W + "Wave_function_collapse"),
    "w-qnd": ("Wikipedia, Quantum nondemolition measurement", W + "Quantum_nondemolition_measurement"),
    "n-2012": ("Nobel Prize 2012, popular information", N + "2012/popular-information/"),
    "w-balmer": ("Wikipedia, Balmer series", W + "Balmer_series"),
    "w-series": ("Wikipedia, Hydrogen spectral series", W + "Hydrogen_spectral_series"),
    "n-1922": ("Nobel Prize 1922, Bohr", N + "1922/bohr/facts/"),
    "n-1955": ("Nobel Prize 1955, presentation speech", N + "1955/ceremony-speech/"),
    "w-amm": ("Wikipedia, Anomalous magnetic dipole moment", W + "Anomalous_magnetic_dipole_moment"),
    "nairz": ("Nairz, Arndt and Zeilinger, arXiv:quant-ph/0105061", "https://arxiv.org/abs/quant-ph/0105061"),
    "w-second": ("Wikipedia, Second law of thermodynamics", W + "Second_law_of_thermodynamics"),
    "w-ft": ("Wikipedia, Fluctuation theorem", W + "Fluctuation_theorem"),
    "w-landauer": ("Wikipedia, Landauer's principle", W + "Landauer%27s_principle"),
    "w-echo": ("Wikipedia, Spin echo", W + "Spin_echo"),
    "w-energy": ("Wikipedia, Conservation of energy", W + "Conservation_of_energy"),
    "w-bks": ("Wikipedia, BKS theory", W + "BKS_theory"),
    "w-momentum": ("Wikipedia, Momentum", W + "Momentum"),
    "w-edh": ("Wikipedia, Einstein–de Haas effect", W + "Einstein%E2%80%93de_Haas_effect"),
    "beth": ("Orzel on Beth, Phys. Rev. 50, 115 (1936)", "https://scienceblogs.com/principles/2010/04/13/measuring-the-angular-momentum"),
    "w-charge-cons": ("Wikipedia, Charge conservation", W + "Charge_conservation"),
    "w-hubble": ("Wikipedia, Hubble's law", W + "Hubble%27s_law"),
    "n-2011": ("Nobel Prize 2011, press release", N + "2011/press-release/"),
    "w-lambda": ("Wikipedia, Cosmological constant", W + "Cosmological_constant"),
    "w-cmb": ("Wikipedia, Cosmic microwave background", W + "Cosmic_microwave_background"),
    "n-1978": ("Nobel Prize 1978, press release", N + "1978/press-release/"),
    "w-bbn": ("Wikipedia, Big Bang nucleosynthesis", W + "Big_Bang_nucleosynthesis"),
    "hoyle-tayler": ("Hoyle and Tayler, Nature 203, 1108 (1964)", "https://www.nature.com/articles/2031108a0"),
    "n-2019": ("Nobel Prize 2019, popular information", N + "2019/popular-information/"),
    "w-inflation": ("Wikipedia, Cosmic inflation", W + "Cosmic_inflation"),
    "w-flatness": ("Wikipedia, Flatness problem", W + "Flatness_problem"),
    "w-boomerang": ("Wikipedia, BOOMERanG experiment", W + "BOOMERanG_experiment"),
    "w-alpha-const": ("Wikipedia, Fine-structure constant", W + "Fine-structure_constant"),
    "w-mass-ratio": ("Wikipedia, Proton-to-electron mass ratio", W + "Proton-to-electron_mass_ratio"),
    "w-electron": ("Wikipedia, Electron", W + "Electron"),
    "w-cavendish": ("Wikipedia, Cavendish experiment", W + "Cavendish_experiment"),
    "w-hierarchy": ("Wikipedia, Hierarchy problem", W + "Hierarchy_problem"),
    "w-cc-problem": ("Wikipedia, Cosmological constant problem", W + "Cosmological_constant_problem"),
    "sw": ("Shaposhnikov and Wetterich, arXiv:0912.0208", "https://arxiv.org/abs/0912.0208"),
    "w-emc2": ("Wikipedia, Mass–energy equivalence", W + "Mass%E2%80%93energy_equivalence"),
    "w-cw": ("Wikipedia, Cockcroft–Walton generator", W + "Cockcroft%E2%80%93Walton_generator"),
    "w-shapiro": ("Wikipedia, Shapiro time delay", W + "Shapiro_time_delay"),
    "cassini": ("Bertotti, Iess and Tortora, Nature 425, 374 (2003)", "https://ui.adsabs.harvard.edu/abs/2003Natur.425..374B/abstract"),
    "w-ks": ("Wikipedia, Kochen–Specker theorem", W + "Kochen%E2%80%93Specker_theorem"),
    "w-g2": ("Wikipedia, Muon g-2", W + "Muon_g-2"),
    "w-lep": ("Wikipedia, Large Electron–Positron Collider", W + "Large_Electron%E2%80%93Positron_Collider"),
    "w-neutrino": ("Wikipedia, Neutrino", W + "Neutrino"),
    "w-geodetic": ("Wikipedia, Geodetic effect", W + "Geodetic_effect"),
    "w-nuosc": ("Wikipedia, Neutrino oscillation", W + "Neutrino_oscillation"),
    "sno05": ("SNO Collaboration, arXiv:nucl-ex/0502021", "https://arxiv.org/abs/nucl-ex/0502021"),
    "pdg-cp": ("Particle Data Group 2024, CP violation in K_L decays", "https://ccwww.kek.jp/pdg/2024/reviews/rpp2024-rev-cp-viol-kl-decays.pdf"),
    "abele-leeb": ("Abele and Leeb, arXiv:1207.2953", "https://arxiv.org/abs/1207.2953"),
    "nesv05": ("Nesvizhevsky et al., arXiv:hep-ph/0502081", "https://arxiv.org/abs/hep-ph/0502081"),
    "w-fluxq": ("Wikipedia, Magnetic flux quantum", W + "Magnetic_flux_quantum"),
    "deaver": ("Deaver and Fairbank, Phys. Rev. Lett. 7, 43 (1961)", "https://doi.org/10.1103/PhysRevLett.7.43"),
    "w-dp": ("Wikipedia, Dulong–Petit law", W + "Dulong%E2%80%93Petit_law"),
    "muller": ("Muller et al., arXiv:1212.5456", "https://arxiv.org/abs/1212.5456"),
    "bcb": ("Bertotti, Ciufolini and Bender, Phys. Rev. Lett. 58 (1987)", "https://ntrs.nasa.gov/citations/19870048215"),
}

# Theory groups for the figure and the summary: key -> (name, colour).
THEORY = {
    "GR": ("General relativity", "#0072B2"),
    "SR": ("Special relativity", "#D55E00"),
    "QM": ("Quantum mechanics", "#009E73"),
    "PT": ("Particle theory (QED, electroweak, Higgs)", "#CC79A7"),
    "BB": ("Big bang cosmology", "#B8860B"),
    "OT": ("Other (wave optics, thermodynamics)", "#5B5B5B"),
}
ORDER = ["GR", "SR", "QM", "PT", "BB", "OT"]

P, M, X = "prediction", "measurement", "mixed"

# id, counted, short result, which, theory group (prediction rows), year of prediction or of
# the later explanation (None if none), year of first measurement (None if unconfirmed),
# "theory and year" cell, "first measurement and year" cell, source keys.
ROWS = [
 ("M1", 1, "Proton never seen to decay", M, None, None, 1954,
  "None predicted it. Stability is what is seen, and baryon number conservation was written to match it (Weyl 1929, Stueckelberg 1939). The one firm prediction went the other way: Georgi and Glashow's SU(5) (1974) gave a lifetime of 10³⁰ to 10³¹ years, and experiment ruled it out.",
  "Lifetime limits from the 1950s (Reines, Cowan and Goldhaber 1954); IMB 1983; Kamiokande above 2.6 × 10³² years.",
  ["w-proton-decay"]),
 ("M2", 1, "Exponential decay with a fixed half-life", M, None, 1928, 1900,
  "Explained afterwards by quantum mechanics: tunnelling out of the nucleus (Gamow 1928; Gurney and Condon 1928). Quantum theory also expects small departures from the exponential very early and very late.",
  "Rutherford 1900: thorium emanation loses half its activity each minute.",
  ["rutherford-1900", "w-radioactive", "w-alpha"]),
 ("M4", 1, "Charge comes in whole units", M, None, None, 1909,
  "Not explained. Dirac (1931) showed that a magnetic monopole would force it, but none has been seen. Wikipedia: \"It is currently not known why isolatable particles are restricted to integer charges.\"",
  "Faraday's electrolysis (1834) led Stoney to a unit of charge (1874); Millikan and Fletcher measured it in 1909.",
  ["w-charge"]),
 ("M5", 1, "Spin one half: a full turn flips the sign", P, "QM", 1967, 1975,
  "Quantum mechanics. The sign flip was in the theory from the 1920s; Bernstein (1967) and Aharonov and Susskind (1967) showed how to see it.",
  "Rauch and others 1975, and Werner and others 1975, with neutron interferometers.",
  ["ar-4pi"]),
 ("M6", 1, "Exclusion for half spin, bunching for whole spin", X, None, 1940, 1925,
  "Exclusion was read off atomic spectra first (Pauli 1925) and tied to spin later (Pauli's spin and statistics theorem, 1940). The antibunching of fermions was then a prediction.",
  "Photon bunching: Hanbury Brown and Twiss 1956. Electron antibunching: Henny and others 1999. Helium-3 against helium-4: Jeltes and others 2007.",
  ["w-pauli", "w-hbt", "jeltes"]),
 ("M7", 1, "Identical particles (condensates, two-photon interference)", P, "QM", 1925, 1995,
  "Quantum statistics of identical particles: Bose 1924, and Einstein's prediction of a condensate, 1924 to 1925.",
  "Condensate made on 5 June 1995 (Cornell and Wieman), and by Ketterle later that year. Two photons leaving a beam splitter together: Hong, Ou and Mandel 1987.",
  ["w-bec", "w-hom"]),
 ("M8", 1, "Antiparticles", P, "QM", 1928, 1932,
  "Dirac's relativistic quantum theory, 1928: its extra solutions were read as a positive twin of the electron.",
  "Anderson found the positron in 1932.",
  ["n-1933", "n-1936"]),
 ("M9", 1, "Three copies of matter", X, None, 1973, 1936,
  "The second copy was a surprise (the muon, 1936). The third was predicted for quarks by Kobayashi and Maskawa (1973) to allow CP violation. Why there are three is unsolved.",
  "Muon: Anderson and Neddermeyer 1936. Tau: Perl, 1974 to 1977. Bottom quark 1977; top quark 1995.",
  ["w-muon", "w-tau", "w-bottom", "w-top", "w-generation"]),
 ("M10", 1, "Quarks never seen alone; charges in thirds", X, None, 1973, 1968,
  "The quark model (Gell-Mann, Zweig 1964) was built to order the known particles. Point-like parts were then found, and QCD (1973) came after. Confinement is still unproven from QCD. Gluon jets were predicted before they were seen.",
  "Point-like parts of the proton at SLAC 1968. Quark jets at SPEAR (year unconfirmed). Three-jet events at PETRA 1979. No free quark found.",
  ["w-quark", "w-qcd", "w-gluon", "ali-kramer"]),
 ("M11", 1, "The proton's size", M, None, None, 1954,
  "Not predicted. QCD (1973) is the theory of the proton's inside, but no calculation was ahead of the measurement (unconfirmed whether one has matched it since).",
  "Hofstadter, electron scattering, 1954 to 1957: about 0.7 fm. Muonic hydrogen, Pohl and others 2010: 0.842 fm.",
  ["lindau-hof", "w-radius"]),
 ("M12", 1, "More matter than antimatter", M, None, None, None,
  "Not explained. Sakharov (1967) listed what an explanation needs; the Standard Model falls short.",
  "No single date (year of the first measured ratio unconfirmed).",
  ["w-baryon"]),
 ("M14", 1, "Neutrinos change kind in flight", X, None, 1957, 1998,
  "The idea was first put forward by Pontecorvo in 1957. The Standard Model as first written gave neutrinos no mass, so it did not predict the change.",
  "A shortfall of neutrinos from the Sun, from the late 1960s (Davis). Neutrinos from the air: Super-Kamiokande 1998. The Sun's neutrinos counted by kind: SNO 2001.",
  ["w-nuosc", "sno05"]),
 ("F1", 1, "Inverse square electric force; light is its wave", X, None, 1865, 1785,
  "The force law was measured first. The match between the electric units and light's speed was measured (1855) before Maxwell explained it (1861 to 1865). Maxwell's waves were then a prediction. In Maxwell's theory light is the wave of the electric and magnetic field, so its speed is fixed by the two force constants.",
  "Coulomb 1785 (Priestley's guess 1767). Weber and Kohlrausch 1855. Hertz 1887.",
  ["w-coulomb", "w-maxwell"]),
 ("F2", 1, "The weak force tells left from right", P, "PT", 1956, 1957,
  "Lee and Yang 1956: a proposal, with experiments to test it, made to resolve odd kaon decays. Not forced by any theory of the time. A force acting on left-handed particles and right-handed antiparticles only (the V − A form) gives 3/4 for both muon-decay shape parameters, ρ and δ.",
  "Wu and others: seen December 1956, published 1957. Garwin, Lederman and Weinrich 1957.",
  ["w-wu", "n-1957"]),
 ("F3", 1, "The strong force weakens at short range", X, None, 1973, 1968,
  "Scattering off point-like parts came first. Gross and Wilczek, and Politzer (1973) explained it and predicted how the strength falls with energy, which later measurements matched.",
  "SLAC 1968 (published 1969). The falling strength was measured after 1973 (first year unconfirmed).",
  ["w-quark", "n-2004"]),
 ("F4", 1, "W, Z and gluons", P, "PT", 1968, 1983,
  "Electroweak theory of Glashow, Weinberg and Salam, complete around 1968: heavy W and Z, which carry the weak force. QCD (1973): gluons, which carry the strong force.",
  "Neutral currents 1973. W in January 1983 and Z in May 1983 (UA1, UA2). Gluon jets at PETRA 1979.",
  ["w-wz", "n-1984", "w-gluon"]),
 ("F5", 1, "A spin-0 boson coupled to mass", P, "PT", 1964, 2012,
  "The Higgs mechanism: Englert and Brout, and Higgs, 1964. Its mass was not predicted (see N6).",
  "ATLAS and CMS, 4 July 2012.",
  ["n-2013", "w-higgs"]),
 ("F6", 1, "The weak force tells matter from antimatter", M, None, 1973, 1964,
  "Not predicted. Held afterwards by a complex phase in the mixing of three families of quarks (Kobayashi and Maskawa 1973), whose size is a measured input. An exact mirror symmetry between matter and antimatter (CP) would forbid the long-lived kaon's decay to two pions; |ε| measures how far it is broken.",
  "Christenson, Cronin, Fitch and Turlay 1964.",
  ["pdg-cp"]),
 ("G1", 1, "Everything falls alike", M, None, 1907, 1586,
  "Not derived. Newton's gravity assumed it, and Einstein made it the starting point of general relativity (1907).",
  "Stevin about 1586; Newton's pendulums 1686; Bessel 1832; Eötvös 1908.",
  ["w-ep"]),
 ("G2", 1, "Inverse square gravity", M, None, 1687, 1619,
  "Explained by Newton's gravity (Principia, 1687), built on Kepler's laws.",
  "Kepler's laws from Tycho's data, 1609 to 1621. First laboratory test: Cavendish 1798.",
  ["w-kepler", "w-newton"]),
 ("G3", 1, "Light bends past the Sun", P, "GR", 1915, 1919,
  "General relativity, Einstein 1915: 1.75″. An earlier Newtonian value was half that (Soldner 1801; Einstein 1911, 0.83″).",
  "Eclipse of 29 May 1919: Dyson, Eddington and Davidson, published 1920.",
  ["w-tests-gr", "w-eddington"]),
 ("G4", 1, "Mercury's orbit turns too fast", M, None, 1915, 1859,
  "Explained by general relativity, Einstein 1915. Newton's gravity, with the other planets' pulls and the Sun's flattening, leaves about 43″ per century of the turn unexplained; general relativity gives that 43″.",
  "Le Verrier 1859.",
  ["w-tests-gr"]),
 ("G5", 1, "Clocks run slower lower down", P, "GR", 1907, 1959,
  "Einstein 1907, from the equivalence principle that general relativity is built on.",
  "Pound and Rebka, 1959 to 1960. Adams's 1925 reading of Sirius B is no longer trusted. Rocket clock 1976.",
  ["w-redshift", "will-2014"]),
 ("G6", 1, "Gravitational waves at light's speed", P, "GR", 1916, 2015,
  "General relativity, Einstein 1916: waves at light's speed with two crossed patterns of stretching (spin 2).",
  "Indirect: the binary pulsar, reported at the end of 1978. Direct: LIGO, 14 September 2015. Speed: GW170817, 17 August 2017.",
  ["w-gw", "n-2017", "n-1993"]),
 ("G7", 1, "Black holes and the shadow of Sgr A*", P, "GR", 1916, 2022,
  "General relativity: Schwarzschild's solution 1916; collapse, Oppenheimer and Snyder 1939. Falcke, Melia and Agol (1999 to 2000) predicted a shadow of about 30 µas for Sgr A*. Against general relativity's 6√3·GM/(c²D), the measured shadow gives δ = −0.08 ± 0.09 with the VLTI mass and distance and −0.04 +0.09/−0.10 with Keck's (Event Horizon Telescope 2022, Paper VI). The shadow, 48.7 ± 7.0 µas, is read from the measured ring through a calibration made with general-relativistic simulations. Black-hole mergers obeying the area theorem are a further consistency check of general relativity.",
  "The dark mass from star orbits: Genzel's and Ghez's groups, from the early 1990s (S2's orbit 2002). The image: Event Horizon Telescope, 12 May 2022.",
  ["w-bh", "falcke", "w-sgra", "n-2020"]),
 ("G8", 1, "Frame dragging", P, "GR", 1918, 2004,
  "General relativity: Lense and Thirring 1918. Schiff proposed the gyroscope test in 1960.",
  "LAGEOS satellites, Ciufolini and Pavlis 2004 (accuracy disputed). Gravity Probe B, 2011.",
  ["w-frame"]),
 ("G9", 1, "Galaxies turn too fast at the edge", M, None, None, 1975,
  "Not settled. It was a surprise. Unseen matter is the usual answer; a changed force law (Milgrom 1983) is the other.",
  "Rubin and Ford, announced 1975; Rubin, Thonnard and Ford 1980. Earlier hints: Babcock 1939.",
  ["w-rotation"]),
 ("G10", 1, "The binary pulsar's orbit shrinks", P, "GR", 1916, 1978,
  "General relativity: energy carried off by gravitational waves, Einstein 1916.",
  "Hulse and Taylor found the pulsar in 1974; Taylor's group reported the decay at the end of 1978. It now matches to half a percent.",
  ["n-1993", "will-2014"]),
 ("G11", 1, "Radar delay past the Sun", P, "GR", 1964, 1966,
  "General relativity: Shapiro 1964. Its delay is twice what the slowing of clocks near the Sun alone would give.",
  "Shapiro and others, 1966 to 1967 (published 1968). Cassini: Bertotti, Iess and Tortora 2003.",
  ["w-shapiro", "cassini"]),
 ("G13", 1, "Gravity shifts a neutron wave's phase", P, "QM", 1974, 1975,
  "Quantum mechanics with Newton's potential in Schrödinger's equation. Proposed as an experiment by Overhauser and Colella (1974; that paper was not opened, unconfirmed). The formula 2π·λ·m²·g·A/h² gives 223.80 ± 0.10 rad for the 1997 runs, which sit up to 1% below it, unexplained; Colella, Overhauser and Werner's 1975 run gave 54.3 ± 2.0 rad against 59.8.",
  "Colella, Overhauser and Werner 1975.",
  ["abele-leeb"]),
 ("G14", 1, "Discrete states of a neutron in Earth's gravity", P, "QM", 1978, 2002,
  "Quantum mechanics: Schrödinger's equation with a linear potential above a floor. Proposed for neutrons by Luschikov and Frank (1978; not opened, unconfirmed). With g it gives 13.7 and 24.0 µm for the two lowest heights, against the measured 12.2 and 21.6 µm.",
  "Nesvizhevsky and others 2002.",
  ["nesv05", "abele-leeb"]),
 ("L1", 1, "Light's speed ignores its source; partial drag in water", P, "OT", 1818, 1851,
  "The drag: Fresnel's wave theory, 1818. That theory is gone, and special relativity gives the same number (Laue 1907). Source independence is a postulate of special relativity (1905).",
  "The drag: Fizeau 1851; Michelson and Morley 1886. Source independence: de Sitter's double stars 1913; Alväger and others 1964.",
  ["w-fizeau", "w-emission"]),
 ("L2", 1, "No test finds absolute motion", M, None, 1905, 1887,
  "Explained first by a contraction (FitzGerald 1889, Lorentz 1892), then by special relativity (Einstein 1905), in which boosts keep the interval distance² − c²·time². The null result was not expected.",
  "Michelson 1881; Michelson and Morley 1887.",
  ["w-mm"]),
 ("L3", 1, "Three space directions, one time; boosts don't commute", M, None, 1926, 1925,
  "Explained by special relativity, with the interval −(ct)² + x² + y² + z²: Thomas found the missing factor ½, 1925 to 1926.",
  "The splitting in atomic spectra was known, and electron spin (Uhlenbeck and Goudsmit 1925) gave twice the measured value.",
  ["w-thomas", "w-sg"]),
 ("L4", 1, "Nothing outruns light", P, "SR", 1905, 1964,
  "Special relativity, Einstein 1905.",
  "Electron experiments from 1901 to 1915 could not at first tell the models apart. Direct test: Bertozzi 1964. A 2011 claim of faster neutrinos was an equipment fault.",
  ["w-sr", "w-energy-tests", "w-ftl"]),
 ("L5", 1, "Moving clocks run slow", P, "SR", 1905, 1938,
  "Special relativity, Einstein 1905 (Larmor had the effect in 1897).",
  "Ives and Stilwell 1938. Muons: Rossi and Hall 1941.",
  ["w-dilation", "w-ives"]),
 ("L7", 1, "Mass lost equals energy given off", P, "SR", 1905, 1932,
  "Special relativity, Einstein 1905.",
  "Cockcroft and Walton split lithium in 1932; that reaction tested the relation to 0.5% by 1933. Rainville and others 2005 is the precise test the target cites.",
  ["w-emc2", "w-cw"]),
 ("Q1", 1, "Some measurements disturb each other", X, None, 1927, 1922,
  "Stern and Gerlach set out to test the older Bohr and Sommerfeld theory. Quantum mechanics (Heisenberg 1927) explained it afterwards. The exact error and disturbance relation was a prediction (Ozawa 2003).",
  "Stern and Gerlach 1922. Neutron spin test of Ozawa's relation: Hasegawa's group 2012.",
  ["w-sg", "w-uncertainty", "pw-ozawa"]),
 ("Q2", 1, "Single particles interfere", P, "QM", 1924, 1927,
  "De Broglie's matter waves, 1924.",
  "Davisson and Germer, and Thomson, 1927. One electron at a time: Merli, Missiroli and Pozzi 1974. (Faint light: Taylor 1909.)",
  ["n-1929", "w-double"]),
 ("Q3", 1, "Paths interfere in pairs only", P, "QM", 1994, 2010,
  "Quantum mechanics: its probability rule allows no three-path term. Sorkin (1994) set out the hierarchy that makes this testable.",
  "Sinha and others 2010.",
  ["sorkin", "sinha"]),
 ("Q5", 1, "Entangled pairs beat Bell's limit", P, "QM", 1964, 1972,
  "Quantum mechanics, as Bell showed in 1964 (CHSH form 1969; the 2√2 ceiling, Tsirelson 1980).",
  "Freedman and Clauser 1972; Aspect 1982; loophole-free tests 2015.",
  ["sep-bell"]),
 ("Q6", 1, "A repeated measurement repeats", X, None, 1932, None,
  "A postulate, not a derived prediction: Heisenberg 1927, and von Neumann's projection rule 1932, written to match what repeated measurements show. Non-demolition measurement was proposed later (Braginsky and others, by 1980).",
  "First clean repeated readout: unconfirmed. Haroche's group counted photons without destroying them (year unconfirmed).",
  ["w-collapse", "w-qnd", "n-2012"]),
 ("Q7", 1, "Hydrogen's sharp spectral series", M, None, 1913, 1885,
  "Explained by Bohr's atom, 1913. Balmer's and Rydberg's formulas then predicted lines found later (Brackett 1922, Pfund 1924). Today the Rydberg constant is fitted to the 1S–2S line, and the small offset of the 1S–3S ratio from the series' 32/27 is put down to fine structure and the Lamb shift.",
  "Balmer's formula for the measured lines, 1885; Rydberg 1888.",
  ["w-balmer", "w-series", "n-1922"]),
 ("Q8", 1, "The electron's magnetic moment", M, None, 1948, 1947,
  "Explained by quantum electrodynamics: Schwinger 1948. Dirac's theory had given exactly 2. Since then theory and measurement have advanced digit by digit.",
  "Kusch and Foley 1947: about one part in a thousand above Dirac's value.",
  ["n-1955", "w-amm"]),
 ("Q9", 1, "Position and momentum can't both be sharp", P, "QM", 1927, 1969,
  "Quantum mechanics: Heisenberg 1927; the inequality proved by Kennard 1927. It follows from the canonical rule x p − p x = iħ.",
  "Neutrons through a slit: Shull, Phys. Rev. 179, 752 (1969). C70 molecules: Nairz, Arndt and Zeilinger (arXiv 2001).",
  ["w-uncertainty", "nairz"]),
 ("Q10", 1, "Contextuality", P, "QM", 1967, 2000,
  "Quantum mechanics: Bell 1966; Kochen and Specker 1967. Quantum theory gives 6 for the sum this target measures.",
  "Michler, Weinfurter and Żukowski 2000; Kirchmair and others 2009.",
  ["w-ks"]),
 ("Q11", 1, "The muon's magnetic anomaly", P, "PT", 1948, 1957,
  "Quantum electrodynamics (Schwinger's 1948 correction applies to the muon too). At today's precision the Standard Model number is still being settled; newer lattice values agree with experiment.",
  "Garwin, Lederman and Weinrich 1957; CERN 1959 to 1961; Fermilab final result 2025.",
  ["w-wu", "w-g2", "w-amm"]),
 ("Q12", 1, "Flux in a superconducting ring comes in steps", X, None, 1948, 1961,
  "London predicted in 1948 that the flux comes in steps, and of h/e. The measured step was half that, which fits electrons moving in pairs (Bardeen, Cooper and Schrieffer 1957).",
  "Deaver and Fairbank 1961; Doll and Näbauer 1961.",
  ["w-fluxq", "deaver"]),
 ("T2", 1, "Entropy rises; small falls at a known rate", X, None, 1872, 1850,
  "The second law is a summary of experience (Carnot 1824, Clausius 1850). Boltzmann explained it statistically (1872). The rate of small falls was a prediction (Evans, Cohen and Morriss 1993).",
  "Fluctuation theorem tested: Wang and others 2002.",
  ["w-second", "w-ft"]),
 ("T3", 1, "Erasing a bit costs heat", P, "OT", 1961, 2012,
  "Landauer 1961, from thermodynamics.",
  "Bérut and others 2012; Jun, Gavrilov and Bechhoefer 2014.",
  ["w-landauer"]),
 ("T4", 1, "No information lost", X, None, None, 1950,
  "A principle built into mechanics and quantum theory, not one dated prediction. Tests came as bounds.",
  "Spin echoes: Hahn 1950, found and not predicted. First kaon bound: unconfirmed.",
  ["w-echo"]),
 ("T5", 1, "Solids hold less heat than the classical rule", M, None, 1907, 1876,
  "Explained by Einstein's quantum solid (1907), then by Debye (1912). Classical physics gives every solid 3R = 24.94 J/(mol·K); in the quantum solid the atoms' vibrations freeze out as it cools.",
  "Avogadro noted in 1833 that carbon did not fit Dulong and Petit's rule. Weber found in 1876 that diamond's specific heat changes with temperature.",
  ["w-dp"]),
 ("C1", 1, "Energy is conserved", M, None, 1918, 1843,
  "Explained by Noether's theorem (found 1915, published 1918): it follows from the laws not changing with time. A 1924 proposal that it holds only on average was refuted in 1925.",
  "Mayer 1842; Joule 1843. Event by event: Bothe and Geiger, and Compton and Simon, 1925.",
  ["w-energy", "w-bks"]),
 ("C2", 1, "Momentum is conserved", M, None, 1918, 1668,
  "Explained by Noether's theorem (1918): it follows from the laws being the same everywhere.",
  "Collision rules: Huygens 1668 to 1669, Wallis 1670; Newton 1687. Event by event: Compton and Simon 1925.",
  ["w-momentum", "w-energy", "w-bks"]),
 ("C3", 1, "Angular momentum is conserved", X, None, 1908, 1609,
  "The law came from the planets (Kepler's area law) and Newton. The two experiments the target cites were predicted first: Richardson 1908, and Poynting 1909.",
  "Einstein and de Haas 1915. Beth 1936.",
  ["w-kepler", "w-edh", "beth"]),
 ("C4", 1, "Charge is conserved", M, None, 1918, 1747,
  "Explained by gauge symmetry, through Noether's theorem (1918).",
  "Proposed from experiment by Watson 1746 and Franklin 1747; Faraday's proof 1843.",
  ["w-charge-cons"]),
 ("K1", 1, "The universe expands", X, None, 1922, 1912,
  "Redshifts were being measured (Slipher from 1912) before Friedmann found expanding solutions of general relativity (1922). Lemaître put the two together in 1927, two years before Hubble.",
  "Slipher 1912 to 1917; Hubble 1929.",
  ["w-hubble"]),
 ("K2", 1, "The expansion speeds up", M, None, None, 1998,
  "Not explained. \"A complete surprise even to the Laureates.\" General relativity can hold it as a cosmological constant (Einstein 1917), but nothing gives its cause.",
  "Two supernova teams, 1998.",
  ["n-2011", "w-lambda"]),
 ("K3", 1, "Heat radiation fills space", P, "BB", 1948, 1964,
  "Hot big bang: Alpher and Herman 1948, about 5 K.",
  "Penzias and Wilson 1964 to 1965, about 3 K, not looking for it. (McKellar saw 2.3 K in 1941 without knowing what it was.) Blackbody curve: COBE 1990.",
  ["w-cmb", "n-1978"]),
 ("K4", 1, "A quarter of matter is helium", X, None, 1966, None,
  "Proposed by Alpher, Bethe and Gamow (1948), and first worked out in detail by Peebles (1966): 26 to 28%. Whether helium's abundance was already known from stars is the mixed part (Hoyle and Tayler 1964; not re-read, unconfirmed). In this picture the light elements formed in the first minutes.",
  "Year of the first measurement unconfirmed.",
  ["w-bbn", "hoyle-tayler"]),
 ("K5", 1, "Structure grew from tiny ripples", P, "BB", 1982, 1992,
  "Big bang with cold dark matter: Peebles 1982. The size of ripple predicted ahead of COBE is unconfirmed.",
  "COBE, April 1992.",
  ["n-2019", "w-cmb"]),
 ("K6", 1, "Space is flat", P, "BB", 1981, 2000,
  "Inflation: Guth 1981. (Dicke had raised the puzzle in 1969.)",
  "BOOMERanG, de Bernardis and others 2000.",
  ["w-inflation", "w-flatness", "w-boomerang"]),
 ("K7", 1, "The afterglow was hotter in the past", P, "BB", 1948, 2013,
  "Hot big bang (Alpher and Herman 1948): radiation cools as space expands, so it was hotter by 1 + z. Tolman's earlier formula (1934) is unconfirmed. Today's 2.72548 K times 1 + z = 1.89 is 5.15 K (Muller et al. quote 5.14 K), against the measured 5.08 ± 0.10 K.",
  "Muller and others 2013 is the measurement the target cites. Earlier ones, from atoms in quasar spectra, exist; the year of the first is unconfirmed.",
  ["muller", "w-cmb"]),
 ("N1", 1, "The fine-structure constant", M, None, None, 1887,
  "Not explained. \"The theory does not predict its value.\" Eddington's 137 exactly (1929) was refuted by the 1940s.",
  "The splitting it sets: Michelson and Morley 1887. Named by Sommerfeld 1916.",
  ["w-alpha-const"]),
 ("N2", 1, "Proton to electron mass ratio", M, None, None, None,
  "Not explained.",
  "Thomson's first rough ratio, 1897. Year the ratio was first known near 1836: unconfirmed (1836.12 ± 0.05 by 1951).",
  ["w-mass-ratio", "w-electron"]),
 ("N3", 1, "Muon to electron mass ratio", M, None, None, 1936,
  "Not explained. The muon itself was not expected.",
  "Anderson and Neddermeyer 1936; Street and Stevenson 1937.",
  ["w-muon"]),
 ("N4", 1, "Gravity is very weak", M, None, None, 1798,
  "Not explained: no agreed reason why gravity is so much weaker than the other forces.",
  "Cavendish 1797 to 1798.",
  ["w-cavendish", "w-hierarchy"]),
 ("N5", 1, "The size of the dark energy", M, None, None, 1998,
  "Not explained. Field theory estimates miss by 50 to 122 powers of ten. Weinberg (1987) gave only an upper limit, from the need for galaxies to form.",
  "With K2, 1998.",
  ["w-cc-problem", "w-lambda"]),
 ("N6", 1, "The Higgs boson's mass", X, None, 2009, 2012,
  "The Standard Model leaves it free. Disputed: Shaposhnikov and Wetterich (2009) got 126 GeV from a conjecture about gravity.",
  "ATLAS and CMS 2012: about 125 GeV.",
  ["w-higgs", "sw"]),
 ("M13", 1, "Three light neutrino kinds", M, None, None, 1989,
  "Not explained. The Standard Model takes three families as an input.",
  "LEP, which started in August 1989 (year of the first result unconfirmed): 2.982 ± 0.013 on Wikipedia's page.",
  ["w-lep", "w-neutrino", "w-generation"]),
 ("G12", 1, "Geodetic drift of a gyroscope", P, "GR", 1916, 1987,
  "General relativity: de Sitter 1916.",
  "The Moon's orbit by laser ranging: Bertotti, Ciufolini and Bender 1987, to about 10%. Gravity Probe B, to better than 0.5%.",
  ["w-geodetic", "bcb"]),
]

STRIKING = [
    ("M7", "Einstein predicted a new state of matter in 1925. It took seventy years to make one."),
    ("G6", "Einstein's 1916 waves were caught directly in 2015, ninety-nine years on."),
    ("K3", "Alpher and Herman's 5 K glow of 1948 was found at 3 K in 1964 by two engineers who weren't looking for it."),
]


def src(keys):
    return "; ".join("[%s](%s)" % SRC[k] for k in keys)


def counts(rows):
    by = {P: 0, M: 0, X: 0}
    th = {k: [] for k in ORDER}
    for r in rows:
        by[r[3]] += 1
        if r[3] == P:
            th[r[4]].append(r[0])
    return by, th


def target_ids():
    """The live target ids, in list order, read from RealityCheck/Targets.lean."""
    return [t["id"] for t in targets_md.read_targets() if not t["retired"]]


def check_rows(live):
    """A counted row must be a live target, and a proposal must not be one."""
    bad = [r[0] for r in ROWS if bool(r[1]) != (r[0] in live)]
    if bad:
        sys.exit("rows whose counted flag disagrees with RealityCheck/Targets.lean: " + ", ".join(bad))


def render_md():
    live = target_ids()
    check_rows(live)
    counted = [r for r in ROWS if r[1]]
    proposed = [r for r in ROWS if not r[1]]
    unwritten = [i for i in live if i not in {r[0] for r in ROWS}]
    cb, cth = counts(counted)
    pb, pth = counts(proposed)
    out = [
        "# Which came first: the prediction or the measurement",
        "",
        "![Timeline: predicted results as lines from prediction to measurement, measured-first results as diamonds](predictions-timeline.svg)",
        "",
        "Written by `scripts/predictions.py`; edit the rows in that file, not this page.",
        "",
        "The owner asked (Dec 5, 2026) to \"show where experimental results were predicted before, like where theory "
        "predicted experimental results and which theory predicted it.\" This page is that record: one row for each "
        "target in [TARGETS.md](../TARGETS.md) whose history has been written, then one for each proposal; the targets "
        "still waiting for theirs are listed at the end. It is history only. It changes no target, goal or score.",
        "",
        "How to read it:",
        "",
        "- **prediction**: a theory said it before anyone measured it.",
        "- **measurement**: it was measured first. The row names the theory that explained it afterwards, or says that none has.",
        "- **mixed**: part was measured first and part was predicted, or the history is disputed.",
        "- A target about a modern precision number is treated as the effect, not that one number.",
        "- **unconfirmed** marks a date or name that was not checked against a source read for this page. Nothing here is from memory alone.",
        "- Most sources are encyclopedia and Nobel pages, read on Dec 5 and 6, 2026, and good for dates and names. Original papers are named where one was opened.",
        "",
        "## The counted targets",
        "",
        "| Id | Result | Which came first | Theory and year | First measurement and year | Sources |",
        "|---|---|---|---|---|---|",
    ]
    for r in counted:
        out.append("| %s | %s | **%s** | %s | %s | %s |" % (r[0], r[2], r[3], r[7], r[8], src(r[9])))
    out += [
        "",
        "## Proposed, awaiting approval",
        "",
        "Not targets. Recorded so the history is ready if the owner approves them.",
        "",
        "| Proposed id | Result | Which came first | Theory and year | First measurement and year | Sources |",
        "|---|---|---|---|---|---|",
    ]
    for r in proposed or [None]:
        if r is None:
            out.append("| none at present | | | | | |")
        else:
            out.append("| %s | %s | **%s** | %s | %s | %s |" % (r[0], r[2], r[3], r[7], r[8], src(r[9])))

    out += [
        "",
        "## Summary",
        "",
        "Of the %d counted targets with a history, **%d were predicted first**, **%d were measured first** and **%d are mixed**."
        % (len(counted), cb[P], cb[M], cb[X])
        + (" Of the %d proposals: %d predicted first, %d measured first, %d mixed." % (len(proposed), pb[P], pb[M], pb[X])
           if proposed else ""),
        "",
        "### Predicted in advance, by theory",
        "",
        "| Theory | Counted targets | Proposals |",
        "|---|---|---|",
    ]
    for k in ORDER:
        out.append("| %s | %d: %s | %s |" % (
            THEORY[k][0], len(cth[k]), ", ".join(cth[k]) or "none",
            ("%d: %s" % (len(pth[k]), ", ".join(pth[k]))) if pth[k] else "none"))
    out += [
        "",
        "Three notes on that table. M8 (antiparticles) sits under quantum mechanics, though Dirac's theory was quantum "
        "mechanics joined to special relativity. F2 (the weak force tells left from right) was a proposal by Lee and Yang "
        "that no theory forced. L1's drag was predicted by Fresnel's wave theory, which has since been replaced; special "
        "relativity gives the same number.",
        "",
        "### Measured first, and what explained it",
        "",
        "| Explained afterwards by | Targets |",
        "|---|---|",
        "| Newton's gravity (1687) | G2 |",
        "| General relativity (1915) | G4. G1 is its starting assumption, not something it derives |",
        "| Special relativity (1905) | L2, L3 |",
        "| Quantum mechanics | M2 (1928), Q7 (Bohr's atom, 1913), T5 (Einstein's quantum solid, 1907) |",
        "| Quantum electrodynamics (1948) | Q8 |",
        "| The mixing of three quark families (Kobayashi and Maskawa 1973), which holds the effect and does not give its size | F6 |",
        "| Noether's theorem (1918): each conserved quantity follows from a symmetry | C1, C2, C4 |",
        "| Nothing yet | M1, M4, M11, M12, M13, G9, K2, N1, N2, N3, N4, N5 |",
        "",
        "The last row is the open list: the proton's stability and size, whole charges, the excess of matter, fast-turning "
        "galaxies, the speeding expansion, and the five numbers nature picked. No theory predicted any of them and none "
        "explains them now.",
        "",
        "### Mixed",
        "",
        "M6, M9, M10, M14, F1, F3, Q1, Q6, Q12, T2, T4, C3, K1, K4, N6. In most of these an effect was seen first, a "
        "theory explained it, and the theory then predicted something further that was found (Maxwell's waves after the "
        "electric force law; the falling strong force after the SLAC scattering; the third family of quarks after the muon).",
        "",
        "### Three striking predictions",
        "",
    ]
    for i, t in STRIKING:
        out.append("- **%s.** %s" % (i, t))
    out += [
        "",
        "### Still unconfirmed",
        "",
        "Rows with a date or name that was not checked against a source: M10 (year of the first quark jets), M11 (whether a "
        "calculation has since matched the radius), M12 and N2 (year of the first measurement), F3 (year the falling "
        "strength was first measured), Q6 (first repeated readout), T4 (first kaon bound), K4 (whether helium was measured "
        "before it was calculated), K5 (the ripple size predicted before COBE), G13 and G14 (the years the two neutron "
        "experiments were proposed), K7 (Tolman's formula, and the year of the first measurement), M13 (year of LEP's "
        "first count).",
        "",
        "## Targets whose history isn't written yet",
        "",
        "Added to the list before their row here was written, so they are not in the counts above. Each needs a row in "
        "`scripts/predictions.py` with sources that were read for it; nothing goes in from memory.",
        "",
        (", ".join(unwritten) + ".") if unwritten else "None.",
        "",
    ]
    return "\n".join(out)


def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def render_svg():
    left, right, top = 150, 1040, 96
    brk = 1880                      # the scale is squeezed before this year
    x_old, x_new = 0.12, 0.88       # share of the width before and after the break

    def x(y):
        w = right - left
        if y < brk:
            return left + w * x_old * (max(y, 1580) - 1580) / (brk - 1580)
        return left + w * x_old + w * x_new * (y - brk) / (2030 - brk)

    pred = sorted((r for r in ROWS if r[3] == P), key=lambda r: (ORDER.index(r[4]), r[5]))
    meas = sorted((r for r in ROWS if r[3] == M), key=lambda r: (r[6] is None, r[6] or 0))
    mixd = sorted((r for r in ROWS if r[3] == X), key=lambda r: (r[6] is None, r[6] or 0))
    rh = 17
    sections = [("Predicted first: line from prediction to first measurement", pred),
                ("Measured first: diamond at the measurement, dashed line to the later explanation", meas),
                ("Mixed", mixd)]
    height = top + sum(34 + rh * len(s[1]) for s in sections) + 30
    o = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 1400 %d" width="1400" height="%d" '
         'font-family="Helvetica, Arial, sans-serif" font-size="12">' % (height, height),
         '<title>Which came first: prediction or measurement</title>',
         '<rect width="1400" height="%d" fill="#ffffff"/>' % height,
         '<text x="20" y="26" font-size="18" font-weight="bold" fill="#111">Which came first: the prediction or the measurement</text>']
    # legend
    lx = 20
    for k in ORDER:
        name, col = THEORY[k]
        o.append('<line x1="%d" y1="48" x2="%d" y2="48" stroke="%s" stroke-width="4"/>' % (lx, lx + 26, col))
        o.append('<text x="%d" y="52" fill="#111">%s</text>' % (lx + 32, esc(name)))
        lx += 46 + int(6.6 * len(name))
    o.append('<circle cx="26" cy="68" r="4" fill="#fff" stroke="#111" stroke-width="1.5"/><text x="36" y="72" fill="#111">predicted</text>')
    o.append('<circle cx="112" cy="68" r="4" fill="#111"/><text x="122" y="72" fill="#111">first measured</text>')
    o.append('<path d="M232 63 l5 5 l-5 5 l-5 -5 z" fill="#111"/><text x="244" y="72" fill="#111">measured first</text>')
    o.append('<circle cx="350" cy="68" r="3.5" fill="#fff" stroke="#777" stroke-width="1.5"/><text x="360" y="72" fill="#111">explained later (no ring: not explained)</text>')
    o.append('<rect x="640" y="64" width="8" height="8" fill="#888"/><text x="654" y="72" fill="#111">mixed: first measurement</text>')
    o.append('<text x="840" y="72" fill="#555">* proposed, not a counted target. The scale is squeezed before 1880.</text>')
    # axis
    ticks = [1600, 1700, 1800, 1880, 1900, 1920, 1940, 1960, 1980, 2000, 2020]
    for t in ticks:
        o.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="#e3e3e3"/>' % (x(t), top, x(t), height - 24))
        o.append('<text x="%.1f" y="%d" text-anchor="middle" fill="#444">%d</text>' % (x(t), top - 6, t))
        o.append('<text x="%.1f" y="%d" text-anchor="middle" fill="#444">%d</text>' % (x(t), height - 8, t))
    o.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="#bbb" stroke-dasharray="2 3"/>' % (x(brk), top, x(brk), height - 24))
    y = top
    for title, rows in sections:
        y += 24
        o.append('<text x="20" y="%d" font-size="13" font-weight="bold" fill="#111">%s</text>' % (y, esc(title)))
        y += 10
        for r in rows:
            y += rh
            cy = y - 4
            rid = r[0] + ("" if r[1] else "*")
            o.append('<text x="20" y="%d" font-weight="bold" fill="#111">%s</text>' % (y, rid))
            if r[3] == P:
                col = THEORY[r[4]][1]
                a, b = x(r[5]), x(r[6])
                o.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="%s" stroke-width="3"/>' % (a, cy, b, cy, col))
                o.append('<circle cx="%.1f" cy="%d" r="4" fill="#fff" stroke="%s" stroke-width="2"/>' % (a, cy, col))
                o.append('<circle cx="%.1f" cy="%d" r="4" fill="%s"/>' % (b, cy, col))
                o.append('<text x="%.1f" y="%d" text-anchor="end" fill="%s">%d</text>' % (a - 8, y, col, r[5]))
                o.append('<text x="%.1f" y="%d" fill="#111">%d  %s</text>' % (b + 8, y, r[6], esc(r[2])))
            else:
                my, ey = r[6], r[5]
                endx = left
                if my is not None:
                    mx = x(my)
                    endx = mx
                    if r[3] == M:
                        if ey is not None:
                            ex = x(ey)
                            o.append('<line x1="%.1f" y1="%d" x2="%.1f" y2="%d" stroke="#777" stroke-width="1.5" stroke-dasharray="4 3"/>' % (mx, cy, ex, cy))
                            o.append('<circle cx="%.1f" cy="%d" r="3.5" fill="#fff" stroke="#777" stroke-width="1.5"/>' % (ex, cy))
                            endx = max(mx, ex)
                        o.append('<path d="M%.1f %d l5 5 l-5 5 l-5 -5 z" fill="#111"/>' % (mx, cy - 5))
                    else:
                        o.append('<rect x="%.1f" y="%d" width="8" height="8" fill="#888"/>' % (mx - 4, cy - 4))
                    label = "%d%s  %s" % (my, (" (explained %d)" % ey) if (r[3] == M and ey) else "", r[2])
                else:
                    label = "first measurement year unconfirmed  %s" % r[2]
                if r[3] == M and ey is None:
                    label += "  (not explained)"
                o.append('<text x="%.1f" y="%d" fill="#111">%s</text>' % (endx + 10, y, esc(label)))
    o.append('</svg>')
    return "\n".join(o) + "\n"


def main():
    md, svg = render_md(), render_svg()
    if "--check" in sys.argv:
        bad = [p for p, t in ((MD, md), (SVG, svg)) if not os.path.exists(p) or open(p, encoding="utf-8").read() != t]
        if bad:
            print("out of date: " + ", ".join(os.path.relpath(p, ROOT) for p in bad) + "; run python3 scripts/predictions.py")
            return 1
        print("docs/PREDICTIONS.md and docs/predictions-timeline.svg are up to date")
        return 0
    for p, t in ((MD, md), (SVG, svg)):
        with open(p, "w", encoding="utf-8") as f:
            f.write(t)
    print("wrote docs/PREDICTIONS.md and docs/predictions-timeline.svg")
    return 0


if __name__ == "__main__":
    sys.exit(main())
