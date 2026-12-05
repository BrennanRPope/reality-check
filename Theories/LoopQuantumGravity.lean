import RealityCheck.Basic

/-!
# Loop quantum gravity: a first-pass answer sheet

Loop quantum gravity: general relativity quantized without a background, with matter added as in the Standard
Model. Sources: Rovelli and Vidotto, Covariant Loop Quantum Gravity (2014); Ashtekar and Lewandowski,
"Background independent quantum gravity: a status report" (2004); Thiemann, Modern Canonical Quantum General
Relativity (2007); Ashtekar and Singh (2011) on loop quantum cosmology.

It quantizes gravity and space, giving discrete areas and volumes, but recovering smooth general relativity at
large scales is not fully shown, so gravity targets are partly. Matter is taken from the Standard Model, so
matter and force targets are borrowed. No loop quantum gravity result is in published Lean that we know of.

A first pass, written Dec 3, 2026, to show how a mainstream theory fares under the same rule as any other
Corrections welcome.
Only a target proved in Lean counts as met, so this sheet meets none.

It is graded on every domain and asked for the overlap tier. Loop quantum gravity does not claim to unify the
forces: it claims a quantum theory of gravity with the Standard Model's matter put on it, which is a claim to
cover every domain and, above all, the places where gravity and quanta meet (black hole interiors, the first
moments, black hole entropy are its headline results). That is what `unifies` asks for here. The overlap
answers are at the end of the sheet.
-/

namespace Theories

open RealityCheck

def loopQuantumGravity : Theory := {
  name := "Loop quantum gravity",
  unifies := true,
  overlap := [
  { id := "O1", evidence := .partly,
    origin := "Ashtekar and Bojowald (2006); Ashtekar, Olmedo and Singh (2018)",
    note := "In models cut down by symmetry the singularity is replaced by a bounce. Not derived from the full theory." },
  { id := "O2", evidence := .partly,
    origin := "Bojowald (2001); Ashtekar, Pawlowski and Singh (2006)",
    note := "Loop quantum cosmology replaces the big bang with a bounce in models cut down by symmetry. Not derived from the full theory." },
  { id := "O3", evidence := .forcedFit,
    origin := "Rovelli (1996); Ashtekar, Baez, Corichi and Krasnov (1998)",
    note := "Counting horizon states gives an entropy proportional to the area; the factor ¼ comes out only after the Barbero–Immirzi parameter is set to match it." } ],
  about := "Loop quantum gravity: general relativity quantized without a background, giving discrete areas and volumes, with matter taken from the Standard Model. Recovering smooth general relativity at large scales is not fully shown. Sources: Rovelli and Vidotto, Covariant Loop Quantum Gravity (2014); Ashtekar and Lewandowski (2004).",
  answers := [
  { id := "M1", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M2", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M4", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M5", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M6", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M7", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M8", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M9", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M10", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M11", evidence := .unproven,
    note := "Matter is taken from the Standard Model." },
  { id := "M12", evidence := .notYet,
    note := "Nothing specific." },
  { id := "F1", evidence := .unproven,
    note := "Forces other than gravity are taken from the Standard Model." },
  { id := "F2", evidence := .unproven,
    note := "Forces other than gravity are taken from the Standard Model." },
  { id := "F3", evidence := .unproven,
    note := "Forces other than gravity are taken from the Standard Model." },
  { id := "F4", evidence := .unproven,
    note := "Forces other than gravity are taken from the Standard Model." },
  { id := "F5", evidence := .unproven,
    note := "Forces other than gravity are taken from the Standard Model." },
  { id := "G1", evidence := .partly,
    note := "Built from general relativity; recovering it at large scales is not fully shown." },
  { id := "G2", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "G3", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "G4", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "G5", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "G6", evidence := .partly,
    note := "Gravitons on a flat background in spin-foam calculations; not fully shown." },
  { id := "G7", evidence := .forcedFit,
    note := "Black-hole entropy matches Bekenstein–Hawking once the Barbero–Immirzi parameter is chosen to match." },
  { id := "G8", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "G9", evidence := .notYet,
    note := "Nothing specific." },
  { id := "G10", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "G11", evidence := .partly,
    note := "Expected in the large-scale limit; not fully shown." },
  { id := "L1", evidence := .partly,
    note := "Whether discrete space keeps exact Lorentz invariance is debated." },
  { id := "L2", evidence := .partly,
    note := "Whether discrete space keeps exact Lorentz invariance is debated." },
  { id := "L3", evidence := .forcedFit,
    note := "Starts from three space dimensions and one time." },
  { id := "L4", evidence := .partly,
    note := "Causal structure in spin foams is studied, not settled." },
  { id := "L5", evidence := .partly,
    note := "Expected in the large-scale limit." },
  { id := "L7", evidence := .partly,
    note := "Expected in the large-scale limit." },
  { id := "Q1", evidence := .established,
    note := "A quantum theory: inherits quantum mechanics' rules.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q2", evidence := .established,
    note := "A quantum theory.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q3", evidence := .established,
    note := "A quantum theory: the Born rule is a starting postulate.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q5", evidence := .established,
    note := "A quantum theory.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q6", evidence := .partly,
    note := "Inherits the measurement problem." },
  { id := "Q7", evidence := .established,
    note := "A quantum theory; areas and volumes come in discrete steps too.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q8", evidence := .unproven,
    note := "From QED, taken from the Standard Model." },
  { id := "Q9", evidence := .established,
    note := "A quantum theory.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q10", evidence := .established,
    note := "A quantum theory.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "Q11", evidence := .unproven,
    note := "From the Standard Model's calculation, taken as given." },
  { id := "T2", evidence := .partly,
    note := "From statistical mechanics with a low-entropy start." },
  { id := "T3", evidence := .unproven,
    note := "From statistical mechanics, not from the theory." },
  { id := "T4", evidence := .partly,
    note := "Unitarity is expected; black-hole evaporation in the theory is not settled." },
  { id := "C1", evidence := .partly,
    note := "With no background time, energy is tied to a constraint; global energy is subtle (the problem of time)." },
  { id := "C2", evidence := .partly,
    note := "Recovered only in the large-scale limit." },
  { id := "C3", evidence := .partly,
    note := "Recovered only in the large-scale limit." },
  { id := "C4", evidence := .unproven,
    note := "From the Standard Model's gauge symmetry." },
  { id := "K1", evidence := .established,
    note := "Loop quantum cosmology expands, after a bounce in place of the Big Bang.",
    origin := "Rovelli, Quantum Gravity (2004); Ashtekar and Singh, Classical and Quantum Gravity 28 (2011)" },
  { id := "K2", evidence := .forcedFit,
    note := "Needs a cosmological constant chosen to match." },
  { id := "K3", evidence := .unproven,
    note := "Needs the hot Big Bang with Standard Model matter." },
  { id := "K4", evidence := .unproven,
    note := "Needs Standard Model nuclear physics." },
  { id := "K5", evidence := .partly,
    note := "Loop quantum cosmology computes early ripples; not settled against data." },
  { id := "K6", evidence := .notYet,
    note := "Nothing specific." },
  { id := "N1", evidence := .unproven,
    note := "Taken from the Standard Model, which fits it." },
  { id := "N2", evidence := .unproven,
    note := "Taken from the Standard Model, which fits it." },
  { id := "N3", evidence := .unproven,
    note := "Taken from the Standard Model, which fits it." },
  { id := "N4", evidence := .notYet,
    note := "Not explained." },
  { id := "N5", evidence := .forcedFit,
    note := "A parameter chosen to match." },
  { id := "N6", evidence := .unproven,
    note := "Taken from the Standard Model, which fits it." }
] }

end Theories
