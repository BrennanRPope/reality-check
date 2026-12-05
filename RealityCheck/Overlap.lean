import RealityCheck.Basic

/-!
# Reality Check: the overlap tier

Consistency requirements for where domains meet and data is scarce or absent. **These are not measurements.**
They are not experimental targets, they have their own ids (`O1`, `O2`, ...), they are never counted in the
experimental score, and only a theory that claims to unify everything (`unifies := true`) is asked for them.
Each one says what it is grounded in, and says so plainly when that is a theoretical result.

One entry per requirement: `o id meets title requirement grounded sources`. `meets` lists the domains that meet
there. Ids are permanent. New requirements need the owner's yes; candidates are listed under "Proposed, awaiting
approval" in TARGETS.md and are not in this list.

No overlap requirement has a Lean goal yet, so none can be shown as met: a theory's answer says where it stands
(in the literature, partly, unproven, not yet, ruled out) and nothing here can be labelled Derived.
-/

namespace RealityCheck

def overlapTier : List Overlap := [
  o "O1" [.gravity, .quantum] "Black hole interiors"
    "The theory says what happens to matter that falls into a black hole all the way in. Its own equations keep giving finite answers there: no place where a predicted density, curvature or tidal force is infinite, and no path of a falling body that simply ends. Outside the horizon it gives what is measured (G5, G6 and, once it has a window, G7)."
    "A consistency requirement, not a measurement. Nothing inside a horizon has been observed, and nothing there can be seen from outside. It is grounded in a theorem: general relativity, given a trapped surface and matter with non-negative energy density, predicts paths that end after a finite time (Penrose 1965; Hawking and Penrose 1970), so general relativity predicts that its own description stops. What is observed is the outside only: horizon-scale images and mergers (G6, G7)."
    "Penrose, Phys. Rev. Lett. 14, 57 (1965); Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973)",
  o "O2" [.cosmology, .gravity, .quantum, .particles] "The very early universe"
    "The theory's history of the universe can be followed back past the first minutes with its own equations still giving finite answers: no moment at which a predicted density, temperature or curvature is infinite, and no moment before which the theory says nothing. From the first minutes on it gives the expansion and the relics that are measured (K1, K3, K4)."
    "A consistency requirement, not a measurement. The earliest times with direct data are the first minutes (the light elements, K4) and about 380,000 years (the afterglow, K3); nothing earlier has been measured. It is grounded in theorems: general relativity with ordinary matter predicts that an expanding universe has paths that end a finite time ago (Hawking and Penrose 1970), and a universe that has on average been expanding can't be continued back for ever (Borde, Guth and Vilenkin 2003)."
    "Hawking and Penrose, Proc. R. Soc. Lond. A 314, 529 (1970); Hawking and Ellis, The Large Scale Structure of Space-Time (1973); Borde, Guth and Vilenkin, Phys. Rev. Lett. 90, 151301 (2003)",
  o "O3" [.gravity, .quantum, .thermal] "Black hole entropy"
    "Counting the theory's own microscopic states of a black hole gives the Bekenstein–Hawking entropy for large black holes: S = k·c³·A/(4·G·ħ), a quarter of the horizon's area A in Planck units, with the factor ¼ coming out of the count and not put in."
    "A consistency requirement, not a measurement. The area formula is a theoretical result: Bekenstein (1973) argued that a black hole's entropy is proportional to its horizon area, and Hawking (1975) fixed the factor ¼ by calculating, with quantum fields on a curved background, that a black hole radiates at temperature ħc³/(8πGMk). That radiation has never been detected (for a black hole of the Sun's mass it is about 6 × 10⁻⁸ K, far below the afterglow's 2.7 K), and no black hole's entropy has been measured. What has been checked against data is only that horizon area did not shrink in one merger (Isi et al. 2021), which TARGETS.md records under G7 as a consistency check of general relativity."
    "Bekenstein, Phys. Rev. D 7, 2333 (1973); Bardeen, Carter and Hawking, Commun. Math. Phys. 31, 161 (1973); Hawking, Commun. Math. Phys. 43, 199 (1975); Isi et al., Phys. Rev. Lett. 127, 011103 (2021)"
]

/-- Every overlap requirement is where at least two domains meet. -/
theorem every_overlap_meets_two : overlapTier.all (fun r => decide (2 ≤ r.meets.length)) = true := by decide

end RealityCheck
