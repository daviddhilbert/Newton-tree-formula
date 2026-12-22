# Section 2 status

Complete (21 December 2026). Every row of `TARGETS.md` is proved, or reuses a declaration proved in
[TS]. The section root `NewtonTreeSection2.lean` imports the twelve modules:

* `Basic`: Definitions 2.1 and 2.2 (1); `Tube`: the tube gives a pair.
* `Slices`, `Integrals`: slice functions of monomials, jumps, and Lemma 2.3 (b).
* `ConeDefs`, `ConeSlices`, `ChartFormula`, `Walls`: Lemma 2.3 (a), one finite set of walls for all
  monomials, through cone charts and [TS] Corollary 4.3 (`ChartFormula`) and a scaling argument on the
  cones (`ConeSlices`).
* `Mixed`: Lemma 2.4; `Tails`: Lemma 2.5.
* `Exceptional`: Lemma 2.7; `Radial`: Definition 2.8 and Lemma 2.9.

Checks: `lake build` passes with no warning from the files of this section, and the axiom audit
`verification/AxiomAudit.lean` passes (406 declarations in Sections 2-5, all depending only on
`propext`, `Classical.choice` and `Quot.sound`). There is no `sorry`, `admit`, `axiom` or
`native_decide` in the Lean code.
