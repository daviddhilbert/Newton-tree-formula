# Section 3 status

Complete (21 December 2026). Every row of `TARGETS.md` is proved. The section root
`NewtonTreeSection3.lean` imports the thirteen modules:

* `NewtonDefs`, `NewtonData`: the Newton data and their properties.
* `Dominance`: the dominant monomials (Step 1 of the proof of Theorem 3.2); `Terms`: the regions and
  Definition 3.1.
* `RegionPart`, `EdgePart`, `Decomposition`: Theorem 3.2 (a), (b); `Vertex`: Theorem 3.2 (c).
* `Hensel`, `Contact`: Theorem 3.2 (d). It follows the proof of [TS] Theorem 7.6 with a new Hensel
  step (`edge_hensel`): for a simple root of the edge polynomial, `b ↦ P(a, b)` is a bijection from a
  leading-term fiber onto a ball, with an arbitrary remainder.
* `Uniform`: Theorem 3.2 (e); `Comparison`, `ComparisonPoly`: Corollary 3.5 (a), (b).

Checks: `lake build` passes with no warning from the files of this section, and the axiom audit
`verification/AxiomAudit.lean` passes (406 declarations in Sections 2-5, all depending only on
`propext`, `Classical.choice` and `Quot.sound`). There is no `sorry`, `admit`, `axiom` or
`native_decide` in the Lean code.
