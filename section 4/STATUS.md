# Section 4 status

Complete (22 December 2026). Every row of `TARGETS.md` is proved or reused, except the one marked not
formalized. The section root `NewtonTreeSection4.lean` imports the eleven modules:

* `Bezout`: Convention 4.1.
* `ChildPoly`, `ChildNewton`, `Substitution`: the transform of a polynomial and Lemma 4.2.
* `Tree`: Definition 4.3; `TreeFormula`: Theorem 4.4.
* `Multiplicity`: Proposition 4.5 (a).
* `PathLemma`, `Separable`, `Branch`, `Finiteness`: Proposition 4.5 (b), by an algebraic route that is
  not the paper's (note 3 of `TARGETS.md`).

Checks: `lake build` passes with no warning from the files of this section, and the axiom audit
`verification/AxiomAudit.lean` passes (406 declarations in Sections 2-5, all depending only on
`propext`, `Classical.choice` and `Quot.sound`). There is no `sorry`, `admit`, `axiom` or
`native_decide` in the Lean code.
