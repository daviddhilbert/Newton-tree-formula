# Section 5 status

Complete (22 December 2026). Every row of `TARGETS.md` is proved, except the rows of equations (5.1)
and (5.2) (internal to a proof that Lean replaces) and of Remark 5.5 (not formalized). The section root
`NewtonTreeSection5.lean` imports the twelve modules:

* `Products`: Definition 5.1 (1) and Lemma 5.3; `Multiplicity`: Definition 5.1 (2).
* `LeadingTerms`, `Presentations`: tools for the proof of Theorem 5.2.
* `RadialMult`, `RadialOne`, `ContactMult`: Theorem 5.2.
* `Factorization`, `Every`, `EveryContact`, `EveryTube`: Theorem 5.4 and the Main Theorem of the
  introduction.
* `SquarefreeCase`: the paragraph after Theorem 5.4.

Checks: `lake build` passes with no warning from the files of this section, and the axiom audit
`verification/AxiomAudit.lean` passes (406 declarations in Sections 2-5, all depending only on
`propext`, `Classical.choice` and `Quot.sound`). There is no `sorry`, `admit`, `axiom` or
`native_decide` in the Lean code.
