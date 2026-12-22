# Section 5 targets

Section 5 (Multiple factors) of the paper `paper/newton-tree.tex`: Definition 5.1, Theorem 5.2 (a), (b),
the transform `R_1` before Lemma 5.3, Lemma 5.3 (a), (b), Theorem 5.4 (a), (b), (c) and the paragraph
after Theorem 5.4; also the Main Theorem of the introduction and its identity (1.2), which are
Theorem 5.4 for the tube. Remark 5.5 is not formalized (last row). Equations (5.1) and (5.2) are internal
to the proof of Theorem 5.2 (a) and are not stated (row of the proof of Theorem 5.2 (a)).

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started); **proof-internal**
(a step of a proof of the paper that Lean does not state); **not formalized**.

Every row is proved and imported by the section root `NewtonTreeSection5.lean`, except the rows of
equations (5.1), (5.2) (proof-internal) and of Remark 5.5 (not formalized); the same pairs at
corresponding nodes hold by definition (22 December 2026; `lake build` and the axiom audit pass, see
`STATUS.md`).

All declarations are in the namespace `NewtonTree.Section5`; Section 4 declarations are in
`NewtonTree.Section4`, Section 3 in `NewtonTree.Section3`, Section 2 in `NewtonTree.Section2`, [TS]
declarations in `AllExponent.SectionN`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Definition 5.1 (1): the initial form `R_q` | `initialForm` | `Products` | proved (definition) |
| Definition 5.1 (1): `R_q = G^{i_R} F^{j_R} Q_R(F^r/G^p)` | `definition_5_1_initialForm` | `Products` | proved |
| Definition 5.1 (1): `Q_R(0) ≠ 0` | `definition_5_1_edgePoly_zero` | `Products` | proved |
| After Definition 5.1: `R_q = R(0, 0)` if `R(0, 0) ≠ 0` | `definition_5_1_constant` | `Products` | proved |
| After Definition 5.1: `(i_R, j_R) ≠ (0, 0)` if `R(0, 0) = 0` | `definition_5_1_base_ne_zero` | `Products` | proved |
| Before Lemma 5.3: the transform `R_1` of a nonzero `R`, with `k_0(R)`, and `R(G, F) = (U/c)^{k_0(R)} R_1(G_1, F_1)` on `A_1` | Section 4: `childPoly R q c`, `childShift R q`, `lemma_4_2_b` (for every `q > 0`, `c ≠ 0`) | Section 4: `ChildPoly`, `Substitution` | proved (Section 4) |
| Lemma 5.3 (a): `(RR')_q = R_q R'_q` | `lemma_5_3_a_initialForm` | `Products` | proved |
| Lemma 5.3 (a): the base points add | `lemma_5_3_a_faceBase` | `Products` | proved |
| Lemma 5.3 (a): `Q_{RR'} = Q_R Q_{R'}` | `lemma_5_3_a` | `Products` | proved |
| Lemma 5.3 (b): `k_0(RR') = k_0(R) + k_0(R')` | `lemma_5_3_b_shift` | `Products` | proved |
| Lemma 5.3 (b): `(RR')_1 = R_1 R'_1` | `lemma_5_3_b` | `Products` | proved |
| After Lemma 5.3: transforms of nonzero polynomials are nonzero | `childPoly_ne_zero`, `nodePoly_ne_zero_of_steps` | `Products` | proved |
| After Lemma 5.3: transforms of products along a path | `nodePoly_mul`, `nodePoly_prod`, `nodePoly_pow` | `Products` | proved |
| Definition 5.1 (2): the set `Â` and the function `H` | `hatDomain`, `hatBase`, `hatY`, `hatG`, `hatF`, `hatMap` | `Multiplicity` | proved (definitions) |
| Definition 5.1 (2): the value of `H` | `hatMap_apply` | `Multiplicity` | proved |
| Definition 5.1 (2): `𝒮_H([Â^γ])` and `D^{A,μ}_q(c; P'')` | `dmuClassOn`, `dmuClass` | `Multiplicity` | proved (definitions) |
| Proof of Theorem 5.2, Step 1: the leading term at a non-root; a root gives an edge slope | `edge_rv_nonroot`, `mem_edgeSlopes_of_isRoot` | `LeadingTerms` | proved |
| Theorem 5.2 (a): `𝒮_H([Â^γ]) = D^{A,μ}_q(c; P'')` | `theorem_5_2_a` | `RadialMult` | proved |
| Theorem 5.2 (a): `𝒮_H([Â ∩ {p v(G) ∈ I}]) = χ_b(I) D^{A,μ}_q(c; P'')` (from the proof) | `theorem_5_2_a_values` | `RadialMult` | proved |
| Proof of Theorem 5.2 (a): equations (5.1) and (5.2) | (5.1) and the coefficient `∑_ν b_ν E_ν` of (5.2) are not stated; the normalized consequence of (5.2), `𝒮_H([Â ∩ {p v(G) ∈ I}]) = χ_b(I) D^{A,μ}_q(c; P'')`, is `theorem_5_2_a_values` | `RadialMult` | proof-internal; Lean proves Theorem 5.2 (a) by cone charts and a shift of the last coordinate (note 2) |
| Theorem 5.2 (a): `D^{A,1}_q(c; P'') = D^A_q(c)` | `theorem_5_2_a_one` | `RadialOne` | proved |
| Proof of Theorem 5.2 (b), Steps 3-4: presentations with extra coordinates | `presentationDomainGen`, `presentationObjectGen`, `volume_presentation_gen`, `Eb_presentationObjectGen_eq` | `Presentations` | proved |
| Theorem 5.2 (b) | `theorem_5_2_b` | `ContactMult` | proved |
| Theorem 5.2: `μ = 1`, `P'' = 1` gives Theorem 3.2 (d) | `theorem_5_2_b_simple` | `ContactMult` | proved |
| Theorem 5.4: the factorization | `Factorization`, `exists_factorization` | `Factorization` | proved |
| Theorem 5.4: `P_red`, `∏ P_l^{μ_l}`, `P_red` squarefree, `𝒯_red` finite | `Factorization.red`, `Factorization.main`, `Factorization.squarefree_red`, `Factorization.finite_tree`, `Factorization.tree`, `Factorization.mem_tree` | `Factorization` | proved |
| Theorem 5.4: transforms of the factors at a node | `Factorization.nodePoly_main`, `Factorization.nodePoly_red` | `Factorization` | proved |
| Theorem 5.4 (a): `μ^v_κ(c)`, `P''_{v,κ,c}` | `Factorization.rootMult`, `Factorization.rootCofactor` | `Factorization` | proved (definitions) |
| Theorem 5.4 (a): same edge slopes | `theorem_5_4_a_slopes` | `Factorization` | proved |
| Theorem 5.4 (a): same roots | `theorem_5_4_a_roots` | `Factorization` | proved |
| Theorem 5.4 (a): exactly one factor at a simple root | `theorem_5_4_a_factor` | `Factorization` | proved |
| Theorem 5.4 (a): that factor (simple root, vanishing at the origin, `P_v = (P_l)_v^{μ_l} P''`) | `theorem_5_4_a_factor_simple` | `Factorization` | proved |
| Theorem 5.4 (a): the terms `K^v_κ(c)` and the terms of a node | `multContactTerm`, `multNodeTerm` | `Every` | proved (definitions) |
| Theorem 5.4 (a): the identity | `theorem_5_4_a` | `Every` | proved |
| Theorem 5.4 (b) | `theorem_5_4_b` | `EveryContact` | proved |
| Theorem 5.4 (c): the tube pair | `tubePair` | `EveryTube` | proved (definition) |
| Theorem 5.4 (c) | `theorem_5_4_c` | `EveryTube` | proved, as [TS] states its Main Theorem: Lean identifies the left side with [TS]'s Milnor class `milnorOp` of `P(g, f)` on the tube; its identification with the motivic Milnor fiber of Denef and Loeser after inverting `𝕃` is that of [TS] Section 2, in full on affine space, and for other smooth `X` through an étale chart taken as data upstream (note 1) |
| Theorem 5.4 (c): the vanishing case | `theorem_5_4_c_vanishing` | `EveryTube` | proved |
| Main Theorem of the introduction (a): the finite identity (1.2) for regular `g`, `f` vanishing at `o` | `theorem_5_4_c` (its second part is (1.2), with the left side [TS]'s `milnorOp` of `P(g, f)` on the tube), from `theorem_5_4_a` for the pair `tubePair Fs g f` of the tube; the finite set of nodes is `Factorization.tree` | `EveryTube`, `Every` | proved, for `X = V(F_1, …, F_k) ⊆ 𝔸^n` and polynomial `g`, `f`, as [TS] states its Main Theorem (row of Theorem 5.4 (c)) |
| Main Theorem of the introduction (b): the corrections `K^v_κ(c)` vanish outside a finite set `E(A_v, G_v, F_v)` | `theorem_5_4_b`, with a finite `E` from Section 2's `lemma_2_7` for the pair of the node (a pair by Section 4's `isPair_nodePair`) | `EveryContact` | proved |
| Main Theorem of the introduction (c): the image of (1.2) in `K^μ̂ Var_ℂ[𝕃^{-1}]` is the motivic Milnor fiber | `theorem_5_4_c`, `theorem_5_4_c_vanishing` | `EveryTube` | proved, with the qualification of the row of Theorem 5.4 (c) |
| Equation (1.2) | the second part of `theorem_5_4_c` (on the tube); `theorem_5_4_a` for every pair | `EveryTube`, `Every` | proved |
| After Theorem 5.4: all `μ_l = 1`, so `P = P_0 P_red` | `theorem_5_4_squarefree_mult` | `SquarefreeCase` | proved |
| After Theorem 5.4, claim (a): the same shape | `theorem_5_4_squarefree_tree` (the two trees have the same nodes) | `SquarefreeCase` | proved |
| After Theorem 5.4, claim (a): the same pairs | `nodePair D v` depends only on the pair and the path `v`, not on the polynomial (docstring of `theorem_5_4_squarefree_terms`) | `SquarefreeCase` | holds by definition |
| After Theorem 5.4, claim (b): the same Newton polygon and edge slopes; edge polynomials that differ by `P_0(0, 0)`, so the same roots with the same multiplicities | `theorem_5_4_squarefree_terms` (i), (ii) | `SquarefreeCase` | proved |
| After Theorem 5.4, claim (c): the same terms `T^v_κ`, `Ψ̇^v_κ`, `Ψ̈^v_κ`, `C^v_κ(c)`, `K^v_κ(c)` (Definition 3.1) | `theorem_5_4_squarefree_terms` (iii)-(v) | `SquarefreeCase` | proved |
| After Theorem 5.4, claim (c): at a root simple for `(P_red)_v`, `μ^v_κ(c) = 1`, `D^{A_v, 1}_{q^v_κ}(c; P''_{v,κ,c}) = D^{A_v}_{q^v_κ}(c)`, and the contact terms `K^v_κ(c)` of Theorems 5.4 and 4.4 (b) agree; the terms of a node agree | `theorem_5_4_squarefree` | `SquarefreeCase` | proved |
| After Theorem 5.4, claim (d): the identity of Theorem 5.4 (a) is that of Theorem 4.4 (b), term by term | `theorem_5_4_squarefree_identity` | `SquarefreeCase` | proved |
| Remark 5.5 (the limits of the identity) | none | none | not formalized: commentary on the limits of the identity |

## Notes

1. **Deliberate differences from the paper**.
   * Generality of the pairs: as in Section 2 (its `TARGETS.md`, note 1), `A ⊆ VF^n` is any set
     definable over `ℂ` and `G`, `F` are maps definable over `ℂ`; the positivity of a pair is the
     hypothesis `IsPair A G F`, and the tube is a special case. Theorems 5.2 and 5.4 (a), (b) and the
     paragraph after Theorem 5.4 are stated for such pairs; the tube enters only in Theorem 5.4 (c) and
     the Main Theorem of the introduction.
   * The Main Theorem of the introduction, its identity (1.2) and Theorem 5.4 (c) are stated as [TS]
     states its Main Theorem (`section 8/TARGETS.md` of [TS], note 4): `X = V(F_1, …, F_k) ⊆ 𝔸^n`, and
     `g`, `f` complex polynomials vanishing at the origin `o`. The left side is [TS]'s Milnor class
     `milnorOp` of `P(g, f)` on the tube. Its identification with the motivic Milnor fiber of Denef and
     Loeser after inverting `𝕃` is that of [TS] Section 2 (`section 2/TARGETS.md` of [TS], notes 2
     and 6): in full on affine space, and for other smooth `X` through an étale chart, which is taken
     as data upstream (diamond-integral's hypothesis `Milnor.EtaleChart`).
   * The transform `R_1` defined before Lemma 5.3 is Section 4's `childPoly R q c`, for every `q > 0`
     and `c` (the paper takes an edge slope and `c ≠ 0`); the identity `R(G, F) = (U/c)^{k_0(R)}
     R_1(G_1, F_1)` on `A_1` is Section 4's `lemma_4_2_b`, which holds for every polynomial.
   * Equations (5.1) and (5.2) are internal to the paper's proof of Theorem 5.2 (a), which Lean does
     not follow (note 2); only the normalized consequence of (5.2) is stated
     (`theorem_5_2_a_values`).
   * `initialForm` and the Lemma 5.3 statements are for every slope `q > 0`, not only edge slopes;
     `definition_5_1_edgePoly_zero`, `definition_5_1_base_ne_zero` hold for every `q`.
   * `m_R(u, w)` of Definition 5.1 (1) is used only inside the proof of Theorem 5.2 (b) and has no
     public declaration.
   * The set `Â^γ` is `Â ∩ {p v(G) = γ}` with `Â = A^c_q × VF^×` definable over `ℂ` (the last coordinate
     is `y`), and `𝒮_H([Â^γ])` is [TS] `milnorOnValues` with the function `G^p` and the value set
     `{γ}`; `dmuClassOn` allows any rational polyhedral value set `I`.
   * Theorem 5.2 (a) does not assume `P'` (it does not occur in (a)); the identity
     `𝒮_H([Â ∩ {p v(G) ∈ I}]) = χ_b(I) D^{A,μ}_q(c; P'')` of the proof is stated for every rational
     polyhedral `I ⊆ Γ_{>0}` (`theorem_5_2_a_values`), as Lemma 2.9 (a) is.
   * Theorem 5.2 (b): `c ≠ 0` is not a hypothesis (a simple root of `Q_{P'}` is nonzero). The contact
     class is Section 3's `edgeContactClass` (on [TS] `contactSet`, the set
     `{GF ≠ 0, v(U − c) > 0}` for `c ≠ 0`).
   * Theorem 5.4: the factorization is data (`Factorization P`), and every statement holds for every
     factorization; one exists for every nonzero `P` (`exists_factorization`). `μ^v_κ(c)` and
     `P''_{v,κ,c}` are defined as the sum of the multiplicities, and the product of the powers of the
     transforms, of the factors whose edge polynomial has, resp. has not, the root `c`; at a root
     simple for `(P_red)_v` there is exactly one factor with the root (`theorem_5_4_a_factor`), so
     they are the paper's (`theorem_5_4_a_factor_simple`).
   * Theorem 5.4 (a): the sums over `κ` are over `regionLowers P_v` (vertex terms) and
     `edgeSlopes P_v` (edge and contact terms), as in Sections 3-4.
   * Theorem 5.4 (b): "at an exceptional pair the identity retains `C^v_κ(c)`" is the definition of
     `K^v_κ(c)` and is not a separate statement.
   * Theorem 5.4 (c): stated as [TS] states its Main Theorem (`section 8/TARGETS.md` of [TS], note 4):
     the left side is [TS]'s `milnorOp` of the polynomial `P(g, f)` on the tube (the motivic Milnor
     fiber, after [TS] Section 2); the identification holds without hypothesis (iv); the vanishing
     near `o` is stated algebraically.
   * The paragraph after Theorem 5.4: "the same shape" is "the two trees have the same nodes"
     (`theorem_5_4_squarefree_tree`), and "the same pairs" holds by definition (`nodePair D v` does not
     depend on the polynomial). The node polynomials of `P` and of `P_red` differ by the transforms of
     `P_0` when `P_0` is not constant (for instance `P = G(1 + F)`). Claims (b) and (c) are
     `theorem_5_4_squarefree_terms`, at every node of `𝒯(P)`, without the hypothesis `P(0, 0) = 0`;
     its claim (v) compares the contact classes and contact terms of Definition 3.1 for every `c ∈ ℂ`,
     not only at the roots where the paper defines them. The comparison of the contact terms of the
     identity of Theorem 5.4 (a) at the roots simple for `(P_red)_v` is `theorem_5_4_squarefree`, and
     claim (d) is `theorem_5_4_squarefree_identity`.
2. **Proofs.**
   * Theorem 5.2 (a) does not follow the paper's product presentation of `Â = A^c_q × VF^×`. It uses
     ordinary cone charts of `Â` for the leading terms of `G^p` and `H` ([TS] Lemmas 3.2 and 3.3 over
     `ℂ`), the definable bijection `(x, y) ↦ (x, y G(x)^{-pN})` of `Â` (which replaces `H` by
     `H G^{-pμN}` and keeps `v(G)`), [TS] Corollary 4.3 on each chart with one Kummer object per chart,
     and the walls of the cone slices of Section 2 (`exists_walls_coneSlice`): for `μN` beyond every
     wall, the chart values at `p v(G) = γ` are those of the cone slices at `μN + 1/γ`, so
     `γ ↦ 𝒮_H([Â^γ])` is constant on `ℚ⁺` (`theorem_5_2_a`); [TS] Proposition 5.1 (b) with the empty set
     of walls then gives `χ_b(I) D^{A,μ}_q(c; P'')` for every `I` (`theorem_5_2_a_values`). The case
     `μ = 1` is the paper's Step 3 (the bijection `(x, y) ↦ (x, y P''(G, F))`, the product formula and
     `Vol(rv(t)^♯) = 1`).
   * Theorem 5.2 (b) is the paper's Steps 1-5: the contact set `𝒞` and the set `Ĉ = Â ∩ {rv H = rv t,
     0 < m < 1}` are presented by the same `RV`-data `T = {(u, w, ρ) : (u, w) ∈ Ω_{q,c},
     ρ^μ λ''(u, w) = rv(t), vrv ρ > m_{P'}(u, w)}` with the lifting coordinates `(a, P'(a, b))` and
     `(a, b, y)` (`Presentations`; Hensel's lemma for `P'` is Section 3's `edge_hensel`), `𝔼_b` only
     depends on the underlying sets ([TS] (2.1)), and `Ĉ` is the Milnor fiber of `H` on
     `Â ∩ {p v(G) ∈ (0, pr/L)}`, `L = L_q(μ V_{P'} + V_{P''})`, whose class is `−D^{A,μ}_q(c; P'')` by
     `theorem_5_2_a_values`.
   * Theorem 5.4 (a): Step 1 by [TS] Lemma 4.4 (`rv(P_0(G, F)) = P_0(0, 0)` on a pair); Step 2 is the
     recursion of Section 4's `theorem_4_4_a`, on the tree of `P_red`, with the node polynomials of
     `∏ P_l^{μ_l}`. Theorem 5.4 (b): Theorem 5.2 (b) with `P' = (P_l)_v`. Theorem 5.4 (c): [TS]
     `milnorOpC_tubeC` and `milnorOp_tubeC_eq_zero_of_vanishing`.
   * The paragraph after Theorem 5.4: the comparison of the node terms (`theorem_5_4_squarefree`) does
     not use `P(0, 0) = 0`, which is kept as in the paper. `theorem_5_4_squarefree_terms` follows the
     paper: `P̃_v = (P_0)_v (P_red)_v` (Lemma 5.3 along the path), `(P_0)_v(0, 0) = P_0(0, 0)`, so the
     initial forms of `(P_0)_v` are that constant; the vertex terms agree since they depend only on the
     pair and the Newton polygon, `Ψ̇` and `C` by [TS] Lemma 4.4 on the pair of the node, and `Ψ̈` by
     Theorem 3.2 (b) (`Ψ̈ = ∑_c D^A_q(c)` over the roots of the edge polynomial) and (ii).
