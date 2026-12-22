# Section 3 targets

Section 3 (The decomposition along the Newton polygon) of the paper `paper/newton-tree.tex`: the
Newton data, the regions, Definition 3.1, Theorem 3.2 (a)-(e) and Corollary 3.5 (a), (b). Remarks 3.3
and 3.4 are not formalized.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started).

All declarations are in the namespace `NewtonTree.Section3`; [TS] declarations are in
`AllExponent.SectionN`, Section 2 declarations in `NewtonTree.Section2`.

All rows are proved and imported by the section root `NewtonTreeSection3.lean` (21 December 2026;
`lake build` and the axiom audit pass, see `STATUS.md`).

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Newton data, slope-indexed (faces, edge slopes, end points, edge polynomials, slope intervals) | `expPt`, `expPt_zero`, `expPt_one`, `slopeWeight`, `newtonFace`, `pairSlope`, `edgeSlopes`, `faceBase`, `faceTop`, `faceStep`, `edgePoly`, `edgeLevel`, `regionLowers`, `upperSlope` | `NewtonDefs` | proved (definitions) |
| Newton data in the paper's indexing (`h_P`, `q_κ`, `V_κ`) | `edgeList`, `numEdges`, `edgeSlope`, `vertex` | `NewtonDefs` | proved (definitions) |
| Edge slopes | `mem_edgeSlopes` | `NewtonData` | proved |
| Faces and slope intervals: basic facts (used in the proofs) | `newtonFace_subset`, `slopeWeight_le_of_mem_newtonFace`, `newtonFace_nonempty`, `faceBase_mem`, `faceTop_mem`, `faceBase_le`, `le_faceTop`, `eq_of_mem_newtonFace`, `faceStep_spec`, `faceStep_injOn`, `edgePoly_coeff`, `edgePoly_coeff_zero`, `edgePoly_natDegree`, `edgePoly_leadingCoeff`, `edgePoly_ne_zero`, `edgePoly_root_ne_zero`, `edgeSlopes_pos`, `edgePoly_natDegree_pos`, `sum_newtonFace_eq`, `regionLowers_nonneg`, `lt_upperSlope`, `upperSlope_mem`, `upperSlope_le`, `newtonFace_mono`, `faceTop_upperSlope`, `newtonFace_of_mem_interval`, `faceBase_top`, `faceBase_zero` | `NewtonData` | proved |
| Newton data: slopes `q_1 > ⋯ > q_{h_P} > 0` | `newton_slopes` | `NewtonData` | proved |
| Newton data: slope intervals `(q_{κ+1}, q_κ)` | `newton_regions` | `NewtonData` | proved |
| Newton data: vertices `V_κ` (`i` decreasing, `j` increasing) | `newton_vertices` | `NewtonData` | proved |
| Newton data: edges `e_κ`, `d_κ`, `p_κ`, `r_κ`, `m_κ`, `L_κ ≥ m_κ` on `S`, points of `S` on `e_κ` | `newton_edges` | `NewtonData` | proved |
| Newton data: edge polynomial `Q_κ` (coefficients, `Q_κ(0) = c_{κ−1}`, leading coefficient `c_κ`, roots in `ℂ^×`) | `newton_edgePoly` | `NewtonData` | proved |
| Newton data: the two unbounded faces (Step 1 of the proof) | `newton_halfLines` | `NewtonData` | proved |
| Newton data: the vertex of a slope interval (Step 1 of the proof) | `newton_face_region` | `NewtonData` | proved |
| Example `G^N + F^M` after the Newton data | `newton_example_sumPow` | `NewtonData` | proved |
| Step 1 of the proof of Theorem 3.2 (dominant monomials) | `monoValue`, `dominant_region`, `dominant_edge` | `Dominance` | proved |
| Regions `R_κ` | `newtonRegion_definable`, `newtonRegion`, `newtonRegion_subset` | `Terms` | proved |
| Slices `Σ_κ`; the set `{x ∈ Σ_κ : Q_κ(res U_κ) = 0}` | `edgeSliceSet`, `isRationalPolyhedralSet_edgeSliceSet`, `edgeRootDomain_definable`, `edgeRootDomain`, `edgeRootSet` | `Terms` | proved |
| Definition 3.1 (the terms `T_κ`, `Ψ̇_κ`, `Ψ̈_κ`, `C_κ(c)`, `K_κ(c)`, `K_κ`) | `monoPoly`, `vertexTerm`, `edgePsiDot`, `edgePsiDdot`, `mem_contactSet_iff`, `edgeContactClass`, `edgeContactTerm`, `edgeContactSum` | `Terms` | proved |
| Equation (3.1) (Step 1 of the proof of Theorem 3.2) and the vertex part of Step 2 | `rv_eq_vertex` (3.1); `milnorOnSub_newtonRegion` (Step 2) | `RegionPart` | proved |
| Equation (3.2) (Step 1 of the proof of Theorem 3.2) and the edge part (`E_κ`) of Step 2 | `edgeSet_definable`, `edgeSet`, `edgeSet_subset`, `edge_expansion` (3.2); `milnorOnSub_edgeSet` (Step 2) | `EdgePart` | proved |
| Theorem 3.2 (a) | `theorem_3_2_a` | `Decomposition` | proved |
| Theorem 3.2 (b) | `theorem_3_2_b`, `theorem_3_2_b_decomposition` | `Decomposition` | proved |
| Equation (1.1) of the introduction (the decomposition on the tube) | `theorem_3_2_b_decomposition` with `NewtonTree.Section2.isPair_tube` | `Decomposition` | proved |
| Theorem 3.2 (c), the four cases | `theorem_3_2_c_top`, `theorem_3_2_c_bottom`, `theorem_3_2_c_axis`, `theorem_3_2_c_mixed` | `Vertex` | proved |
| Step 5 of the proof of Theorem 3.2 (the equation for the second function) | `edge_value_gt`, `edge_hensel` | `Hensel` | proved |
| Theorem 3.2 (d) | `theorem_3_2_d`, `theorem_3_2_d_exceptional` | `Contact` | proved |
| Theorem 3.2 (e) | `theorem_3_2_e` | `Uniform` | proved |
| Newton data of `G^N + F^M`, `G^N + P_1(F)` (proof of Corollary 3.5) | `sumPowPoly` (`Comparison`), `sumPolyPoly`, `newton_sumPolyPoly` (`ComparisonPoly`) | `Comparison`, `ComparisonPoly` | proved |
| Corollary 3.5 (a) | `corollary_3_5_a` | `Comparison` | proved |
| Corollary 3.5 (b) | `corollary_3_5_b` | `ComparisonPoly` | proved |

## Notes

1. **Slope indexing.** The Newton polygon is described by its slopes, not by a list of vertices:
   the edges are the positive slopes `q` whose face (the points of the support minimizing
   `L_q(i, j) = r i + p j`, `q = p/r` in lowest terms) has at least two points; the vertex of the
   open slope interval with lower end `a ∈ {0} ∪ edgeSlopes P` is the point of the face of slope `a`
   with the least `j`. The paper's indexing is recovered by `edgeList`, `numEdges`, `edgeSlope`,
   `vertex`, and the lemmas `newton_*` state that these are the slopes, vertices, edges and edge
   polynomials of the Newton polygon. The sums over `κ` of Theorem 3.2 are sums over slopes:
   `T_κ` is the vertex term of the interval with lower end `q_{κ+1}`, `Ψ̇_κ`, `Ψ̈_κ`, `C_κ`, `K_κ` are
   indexed by `q_κ`. The upper end `q_0 = ∞` of the first interval is represented by `upperSlope`
   (with values in `WithTop ℚ`); `edgeSlope P 0` lies outside the paper's indexing `1 ≤ κ ≤ h_P` and
   is not used. No separate theorem identifies the faces with those of the real convex hull: the
   `newton_*` lemmas state the properties of the Newton polygon that the paper uses.
2. **Deliberate differences from the paper.**
   * The Newton data are indexed by slopes (note 1); the sums over `κ` are sums over
     `regionLowers P` and `edgeSlopes P`.
   * Theorem 3.2 (c) is stated for every finite `W ⊆ ℚ⁺` off which the relevant slice function is
     constant (stronger than for `W_sl`); the sums over all `w > q_1`, `w ≥ q_{h_P}` are sums over `W`.
     The exponent `i_0` (resp. `j_{h_P}`) of an axis vertex is a positive integer `m` with
     `V_0 = (m, 0)` (resp. `V_{h_P} = (0, m)`).
   * Theorem 3.2 (d): "in particular if `(q_κ, c) ∉ E(A, G, F)`" is `theorem_3_2_d_exceptional`, for
     any finite `E` with the property of Lemma 2.7; (e) is an order of quantifiers (`∃ W E, ∀ P`).
   * `Ψ̈_κ`: the condition `Q_κ(res(U_κ(x))) = 0` is `rv(U_κ(x)) = rv(c)` for a complex root `c`.
   * `C_κ(c)` is written with [TS] `contactSet` (`mem_contactSet_iff`).
   * Corollary 3.5 is stated for every pair (the tube is one, `isPair_tube`), as the term-by-term
     identities of its proof, including the contact classes.
   * The domain: as in Section 2 (its note 1), `A ⊆ VF^n` is any set definable over `ℂ`.
     `theorem_3_2_b`, `theorem_3_2_c_top` and `theorem_3_2_c_axis` need no pair positivity, a genuine
     strengthening. Some hypotheses left out elsewhere are implied by the others: an edge slope exists
     only for `P ≠ 0` with `P(0, 0) = 0`, so the statements about edges lose nothing by omitting them.
3. **Not formalized:** Remark 3.3 (commentary on multiple roots) and Remark 3.4 (separate variables; it
   rests on [TS] Example 11.1, which the formalization of [TS] does not cover).
