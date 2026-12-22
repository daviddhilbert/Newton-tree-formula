# Section 2 targets

Section 2 (Pairs) of the paper `paper/newton-tree.tex`. Pairs `(A, G, F)`, slice functions of
monomials, walls, mixed monomials, tails, uniform exact presentations and radial classes.

Status words: **proved** (compiles without `sorry`, axioms only `propext`, `Classical.choice`,
`Quot.sound`); **stated** (statement in Lean, proof open); **open** (not started); **reused** (a
[TS] declaration, no new one).

All declarations are in the namespace `NewtonTree.Section2`; [TS] declarations are in
`AllExponent.SectionN`.

| Paper | Lean | Module | Status |
| --- | --- | --- | --- |
| Definition 2.1 (pairs) | `IsPair`, `compMap`, `compMap_graph_definable`, `compMap_apply`, `pairMap`, `pairMap_graph_definable`, `pairMap_apply` | `Basic` | proved |
| Example after Definition 2.1 (the tube gives a pair) | `isPair_tube` | `Tube` | proved |
| Definition 2.2 (1) (slice functions of monomials) | `slopeRay`, `isRationalPolyhedralSet_slopeRay`, `sliceMono`; `pairSliceG` (`A_G`), `pairSliceF` (`A_F`), `pairSliceFTilde` (`Ã_F`), `compMap_monomial_apply` | `Basic`, `Slices` | proved |
| Definition 2.2 (2) (cells, integrals) | [TS] `ConstantOffWalls`, `cellReps`, `posCell`, `stepIntegral` (no new declaration) | | reused |
| Definition 2.2 (3) (jumps) | `pairJumpG` (`J_G`), `pairJumpF` (`J_F`), `pairJumpG_eq_zero_of_not_mem`, `pairJumpF_eq_zero_of_not_mem` | `Slices` | proved |
| Remark after Definition 2.2 (`A_G`, `A_F` as in [TS]) | `pairSliceG_eq_sliceG`, `pairSliceF_eq_sliceF`, `pairSliceFTilde_eq_sliceFTilde`, `pairJumpG_eq_jumpG`, `pairJumpF_eq_jumpF`, `constantOffWalls_congr_pos`, `IsMonoWallSet.isSliceWallSet` | `Slices` | proved |
| Lemma 2.3 (a) (walls) | `IsMonoWallSet`, `lemma_2_3_a` | `Slices`, `Walls` | proved |
| Lemma 2.3 (a), helpers (the cone computation of the proof) | `coneSlice`, `coneRaySlice`; `exists_walls_coneSlice`, `chiOf_coneRaySlice`; `sliceMono_chart_formula` | `ConeDefs`, `ConeSlices`, `ChartFormula` | proved |
| Lemma 2.3 (b) (integrals of slice functions) | `lemma_2_3_b_g`, `lemma_2_3_b_f`, `stepIntegral_congr_pos` | `Integrals` | proved |
| Lemma 2.3 | `lemma_2_3` | `Walls` | proved |
| Lemma 2.4 (mixed monomials) | `slopeBand`, `isRationalPolyhedralSet_slopeBand`, `bandWalls`, `upperEnd`, `bandCellRep`, `lemma_2_4` | `Mixed` | proved |
| The sets `A^±_q` | `regionPlus`, `regionMinus`, `regionPlus_subset`, `regionMinus_subset`, `milnorOnSub` | `Tails` | proved |
| Lemma 2.5 (tails) | `lemma_2_5_g`, `lemma_2_5_f`, `lemma_2_5` | `Tails` | proved |
| Definition 2.6 (uniform exact presentation on `Ω`), `Ω_{q,c}`, `Ω_q` | [TS] `UniformExactPresentation`, `AdmitsUniformExactPresentation`, `omegaSetDef`, `omegaSlopeDef` (stated there for any `A`; no new declaration) | | reused |
| Lemma 2.7 (exceptional pairs) | `lemma_2_7`, `lemma_2_7_slope` | `Exceptional` | proved |
| Definition 2.8 (radial classes) | `radialDomain` (`A^c_q`), `radialDomain_definable`, `radialDomain_subset`, [TS] `radialSet`, `radialClass` (`D^A_q(c)`), `radialSet_subset_radialDomain`, `radialSet_carrier_eq`, `radialDomain_value_eq`, `radialClass_eq_dq`, `isRationalPolyhedralSet_univ` | `Radial` | proved |
| Lemma 2.9 (radial classes), (a), (b), (c) | `lemma_2_9_a`, `lemma_2_9_b`, `lemma_2_9_c` | `Radial` | proved |

All rows are proved, or reuse declarations proved in [TS] (the rows marked reused), and are imported
by the section root `NewtonTreeSection2.lean` (21 December 2026;
`lake build` and the axiom audit pass, see `STATUS.md`).

## Notes

1. **Generality.** As in [TS] Sections 4-7, `A ⊆ VF^n` is any set definable over `ℂ` and `G`, `F`
   are maps definable over `ℂ`; the tube is a special case (`isPair_tube`). The positivity of a pair
   is the hypothesis `IsPair A G F` (`1 < v(G x)` and `1 < v(F x)`, zeros allowed), stated only where
   a proof uses it: `lemma_2_4` and the second identity of Lemma 2.5 (`lemma_2_5_f`, `lemma_2_5`).
   Elsewhere no positivity is assumed. In the statements of the paper's assertions the slice or target
   conditions force positive values where they matter; the general presentation theorem (`lemma_2_7`)
   and the definition of `radialDomain` (with its value relation `radialDomain_value_eq`) neither
   assume nor force positivity on their whole domains. Sections 3-5 inherit this generality.
2. **Deliberate differences from the paper** (all harmless or strengthenings):
   * `sliceMono A G F i j s` is defined for all `i, j ∈ ℕ` and `s ∈ ℚ`, and meant for
     `(i, j) ≠ (0, 0)` and `s > 0`; no public statement reads it elsewhere (a private lemma of `Mixed`
     also allows `s = 0`, with no effect on the public statements; `ConstantOffWalls`, cells,
     jumps at `w > 0` only look at positive slopes). `slopeRay s` is rational polyhedral for every
     `s`.
   * Statements the paper makes with the set `W_sl` of Lemma 2.3 are stated for every finite
     `W ⊆ ℚ⁺` off which the relevant slice function is constant: `lemma_2_3_b_g`, `lemma_2_3_b_f`,
     `lemma_2_4`, `lemma_2_5_g`, `lemma_2_5_f` (stronger; `stepIntegral` does not depend on `W`).
     The sums over all `w > q`, `w ≥ q` of Lemma 2.5 are sums over such a `W` (the jumps vanish off
     it: `pairJumpG_eq_zero_of_not_mem`, `pairJumpF_eq_zero_of_not_mem`).
   * Lemma 2.4: `q'' ∈ ℚ_{≥0} ∪ {∞}` is `WithTop ℚ`; the value of `𝒜^{(i,j)}` on the open cell
     `C_l` is its value at the rational point `bandCellRep W q' q'' w_l` of `C_l` (built from [TS]
     `cellMid`).
   * Lemma 2.5: the slope `q ∈ ℚ⁺` is written `p/r` with positive integers `p`, `r` (not necessarily
     coprime); `A^+_q = regionLt A G F p r`, `A^-_q = regionLt A F G r p` ([TS], `v(0) = ∞`).
   * Lemma 2.7: the condition `c ≠ 0` is dropped (for `c = 0`, `Ω_{q,0}` is empty); `lemma_2_7_slope`
     adds the presentation on `Ω_q` for `q ∉ pr₁ E` (the remark after [TS] Proposition 5.3, used in
     the proof).
   * Definition 2.8: `A^c_q` (`radialDomain`) is definable over `ℂ` (used in Section 5);
     `radialClass` is literally `Vol({x ∈ A^c_q : p v(G(x)) = 1})` ([TS] `radialSet` at the point
     `1`), and equals [TS] `dq` (`radialClass_eq_dq`). `radialDomain` is defined for all `q ∈ ℚ` and
     `c ∈ ℂ` and needs no positivity (it is empty for `c = 0`); Lemma 2.9 assumes `q > 0`, `c ≠ 0`.
     [TS] `radialSet` with a value set `I` is the slice `{x ∈ A^c_q : p v(G(x)) ∈ I}`
     (`radialSet_carrier_eq`), and the remark after Definition 2.8 that `r v(F) = p v(G)` on `A^c_q`
     for `c ≠ 0` is `radialDomain_value_eq`.
   * The example after Definition 2.1 (`isPair_tube`) is stated, as in [TS] Section 8, for the affine
     variety `X = V(F_1, …, F_k) ⊆ 𝔸^n` with `o` the origin and `g`, `f` complex polynomials without
     constant term (every regular function on `X` is the restriction of a polynomial). It assumes
     neither smoothness nor connectedness of `X`, nor `o ∈ X` (otherwise the tube is empty).
   * Lemma 2.9 (c): "a sum of classes `±[Z_ν(ℂ)][𝔾_m]^{k_ν}`" is an indexed sum with signs
     `ε_ν ∈ {±1}`, the `Z_ν` diagonal constructible objects with all weights `0` (trivial action),
     `[𝔾_m]` = `torusVar`, and `k_ν ≥ 1`.
3. **Lemma 2.3 (a) is uniform in `(i, j)`**: one finite `W` for all monomials (`IsMonoWallSet`). Its
   proof follows the paper: cone charts for `(rv G, rv F)` on `A ∩ {GF ≠ 0}` and [TS] Corollary 4.3
   give `𝒜^{(i,j)}(s) = ∑_ν χ_b(coneRaySlice …) κ_ν^{(i,j)}` (`sliceMono_chart_formula`); by scaling
   (`chiOf_coneRaySlice`) the coefficients are `χ_b(coneSlice D_ν a_ν b_ν s)`, independent of
   `(i, j)`, and constant off finitely many walls (`exists_walls_coneSlice`). The last step differs
   from the paper: Lean obtains the walls from the constructibility of the Euler characteristics of
   the fibers ([TS] Lemma 4.1), where the paper uses a simplicial subdivision and the column slopes of
   the cones. The two sets of walls are not identified, and need not be: Lemma 2.3 (a) asks only for
   some finite set.
4. **Not stated as lemmas:** the inclusions `Z_F ∖ Z_G ⊆ A^+_q` and `Z_G ∖ Z_F ⊆ A^-_q` of the
   sentence after the definition of `A^±_q`; the proofs treat the zero loci directly.
