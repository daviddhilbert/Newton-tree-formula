import NewtonTreeSection2.Basic

/-! # Section 2: uniform exact presentations and exceptional pairs (Definition 2.6, Lemma 2.7)

**Definition 2.6** is the definition of [TS] (its Definition 5.2), which is stated there for an
arbitrary set `A ⊆ VF^n` and maps `G, F : A → VF` definable over `ℂ`; it is used here as it stands:

* `UniformExactPresentation A G F Ω` and `AdmitsUniformExactPresentation A G F Ω`: for `Ω ⊆ RV²`
  definable over `ℂ`, finitely many families of objects of `RV[*]` indexed by `(u, w) ∈ Ω` and
  families of bijections from the exact fibers `{x ∈ A : G(x) = a, F(x) = b}`, with
  `(rv(a), rv(b)) ∈ Ω`, onto the disjoint unions of their lifts, all definable over `ℂ`;
* `omegaSetDef q c = Ω_{q,c} = {(u, w) : vrv(u), vrv(w) > 0, w^r = c u^p}` and
  `omegaSlopeDef q = Ω_q = {(u, w) : vrv(u), vrv(w) > 0, r vrv(w) = p vrv(u)}`, for `q = p/r` in
  lowest terms.

**Lemma 2.7** (`lemma_2_7`): a pair admits a uniform exact presentation on `Ω_{q,c}` for all
`(q, c) ∈ ℚ⁺ × ℂ` outside a finite set `E(A, G, F) ⊆ ℚ⁺ × ℂ^×`. The statement allows `c = 0` as well
(where `Ω_{q,0}` is empty), so it is slightly stronger than the paper's. Together with it,
`lemma_2_7_slope` gives a uniform exact presentation on `Ω_q` for `q` off the first coordinates of
`E` (the remark after Proposition 5.3 of [TS]). Positivity of `G`, `F` is not needed. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section2

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section4 hiding pairMap pairMap_graph_definable

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- **Lemma 2.7 (exceptional pairs).** For every pair `(A, G, F)` there is a finite set
`E(A, G, F) ⊆ ℚ⁺ × ℂ^×` such that the pair admits a uniform exact presentation on `Ω_{q,c}` for
every `q ∈ ℚ⁺` and `c ∈ ℂ` with `(q, c) ∉ E(A, G, F)`. -/
theorem lemma_2_7 : ∃ E : Finset (ℚ × ℂ), (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
    ∀ (q : ℚ) (c : ℂ), 0 < q → (q, c) ∉ E →
      AdmitsUniformExactPresentation A G F (omegaSetDef q c) := by
  obtain ⟨E, hE, hP⟩ := proposition_5_3 A G F
  exact ⟨E, hE, fun q c hq hqc => admits_omegaSet_of_not_mem A G F hE hP hq hqc⟩

/-- With the set `E(A, G, F)` of Lemma 2.7, the pair also admits a uniform exact presentation on
`Ω_q` for every `q ∈ ℚ⁺` that is not the first coordinate of a point of `E(A, G, F)`. -/
theorem lemma_2_7_slope : ∃ E : Finset (ℚ × ℂ), (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
    (∀ (q : ℚ) (c : ℂ), 0 < q → (q, c) ∉ E →
      AdmitsUniformExactPresentation A G F (omegaSetDef q c)) ∧
    ∀ q : ℚ, 0 < q → q ∉ E.image Prod.fst →
      AdmitsUniformExactPresentation A G F (omegaSlopeDef q) := by
  obtain ⟨E, hE, hP⟩ := proposition_5_3 A G F
  exact ⟨E, hE, fun q c hq hqc => admits_omegaSet_of_not_mem A G F hE hP hq hqc,
    fun q hq hqE => admits_omegaSlope_of_not_mem A G F hE hP hq hqE⟩

end NewtonTree.Section2
