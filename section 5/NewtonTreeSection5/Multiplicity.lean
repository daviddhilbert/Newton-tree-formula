import NewtonTreeSection4

/-! # Section 5: the class `D^{A,μ}_q(c; P'')` (Definition 5.1 (2))

Let `(A, G, F)` be a pair, `q = p/r ∈ ℚ⁺` in lowest terms (`p = |num q|`, `r = den q`),
`U = F^r/G^p` ([TS] `ratioMap`), `c ∈ ℂ^×`, `μ ≥ 1` and `P''` a nonzero complex polynomial with
`Q_{P''}(c) ≠ 0`.

* `hatDomain A G F q c = Â = A^c_q × VF^× ⊆ VF^{n+1}`: the points `(x, y)` (the last coordinate is `y`)
  with `x ∈ A^c_q = {x ∈ A : GF ≠ 0, rv(U(x)) = c}` (Section 2's `radialDomain`) and `y ≠ 0`; it is
  definable over `ℂ`. `hatBase` is the projection `(x, y) ↦ x`, `hatG`, `hatF`, `hatY` are
  `(x, y) ↦ G(x), F(x), y`.
* `hatMap A G F q c μ P''`: the function `H(x, y) = y^μ P''(G(x), F(x))` on `Â` (`hatMap_apply`).
* `dmuClassOn A G F q c μ P'' I = 𝒮_H([Â ∩ {p v(G) ∈ I}])` for a rational polyhedral `I ⊆ Γ` ([TS]
  `milnorOnValues` with the function `G^p`); for `I = {γ}` the set is the paper's
  `Â^γ = {(x, y) ∈ A × VF^× : GF ≠ 0, rv(U(x)) = c, p v(G(x)) = γ}`.
* **Definition 5.1 (2)**: `dmuClass A G F q c μ P'' = D^{A,μ}_q(c; P'') = 𝒮_H([Â^1])`.

Theorem 5.2 is in `RadialMult` ((a)) and `ContactMult` ((b)). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section5

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2 NewtonTree.Section3 NewtonTree.Section4

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ## The set `Â` and the function `H` -/

section ProjectionHelpers

open SpecialTransformations.DefinableGeometry (DefSet Map)

private def hatBaseProjection (n : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) (n + 1) 0) C_base.real)
      (DefSet.univ (rawMixedSpace (M := 𝕌) n 0) C_base.real) := by
  let index : Fin n ⊕ Fin 0 → Fin (n + 1) ⊕ Fin 0 := Sum.map Fin.castSucc id
  refine mixedMapOfCode _ (fun v => (Fin.init v.1, v.2)) (fun z => z ∘ index)
    (fun _ => Set.DefinableFun.proj LRV) ?_
  intro z
  funext i
  cases i with
  | inl i => exact congrFun (mixedValues_decode z) (Sum.inl i.castSucc)
  | inr i => exact i.elim0

private def hatYProjection (n : ℕ) :
    Map (DefSet.univ (rawMixedSpace (M := 𝕌) (n + 1) 0) C_base.real)
      (DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real) := by
  let P := rawMixedSpace (M := 𝕌) (n + 1) 0
  let f (v : P.Carrier) : Fin 1 → VFU := fun _ => v.1 (Fin.last n)
  let code (z : P.Index → 𝕌) : Fin 1 → 𝕌 := fun _ => z (Sum.inl (Fin.last n))
  have hcode (z : P.domain) : vfValues (f (P.decode z)) = code z.val := by
    funext i
    exact congrFun (mixedValues_decode z) (Sum.inl (Fin.last n))
  exact Map.ofCodes _ f code (fun _ => Set.DefinableFun.proj LRV)
    (fun z => ⟨f (P.decode z), hcode z⟩)
    (fun z => vfValues_injective ((vfValues_decode _).trans (hcode z).symm))

private theorem unaryVFNonzero_definable :
    GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
      {y : Fin 1 → VFU | y 0 ≠ 0} := by
  apply GammaGroundDefinable.of_real
  let P := rawVFSpace (M := 𝕌) 1
  have hzero : C_base.real.Definable LRV {z : Fin 1 → 𝕌 | z 0 = (0 : VFU).val} :=
    (Set.DefinableFun.proj LRV).ofPred_eq (vfZeroCode_definable C_base.real)
  change C_base.real.Definable LRV (P.preimage {y : Fin 1 → VFU | y 0 ≠ 0})
  convert (P.definable_domain C_base.real).inter hzero.compl using 1
  ext z
  change (∃ hz : z ∈ P.domain, P.decode ⟨z, hz⟩ 0 ≠ 0) ↔
    z ∈ P.domain ∧ z (0 : Fin 1) ≠ (0 : VFU).val
  have hdecode (hz : z ∈ P.domain) : (P.decode ⟨z, hz⟩ 0).val = z (0 : Fin 1) :=
    congrFun (vfValues_decode ⟨z, hz⟩) 0
  constructor
  · rintro ⟨hz, hy⟩
    exact ⟨hz, fun h => hy (Subtype.ext ((hdecode hz).trans h))⟩
  · rintro ⟨hz, hy⟩
    exact ⟨hz, fun h => hy ((hdecode hz).symm.trans (congrArg Subtype.val h))⟩

end ProjectionHelpers

/-- The set `Â = A^c_q × VF^× ⊆ VF^{n+1}`: the points `(x, y)` (the last coordinate is `y`) with
`x ∈ A^c_q = {x ∈ A : G(x) F(x) ≠ 0, rv(U(x)) = c}` and `y ≠ 0`, definable over `ℂ`. -/
def hatDomain (q : ℚ) (c : ℂ) :
    GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) (n + 1) 0) where
  carrier := {v | (Fin.init v.1, v.2) ∈ (radialDomain A G F q c).carrier ∧ v.1 (Fin.last n) ≠ 0}
  definable := by
    exact ((radialDomain A G F q c).definable.preimage (hatBaseProjection n)).inter
      (unaryVFNonzero_definable.preimage (hatYProjection n))

/-- The projection `(x, y) ↦ x` from `Â` to `A`. -/
def hatBase (q : ℚ) (c : ℂ) : GammaGroundMap (hatDomain A G F q c) A where
  toFun v := ⟨(Fin.init v.val.1, v.val.2), radialDomain_subset A G F q c v.property.1⟩
  graph_definable := by
    exact (GammaGroundMap.ofGlobal (hatDomain A G F q c) A (hatBaseProjection n)
      (fun v => radialDomain_subset A G F q c v.property.1)).graph_definable

/-- The function `(x, y) ↦ y` on `Â`. -/
def hatY (q : ℚ) (c : ℂ) :
    GammaGroundMap (hatDomain A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun v := ⟨fun _ => v.val.1 (Fin.last n), Set.mem_univ _⟩
  graph_definable := by
    exact (GammaGroundMap.ofGlobal (hatDomain A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) (hatYProjection n)
      (fun _ => Set.mem_univ _)).graph_definable

/-- The function `(x, y) ↦ G(x)` on `Â`. -/
def hatG (q : ℚ) (c : ℂ) :
    GammaGroundMap (hatDomain A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  G.comp (hatBase A G F q c)

/-- The function `(x, y) ↦ F(x)` on `Â`. -/
def hatF (q : ℚ) (c : ℂ) :
    GammaGroundMap (hatDomain A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  F.comp (hatBase A G F q c)

/-- **Definition 5.1 (2), the function `H`.** `H(x, y) = y^μ P''(G(x), F(x))` on `Â`, definable over
`ℂ` (the polynomial `X₀^μ X₁` evaluated at `(y, P''(G(x), F(x)))`). -/
def hatMap (q : ℚ) (c : ℂ) (μ : ℕ) (P'' : MvPolynomial (Fin 2) ℂ) :
    GammaGroundMap (hatDomain A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  compMap (MvPolynomial.X 0 ^ μ * MvPolynomial.X 1) (hatY A G F q c)
    (compMap P'' (hatG A G F q c) (hatF A G F q c))

/-- The value of `H` at `(x, y) ∈ Â` is `y^μ P''(G(x), F(x))`. -/
theorem hatMap_apply (q : ℚ) (c : ℂ) (μ : ℕ) (P'' : MvPolynomial (Fin 2) ℂ)
    (v : hatDomain A G F q c) :
    (hatMap A G F q c μ P'' v).val 0 =
      v.val.1 (Fin.last n) ^ μ *
        cEval P'' ![(G (hatBase A G F q c v)).val 0, (F (hatBase A G F q c v)).val 0] := by
  have h := compMap_monomial_apply (hatDomain A G F q c) (hatY A G F q c)
    (compMap P'' (hatG A G F q c) (hatF A G F q c)) μ 1 v
  simp only [pow_one] at h
  exact h

/-- The class `𝒮_H([Â ∩ {p v(G) ∈ I}])`, for a rational polyhedral `I ⊆ Γ` ([TS] `milnorOnValues` with
the function `G^p` on `Â`, regarded over `𝕊₀`). For `I = {γ}` the set `Â ∩ {p v(G) = γ}` is the set
`Â^γ = {(x, y) ∈ A × VF^× : GF ≠ 0, rv(U(x)) = c, p v(G(x)) = γ}` of Definition 5.1. -/
def dmuClassOn (q : ℚ) (c : ℂ) (μ : ℕ) (P'' : MvPolynomial (Fin 2) ℂ)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) : KMuHatVar :=
  milnorOnValues (setCToS0 (hatDomain A G F q c)) (mapCToS0 (hatMap A G F q c μ P''))
    (mapCToS0 (powMap (hatG A G F q c) q.num.natAbs)) I hI

/-- **Definition 5.1 (2) (the class `D^{A,μ}_q(c; P'')`).** `D^{A,μ}_q(c; P'') = 𝒮_H([Â^1])`, the
Milnor fiber of `H(x, y) = y^μ P''(G(x), F(x))` on
`Â^1 = {(x, y) ∈ A × VF^× : GF ≠ 0, rv(U(x)) = c, p v(G(x)) = 1}`. -/
def dmuClass (q : ℚ) (c : ℂ) (μ : ℕ) (P'' : MvPolynomial (Fin 2) ℂ) : KMuHatVar :=
  dmuClassOn A G F q c μ P'' (ratPoint 1) (isRationalPolyhedralSet_ratPoint 1)

end NewtonTree.Section5
