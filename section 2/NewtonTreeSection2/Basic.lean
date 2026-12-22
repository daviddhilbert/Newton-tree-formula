import AllExponentSection6

/-! # Section 2: common definitions for pairs and monomial slice functions

Throughout, `A ⊆ VF^n` is a set definable over `ℂ` (`C_base`) and `G, F : A → VF` are maps
definable over `ℂ`.

* `pairMap G F`: the map `x ↦ (G(x), F(x)) : A → VF²` definable over `ℂ`, built via
  `GammaGroundMap.pair` and `vfAppendMap`.
* `compMap P G F`: the composed map `x ↦ P(G(x), F(x)) : A → VF` definable over `ℂ`, for a complex
  polynomial `P ∈ ℂ[X₀, X₁]`, evaluated through the complex embedding as in `cEval`.
* `IsPair A G F`: the positivity condition that `G` and `F` take values in the maximal ideal
  (positive valuation, with `0` allowed).
* `slopeRay s`: the ray `v(F) = s v(G)` in `Γ²` (written multiplicatively as
  `t 1 ^ s.den = t 0 ^ s.num.natAbs`), a rational polyhedral set for every `s`
  (`isRationalPolyhedralSet_slopeRay`).
* `sliceMono A G F i j s`: the slice function `𝒜^{(i, j)}(s)` of the monomial `G^i F^j` along
  the ray of slope `s` (meant for `s > 0`). -/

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

variable {n : ℕ}

/-! ## Pairing and polynomial composition over `ℂ` -/

/-- The graph of `x ↦ (G(x), F(x))` is definable over `ℂ`. -/
theorem pairMap_graph_definable
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 2))
      {z | ∃ a : A, a.val = z.1 ∧ ![(G a).val 0, (F a).val 0] = z.2} := by
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  apply ((append.comp (G.pair F)).graph_definable).congr
  intro z
  have he (a : A) : vfAppend (G a).val (F a).val = ![(G a).val 0, (F a).val 0] := by
    funext i
    fin_cases i <;> rfl
  change (∃ a : A, a.val = z.1 ∧ vfAppend (G a).val (F a).val = z.2) ↔ _
  simp only [Set.mem_ofPred_eq, he]

/-- The map `x ↦ (G(x), F(x)) : A → VF²` pairing two `VF`-valued maps definable over `ℂ`. -/
def pairMap {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2)) where
  toFun a := ⟨![(G a).val 0, (F a).val 0], Set.mem_univ _⟩
  graph_definable := pairMap_graph_definable G F

/-- Evaluation of `pairMap G F` at a point `a ∈ A`. -/
theorem pairMap_apply {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (a : A) :
    (pairMap G F a).val = ![(G a).val 0, (F a).val 0] := rfl

private def vfPolyEvalMap (P : MvPolynomial (Fin 2) ℂ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 2) C_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real) := by
  let S2 := rawVFSpace (M := 𝕌) 2
  let S1 := rawVFSpace (M := 𝕌) 1
  let emb : Fin 2 ⊕ Fin 0 → Fin 2 := Sum.elim id Fin.elim0
  let f (x : S2.Carrier) : S1.Carrier := fun _ => cEval P x
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ =>
    SpecialTransformations.Section5.mvPolynomialCode (m := 0)
      (DiamondIntegral.Section8.Milnor.fN ambient P) (z ∘ emb)
  have hF : C_base.real.DefinableMap LRV F := by
    intro _
    have hp := SpecialTransformations.Section5.mvPolynomialCode_definable (m := 0) (S := C_base.real)
      (DiamondIntegral.Section8.Milnor.fN ambient P)
      (fun d => DiamondIntegral.Section8.Remark815.CC_coeff ambient P d)
    change @Set.DefinableFun 𝕌 LRV (CanonicalStructure.normalize (M := 𝕌)) (Fin 2 ⊕ Fin 0)
      C_base.real (SpecialTransformations.Section5.mvPolynomialCode (m := 0)
        (DiamondIntegral.Section8.Milnor.fN ambient P)) at hp
    rw [SpecialTransformations.Section4.canonical_normalize_eq ambient.hc] at hp
    exact hp.comp (fun j => by
      cases j with
      | inl i => exact Set.DefinableFun.proj LRV
      | inr i => exact i.elim0)
  have hcode (c : S2.domain) : vfValues (f (S2.decode c)) = F c.val := by
    funext _
    change (MvPolynomial.eval (S2.decode c) (DiamondIntegral.Section8.Milnor.fN ambient P)).val =
      SpecialTransformations.Section5.mvPolynomialCode (m := 0)
        (DiamondIntegral.Section8.Milnor.fN ambient P) (c.val ∘ emb)
    exact (SpecialTransformations.Section5.mvPolynomialCode_eq (m := 0)
      (DiamondIntegral.Section8.Milnor.fN ambient P) (c.val ∘ emb) (S2.decode c) (fun i => by
        change c.val i = (S2.decode c i).val
        exact (congrFun (vfValues_decode c) i).symm)).symm
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (S2.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

/-- The graph of `x ↦ P(G(x), F(x))` is definable over `ℂ`, for any complex polynomial `P` in two
variables. -/
theorem compMap_graph_definable
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (P : MvPolynomial (Fin 2) ℂ)
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : A, a.val = z.1 ∧
        (fun _ : Fin 1 => cEval P ![(G a).val 0, (F a).val 0]) = z.2} := by
  let ev := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfPolyEvalMap P) (fun _ => Set.mem_univ _)
  exact (ev.comp (pairMap G F)).graph_definable

/-- The composition `x ↦ P(G(x), F(x)) : A → VF`, definable over `ℂ`, evaluating a complex
polynomial `P ∈ ℂ[X₀, X₁]` at `(G(x), F(x))` via the complex embedding into `VF`. -/
def compMap {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (P : MvPolynomial (Fin 2) ℂ)
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => cEval P ![(G a).val 0, (F a).val 0], Set.mem_univ _⟩
  graph_definable := compMap_graph_definable P G F

/-- Evaluation of `compMap P G F` at a point `a ∈ A`. -/
theorem compMap_apply {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (P : MvPolynomial (Fin 2) ℂ)
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (a : A) :
    (compMap P G F a).val 0 = cEval P ![(G a).val 0, (F a).val 0] := rfl

/-! ## Pairs, slope rays, and monomial slice functions -/

/-- **Definition 2.1 (pairs).** The condition that `G, F : A → VF` take values in the maximal ideal
of `VF`, meaning every point of `A` maps under `G` and `F` to an element of strictly positive
valuation (with `0` allowed, since its valuation is `∞`). -/
def IsPair (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    Prop :=
  (∀ x : A, 1 < Values.vfValueHom ((G x).val 0)) ∧
    (∀ x : A, 1 < Values.vfValueHom ((F x).val 0))

/-- The ray of slope `s` in `Γ²`: the pairs `(t₀, t₁)` satisfying `t₁^{s.den} = t₀^{|s.num|}`. For
`s > 0`, this is the locus `v(F) = s v(G)` written in the multiplicative notation of `Γ`. -/
def slopeRay (s : ℚ) : Set (Fin 2 → GammaU) :=
  {t | t 1 ^ s.den = t 0 ^ s.num.natAbs}

/-- For every rational `s`, the set `slopeRay s ⊆ Γ²` is a rational polyhedral set: it is cut out by
one linear equation with integer coefficients `s.den` and `|s.num|`. -/
theorem isRationalPolyhedralSet_slopeRay (s : ℚ) :
    IsRationalPolyhedralSet (slopeRay s) := by
  have hzero : ratVal 0 = 1 := DiamondIntegral.Section8.Hm.qpow_zero' ambient
  refine ⟨2, ![![-(s.num.natAbs : ℤ), (s.den : ℤ)], ![(s.num.natAbs : ℤ), -(s.den : ℤ)] ], ![0, 0],
    fun b => b 0 && b 1, ?_⟩
  ext t
  simp only [slopeRay, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_eq_true, decide_eq_true_eq,
    hzero, zpow_neg, zpow_natCast, inv_mul_le_iff_le_mul, mul_inv_le_iff_le_mul,
    mul_one, one_mul]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

/-- **Definition 2.2 (1) (slice functions of monomials).** For exponents `i, j ∈ ℕ` and a rational
slope `s`, the class `𝒜^{(i, j)}(s) = 𝒮_{G^i F^j}([A ∩ {GF ≠ 0, v(F) = s v(G)}])`: the part of the
Milnor fiber of the monomial `G^i F^j` on which both values are finite and lie on the ray
`slopeRay s`. It is meant for `s > 0` (for `s ≤ 0` the value is that of the ray
`v(F) = |s| v(G)` and is not used); the statements about cells only look at `s > 0`. -/
def sliceMono (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (i j : ℕ) (s : ℚ) : KMuHatVar :=
  milnorOnValuesTuple (setCToS0 A)
    (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
    (mapCToS0 (pairMap G F))
    (slopeRay s) (isRationalPolyhedralSet_slopeRay s)

end NewtonTree.Section2
