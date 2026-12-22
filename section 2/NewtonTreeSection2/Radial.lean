import NewtonTreeSection2.Basic
import AllExponentSection7

/-! # Section 2: radial classes (Definition 2.8, Lemma 2.9)

For a pair `(A, G, F)`, a slope `q = p/r ∈ ℚ⁺` in lowest terms (`p = |num q|`, `r = den q`) and
`c ∈ ℂ^×`, with `U = F^r / G^p` on `A ∩ {GF ≠ 0}` ([TS] `ratioMap`):

* `radialDomain A G F q c = A^c_q = {x ∈ A : GF ≠ 0, rv(U(x)) = c}`, definable over `ℂ`;
* [TS] `radialSet A G F q c I = {x ∈ A^c_q : p v(G(x)) ∈ I}` for a rational polyhedral `I ⊆ Γ`;
* `radialClass A G F q c = D^A_q(c) = Vol({x ∈ A^c_q : p v(G(x)) = 1})` (**Definition 2.8**); it is
  the class `dq A G F q c` of [TS] (`radialClass_eq_dq`).
* **Lemma 2.9** (`lemma_2_9_a`, `lemma_2_9_b`, `lemma_2_9_c`). Positivity of `G`, `F` is not
  needed. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7
open AllExponent.Section4 hiding pairMap pairMap_graph_definable

section RadialHelpers

private theorem vfValues_preimage_definable {m : ℕ} {S : Set 𝕌}
    (R : Set (Fin m → 𝕌)) (hR : S.Definable LRV R) :
    (rawVFSpace (M := 𝕌) m).Definable S {p | vfValues p ∈ R} := by
  let P := rawVFSpace (M := 𝕌) m
  change S.Definable LRV (P.preimage {p | vfValues p ∈ R})
  convert (P.definable_domain S).inter hR using 1
  ext z
  constructor
  · rintro ⟨hz, hzR⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R at hzR
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z :=
      SpecialTransformations.DefinableGeometry.Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact ⟨hz, hcode ▸ hzR⟩
  · rintro ⟨hz, hzR⟩
    refine ⟨hz, ?_⟩
    change vfValues (P.decode ⟨z, hz⟩) ∈ R
    have hcode : vfValues (P.decode ⟨z, hz⟩) = z :=
      SpecialTransformations.DefinableGeometry.Space.ofEmbedding_decode _ _ _ ⟨z, hz⟩
    exact hcode.symm ▸ hzR

private theorem nonzeroLocusC_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ (h a).val 0 ≠ 0} := by
  apply (D.definable.inter (zeroLocusC_definable D h).compl).congr
  intro x
  constructor
  · rintro ⟨hx, hnz⟩
    exact ⟨⟨x, hx⟩, rfl, fun h0 => hnz ⟨⟨x, hx⟩, rfl, h0⟩⟩
  · rintro ⟨a, rfl, hnz⟩
    refine ⟨a.property, ?_⟩
    rintro ⟨a', ha', h0⟩
    have heq : a' = a := Subtype.ext ha'
    exact hnz (heq ▸ h0)

private theorem rvEqConstC_definable {n : ℕ}
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : D, a.val = x ∧ rvU ((h a).val 0) = rvU (cVF c)} := by
  have hc_const : C_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => (cVF c).val) :=
    LRV.definableFun_const _
      (DiamondIntegral.Section8.Remark815.CC_complex ambient c)
  have hrv_const : C_base.real.DefinableFun LRV (fun _ : Fin 1 → 𝕌 => iRv (cVF c).val) :=
    (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show C_base.real.DefinableMap LRV (fun _ : Fin 1 → 𝕌 => ![(cVF c).val]) from by
        intro j
        fin_cases j
        exact hc_const)
  have hR : C_base.real.Definable LRV {z : Fin 1 → 𝕌 | iRv (z 0) = iRv (cVF c).val} := by
    convert (DiamondIntegral.Section8.Remark815.rv_coord_definableFun ambient C_base.real (0 : Fin 1)).ofPred_eq
      hrv_const using 1
  have hT : GammaGroundDefinable ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
      {y : Fin 1 → VFU | rvU (y 0) = rvU (cVF c)} := by
    refine GammaGroundDefinable.of_real ?_
    convert vfValues_preimage_definable _ hR using 1
    ext y
    exact Subtype.ext_iff
  exact h.definable_preimage hT

private theorem VolObj_eq_of_carrier_eq_S0 {n : ℕ}
    {D₁ D₂ : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject (mixedToS D₁)) = VolObj (vfSetObject (mixedToS D₂)) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq (A := mixedToS D₁) (B := mixedToS D₂) h)

private theorem ySet_carrier_eq_radialSet_ratPoint {n : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (q : ℚ) {c : ℂ} (hc : c ≠ 0) (γ : ℚ) :
    (ySet A G F q c γ).carrier =
      (radialSet A G F q c (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ)).carrier := by
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc
  ext x
  constructor
  · rintro ⟨a, rfl, hgx, hfx, hvg, -, hratio⟩
    exact ⟨a, rfl, hgx, hfx, hratio, ⟨fun _ => ratVal γ, rfl, hvg.symm⟩⟩
  · rintro ⟨a, rfl, hgx, hfx, hratio, ⟨s, hs, hsg⟩⟩
    have hvg : Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) = (ratVal γ).val := by
      rw [← hsg]
      exact congrArg Subtype.val hs
    have hvf : Values.vfValueHom ((F a).val 0 ^ q.den) = (ratVal γ).val := by
      have hvu : Values.vfValueHom ((ratioMap A G F q a).val 0) = 1 := by
        have h := congrArg Values.vrv hratio
        change Values.vfValueHom ((ratioMap A G F q a).val 0) = Values.vfValueHom (cVF c) at h
        rw [hcval] at h
        exact h
      change Values.vfValueHom ((F a).val 0 ^ q.den * ((G a).val 0 ^ q.num.natAbs)⁻¹) = 1 at hvu
      have hgp : (G a).val 0 ^ q.num.natAbs ≠ 0 := pow_ne_zero _ hgx
      calc Values.vfValueHom ((F a).val 0 ^ q.den)
          = Values.vfValueHom ((F a).val 0 ^ q.den * ((G a).val 0 ^ q.num.natAbs)⁻¹ *
              ((G a).val 0 ^ q.num.natAbs)) := by
                rw [inv_mul_cancel_right₀ hgp]
        _ = Values.vfValueHom ((F a).val 0 ^ q.den * ((G a).val 0 ^ q.num.natAbs)⁻¹) *
              Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) := map_mul _ _ _
        _ = 1 * (ratVal γ).val := by rw [hvu, hvg]
        _ = (ratVal γ).val := one_mul _
    exact ⟨a, rfl, hgx, hfx, hvg, hvf, hratio⟩

private theorem int_natAbs_mul_sign (z : ℤ) : (z.natAbs : ℤ) * Int.sign z = z := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change ((n + 1 : ℕ) : ℤ) * 1 = Int.ofNat (n + 1)
      rw [mul_one]
      rfl
  | negSucc n =>
    change ((n + 1 : ℕ) : ℤ) * (-1) = Int.negSucc n
    omega

private theorem int_sign_eq_one_or_neg_one {z : ℤ} (hz : z ≠ 0) :
    Int.sign z = 1 ∨ Int.sign z = -1 := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact absurd rfl hz
    | succ n => exact Or.inl rfl
  | negSucc n =>
    exact Or.inr rfl

end RadialHelpers

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- The whole value group `Γ` is a rational polyhedral set. -/
theorem isRationalPolyhedralSet_univ : IsRationalPolyhedralSet (Set.univ : Set (Fin 1 → GammaU)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

/-- The set `A^c_q` is definable over `ℂ`. -/
theorem radialDomain_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        rvU ((ratioMap A G F q a).val 0) = rvU (cVF c)} := by
  have hgnz := nonzeroLocusC_definable A G
  have hfnz := nonzeroLocusC_definable A F
  have hrv := rvEqConstC_definable A (ratioMap A G F q) c
  apply ((hgnz.inter hfnz).inter hrv).congr
  intro x
  constructor
  · rintro ⟨⟨⟨a, rfl, h1⟩, ⟨a2, ha2, h2⟩⟩, ⟨a3, ha3, h3⟩⟩
    have ha2eq : a2 = a := Subtype.ext ha2
    have ha3eq : a3 = a := Subtype.ext ha3
    exact ⟨a, rfl, h1, ha2eq ▸ h2, ha3eq ▸ h3⟩
  · rintro ⟨a, rfl, h1, h2, h3⟩
    exact ⟨⟨⟨a, rfl, h1⟩, ⟨a, rfl, h2⟩⟩, ⟨a, rfl, h3⟩⟩

/-- **Definition 2.8 (`A^c_q`).** The set `A^c_q = {x ∈ A : G(x) F(x) ≠ 0, rv(U(x)) = c}`, with
`U = F^r / G^p` for `q = p/r` in lowest terms; it is definable over `ℂ`. -/
def radialDomain (q : ℚ) (c : ℂ) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
    rvU ((ratioMap A G F q a).val 0) = rvU (cVF c)}
  definable := radialDomain_definable A G F q c

theorem radialDomain_subset (q : ℚ) (c : ℂ) : (radialDomain A G F q c).carrier ⊆ A.carrier := by
  rintro _ ⟨a, rfl, _⟩
  exact a.property

/-- **Definition 2.8 (`D^A_q(c)`).** The radial class
`D^A_q(c) = Vol({x ∈ A^c_q : p v(G(x)) = 1})`. -/
def radialClass (q : ℚ) (c : ℂ) : KMuHatVar :=
  VolObj (vfSetObject (mixedToS (radialSet A G F q c (ratPoint 1) (isRationalPolyhedralSet_ratPoint 1))))

/-- The sets of Lemma 2.9 lie in `A^c_q`. -/
theorem radialSet_subset_radialDomain (q : ℚ) (c : ℂ) (I : Set (Fin 1 → GammaU))
    (hI : IsRationalPolyhedralSet I) :
    (radialSet A G F q c I hI).carrier ⊆ (radialDomain A G F q c).carrier := by
  rintro _ ⟨a, rfl, h1, h2, h3, -⟩
  exact ⟨a, rfl, h1, h2, h3⟩

/-- The sets of Lemma 2.9 are the slices of `A^c_q` by the value of `G^p`: [TS] `radialSet` with a
value set `I` is `{x ∈ A^c_q : p v(G(x)) ∈ I}`. -/
theorem radialSet_carrier_eq (q : ℚ) (c : ℂ) (I : Set (Fin 1 → GammaU))
    (hI : IsRationalPolyhedralSet I) :
    (radialSet A G F q c I hI).carrier =
      {x | x ∈ (radialDomain A G F q c).carrier ∧
        ∃ a : A, a.val = x ∧ ∃ s ∈ I, (s 0).val = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs)} := by
  ext x
  constructor
  · rintro ⟨a, rfl, h1, h2, h3, h4⟩
    exact ⟨⟨a, rfl, h1, h2, h3⟩, a, rfl, h4⟩
  · rintro ⟨⟨a, rfl, h1, h2, h3⟩, a', ha', h4⟩
    have e : a' = a := Subtype.ext ha'
    rw [e] at h4
    exact ⟨a, rfl, h1, h2, h3, h4⟩

/-- **The values on `A^c_q` (after Definition 2.8).** For `c ≠ 0`, the value of `U` is `0` on
`A^c_q`, so `r v(F(x)) = p v(G(x))` there. -/
theorem radialDomain_value_eq (q : ℚ) {c : ℂ} (hc : c ≠ 0) (a : A)
    (ha : a.val ∈ (radialDomain A G F q c).carrier) :
    Values.vfValueHom ((F a).val 0 ^ q.den) = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) := by
  obtain ⟨a', ha', hgx, hfx, hratio⟩ := ha
  have e : a' = a := Subtype.ext ha'
  rw [← e]
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc
  have hvu : Values.vfValueHom ((ratioMap A G F q a').val 0) = 1 := by
    have h := congrArg Values.vrv hratio
    change Values.vfValueHom ((ratioMap A G F q a').val 0) = Values.vfValueHom (cVF c) at h
    rw [hcval] at h
    exact h
  change Values.vfValueHom ((F a').val 0 ^ q.den * ((G a').val 0 ^ q.num.natAbs)⁻¹) = 1 at hvu
  have hgp : (G a').val 0 ^ q.num.natAbs ≠ 0 := pow_ne_zero _ hgx
  calc Values.vfValueHom ((F a').val 0 ^ q.den)
      = Values.vfValueHom ((F a').val 0 ^ q.den * ((G a').val 0 ^ q.num.natAbs)⁻¹ *
          ((G a').val 0 ^ q.num.natAbs)) := by
            rw [inv_mul_cancel_right₀ hgp]
    _ = Values.vfValueHom ((F a').val 0 ^ q.den * ((G a').val 0 ^ q.num.natAbs)⁻¹) *
          Values.vfValueHom ((G a').val 0 ^ q.num.natAbs) := map_mul _ _ _
    _ = Values.vfValueHom ((G a').val 0 ^ q.num.natAbs) := by rw [hvu, one_mul]

/-- For `c ≠ 0`, the radial class `D^A_q(c)` is the class `D_q(c)` of [TS] (Definition 7.2 there,
for an arbitrary `A`): on `A^c_q` the value of `U` is `0`, so `p v(G) = 1` forces
`p v(G) = r v(F) = 1`. -/
theorem radialClass_eq_dq (q : ℚ) {c : ℂ} (hc : c ≠ 0) :
    radialClass A G F q c = dq A G F q c :=
  VolObj_eq_of_carrier_eq_S0 (ySet_carrier_eq_radialSet_ratPoint A G F q hc 1).symm

/-- **Lemma 2.9 (a) (radial classes).** For `q ∈ ℚ⁺`, `c ∈ ℂ^×` and every rational polyhedral set
`I ⊆ Γ_{>0}`, `Vol({x ∈ A^c_q : p v(G(x)) ∈ I}) = χ_b(I) D^A_q(c)`. -/
theorem lemma_2_9_a {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (hIpos : ∀ s ∈ I, 1 < s 0) :
    VolObj (vfSetObject (mixedToS (radialSet A G F q c I hI))) =
      (chiOf S_base I : KMuHatVar) * radialClass A G F q c := by
  obtain ⟨_, _, _, _, _, _, _, _, hVol, _⟩ := lemma_7_3_a A G F q hq c hc
  rw [radialClass_eq_dq A G F q hc]
  exact hVol I hI hIpos

/-- **Lemma 2.9 (b) (radial classes).** For `q ∈ ℚ⁺`, `c ∈ ℂ^×` and every `γ ∈ ℚ⁺`,
`Vol({x ∈ A^c_q : p v(G(x)) = γ}) = D^A_q(c)`. -/
theorem lemma_2_9_b {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) {γ : ℚ} (hγ : 0 < γ) :
    VolObj (vfSetObject (mixedToS (radialSet A G F q c (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ)))) =
      radialClass A G F q c := by
  rw [VolObj_eq_of_carrier_eq_S0 (ySet_carrier_eq_radialSet_ratPoint A G F q hc γ).symm,
    lemma_7_3_a_gamma A G F q hq c hc γ hγ, ← radialClass_eq_dq A G F q hc]

/-- **Lemma 2.9 (c) (radial classes).** For `q ∈ ℚ⁺` and `c ∈ ℂ^×`, `D^A_q(c)` is a finite sum of
classes `±[Z_ν(ℂ)] [𝔾_m]^{k_ν}`, where the `Z_ν` are constructible sets over `ℂ` (diagonal
constructible objects `Zc ν` all of whose weights are `0`, that is, with the trivial action) and
`k_ν ≥ 1`. -/
theorem lemma_2_9_c {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) :
    ∃ (K : ℕ) (Zc : Fin K → DiagonalConstructible.Object) (k : Fin K → ℕ) (ε : Fin K → ℤ),
      (∀ ν j, (Zc ν).weights j = 0) ∧ (∀ ν, 1 ≤ k ν) ∧ (∀ ν, ε ν = 1 ∨ ε ν = -1) ∧
      radialClass A G F q c = ∑ ν, (ε ν : KMuHatVar) * dcClass (Zc ν) * torusVar ^ (k ν) := by
  obtain ⟨K₀, Zc₀, k₀, D, ℓ, hwt₀, hcone, hpos, -, hdq⟩ := lemma_7_3_a A G F q hq c hc
  have hk_pos : ∀ ν : Fin K₀, 1 ≤ k₀ ν := by
    intro ν
    by_contra hlt
    have hk0 : k₀ ν = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp hlt)
    obtain ⟨t, ht⟩ := (hcone ν).1
    have hgt : 1 < monomial t (ℓ ν) := hpos ν t ht
    have h1 : monomial t (ℓ ν) = 1 := by
      unfold monomial
      refine Finset.prod_eq_one fun i _ => ?_
      exfalso
      exact Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hk0)
    exact lt_irrefl 1 (h1 ▸ hgt)
  let χ : Fin K₀ → ℤ := fun ν => chiOf S_base {t ∈ D ν | monomial t (ℓ ν) = ratVal 1}
  let Idx := Σ ν : Fin K₀, Fin (χ ν).natAbs
  let K : ℕ := Fintype.card Idx
  let e : Fin K ≃ Idx := (Fintype.equivFin Idx).symm
  refine ⟨K, fun i => Zc₀ (e i).1, fun i => k₀ (e i).1, fun i => Int.sign (χ (e i).1),
    fun i j => hwt₀ (e i).1 j, fun i => hk_pos (e i).1, ?_, ?_⟩
  · intro i
    have hne : χ (e i).1 ≠ 0 := by
      intro h0
      exact Nat.not_lt_zero (e i).2.val (lt_of_lt_of_eq (e i).2.isLt (congrArg Int.natAbs h0))
    exact int_sign_eq_one_or_neg_one hne
  · rw [radialClass_eq_dq A G F q hc, hdq]
    calc ∑ ν : Fin K₀, (χ ν : KMuHatVar) * dcClass (Zc₀ ν) * torusVar ^ (k₀ ν)
        = ∑ ν : Fin K₀, ∑ _ : Fin (χ ν).natAbs,
            ((Int.sign (χ ν) : ℤ) : KMuHatVar) * dcClass (Zc₀ ν) * torusVar ^ (k₀ ν) := by
          refine Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ← mul_assoc]
          congr 2
          rw [← Int.cast_natCast, ← Int.cast_mul, int_natAbs_mul_sign]
      _ = ∑ p : Idx,
            ((Int.sign (χ p.1) : ℤ) : KMuHatVar) * dcClass (Zc₀ p.1) * torusVar ^ (k₀ p.1) :=
          (Fintype.sum_sigma fun p : Idx =>
            ((Int.sign (χ p.1) : ℤ) : KMuHatVar) * dcClass (Zc₀ p.1) * torusVar ^ (k₀ p.1)).symm
      _ = ∑ i : Fin K,
            ((Int.sign (χ (e i).1) : ℤ) : KMuHatVar) * dcClass (Zc₀ (e i).1) *
              torusVar ^ (k₀ (e i).1) :=
          (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

end NewtonTree.Section2
