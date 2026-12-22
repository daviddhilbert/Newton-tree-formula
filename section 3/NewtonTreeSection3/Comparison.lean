import NewtonTreeSection3.Decomposition
import NewtonTreeSection3.Vertex
import AllExponentSection8

/-! # Section 3: comparison with [TS] Theorem 8.1 (Corollary 3.5 (a))

For a pair `(A, G, F)` (for instance the tube with two regular functions vanishing at `o`, see
`isPair_tube`) and `P = G^N + F^M` (`sumPowPoly N M`; its Newton data are in
`newton_example_sumPow`), with `q = N/M` and `d = gcd(N, M)`, the terms of Theorem 3.2 are those of
[TS] Theorem 8.1 (a) (**Corollary 3.5 (a)**, `corollary_3_5_a`): `T_0 = T_g` and `T_1 = T_f` ([TS]
`tailG`, `tailF`, Proposition 6.2), `Ψ̇_1 − Ψ̈_1 = −Ψ(B_{N,M})` ([TS] `psiConv` of `angularInputB`),
the contact classes are `C_1(c) = C_q(c; N)` and `K_1 = K_q(d)` ([TS] `contactClass`, `contactTerm`).
`T_0` and `T_1` are the vertex terms of the slope intervals with lower ends `q` and `0`, and the
edge terms are those of the edge slope `q`. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section3

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Section3 SpecialTransformations.Section3.GammaParameters
open SpecialTransformations.Section4
open DiamondIntegral DiamondIntegral.Section3
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7 AllExponent.Section8
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2

/-- The polynomial `G^N + F^M`. -/
def sumPowPoly (N M : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ N + MvPolynomial.X 1 ^ M

/-! ## Helpers for Corollary 3.5 (a) -/

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private def posValue (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, vfValueHom_ne_infinity hx⟩

private theorem gammaVal_pow (γ : GammaU) (k : ℕ) : (γ ^ k).val = γ.val ^ k :=
  map_pow Values.gammaValHom γ k

private theorem posValue_pow (x : VFU) (hx : x ≠ 0) (k : ℕ) :
    (posValue x hx ^ k).val = Values.vfValueHom (x ^ k) :=
  (map_pow Values.gammaValHom (posValue x hx) k).trans (map_pow Values.vfValueHom x k).symm

private theorem ratVal_one_val : (ratVal 1).val = Values.vfValueHom tElem := by
  rw [ratVal_one, DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val]

private theorem pow_value_lt_pow_value_iff {x y : VFU} {p r d : ℕ}
    (hp : 0 < p) (hr : 0 < r) (hd : 0 < d) :
    Values.vfValueHom (x ^ (d * p)) < Values.vfValueHom (y ^ (d * r)) ↔
      Values.vfValueHom (x ^ p) < Values.vfValueHom (y ^ r) := by
  by_cases hx : x = 0
  · subst hx
    rw [zero_pow (Nat.mul_pos hd hp).ne', zero_pow hp.ne', map_zero, ← Values.infinity_eq_zero]
    exact iff_of_false (not_lt_of_ge (Values.le_infinity _)) (not_lt_of_ge (Values.le_infinity _))
  · by_cases hy : y = 0
    · subst hy
      rw [zero_pow (Nat.mul_pos hd hr).ne', zero_pow hr.ne', map_zero, ← Values.infinity_eq_zero]
      exact iff_of_true
        (lt_of_le_of_ne (Values.le_infinity _) (vfValueHom_ne_infinity (pow_ne_zero _ hx)))
        (lt_of_le_of_ne (Values.le_infinity _) (vfValueHom_ne_infinity (pow_ne_zero _ hx)))
    · let α : GammaU := posValue x hx
      let β : GammaU := posValue y hy
      rw [← posValue_pow x hx (d * p), ← posValue_pow y hy (d * r),
        ← posValue_pow x hx p, ← posValue_pow y hy r]
      change α ^ (d * p) < β ^ (d * r) ↔ α ^ p < β ^ r
      rw [mul_comm d p, mul_comm d r, pow_mul, pow_mul]
      exact (pow_left_strictMono (M := GammaU) hd.ne').lt_iff_lt

private theorem negOneRoot_ne_zero {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ^ d = -1) : c ≠ 0 := by
  intro h
  rw [h, zero_pow hd.ne'] at hc
  exact neg_ne_zero.mpr one_ne_zero hc.symm

open DiamondIntegral.Section5.PuiseuxOriginal in
private theorem rvU_eq_cVF_iff {u : VFU} {c : ℂ} (hc : c ≠ 0) :
    rvU u = rvU (cVF c) ↔ 1 < Values.vfValueHom (u - cVF c) := by
  let C := ambientComplexFieldHom ambient.e
  have hcV : cVF c ≠ 0 := fun h => hc (C.injective (h.trans (map_zero C).symm))
  rw [DiamondIntegral.Section6.rv_eq_iff_value_close hcV]
  change Values.vfValueHom (cVF c) < Values.vfValueHom (u - cVF c) ↔ _
  rw [DiamondIntegral.Section8.Milnor.complex_value ambient c hc]

open DiamondIntegral.Section5.PuiseuxOriginal in
private theorem cancelRegion_scalar_iff {d : ℕ} (hd : 0 < d) {c : ℂ} (hc : c ^ d = -1)
    (g u : VFU) (hclose : 1 < Values.vfValueHom (u - cVF c)) :
    rvU (g * (1 + u ^ d)) = rvU tElem ↔
      rvU (g * (u - cVF c)) = rvScalarT (cancelScalar d c) := by
  let C := ambientComplexFieldHom ambient.e
  have hc0 := negOneRoot_ne_zero hd hc
  have hcV : cVF c ≠ 0 := by
    simpa only [map_zero] using C.injective.ne hc0
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc0
  have hrv : rvU u = rvU (cVF c) := (rvU_eq_cVF_iff hc0).mpr hclose
  let b : ℂ := (d : ℂ) * c ^ (d - 1)
  have hb0 : b ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hc0)
  have hbV : cVF b ≠ 0 := by
    simpa only [map_zero] using C.injective.ne hb0
  let Q (x : VFU) : VFU := ∑ i ∈ Finset.range d, x ^ i * (cVF c) ^ (d - 1 - i)
  have hQeval : Q (cVF c) = cVF b := by
    unfold Q
    calc
      (∑ i ∈ Finset.range d, (cVF c) ^ i * (cVF c) ^ (d - 1 - i)) =
          ∑ _i ∈ Finset.range d, (cVF c) ^ (d - 1) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← pow_add]
        congr 1
        have hi' := Finset.mem_range.mp hi
        omega
      _ = cVF b := by
        change (∑ _i ∈ Finset.range d, (C c) ^ (d - 1)) = C b
        simp [b, Finset.sum_const, nsmul_eq_mul]
  have hterm (i : ℕ) : 1 < Values.vfValueHom
      (u ^ i * (cVF c) ^ (d - 1 - i) - (cVF c) ^ i * (cVF c) ^ (d - 1 - i)) := by
    have htermV : (cVF c) ^ i * (cVF c) ^ (d - 1 - i) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hcV) (pow_ne_zero _ hcV)
    have htermval : Values.vfValueHom ((cVF c) ^ i * (cVF c) ^ (d - 1 - i)) = 1 := by
      rw [map_mul, map_pow, map_pow, hcval, one_pow, one_pow, mul_one]
    rw [← htermval]
    apply (DiamondIntegral.Section6.rv_eq_iff_value_close htermV).mp
    change RVOperations.rvHom _ = RVOperations.rvHom _
    have hrv' : RVOperations.rvHom u = RVOperations.rvHom (cVF c) := hrv
    simp only [map_mul, map_pow, hrv']
  have hsum (k : ℕ) : 1 < Values.vfValueHom
      (∑ i ∈ Finset.range k,
        (u ^ i * (cVF c) ^ (d - 1 - i) - (cVF c) ^ i * (cVF c) ^ (d - 1 - i))) := by
    induction k with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      simpa only [Values.gamma_val_one] using
        SpecialTransformations.Section9.gamma_lt_value_zero (1 : GammaU)
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact DiamondIntegral.Section8.Milnor.value_add_gt ambient ih (hterm k)
  have hQrv : rvU (Q u) = rvU (cVF b) := by
    apply (DiamondIntegral.Section6.rv_eq_iff_value_close hbV).mpr
    change Values.vfValueHom (cVF b) < Values.vfValueHom (Q u - cVF b)
    rw [DiamondIntegral.Section8.Milnor.complex_value ambient b hb0, ← hQeval]
    unfold Q
    rw [← Finset.sum_sub_distrib]
    exact hsum d
  have hcpow : (cVF c) ^ d = -1 := by
    change (C c) ^ d = -1
    rw [← map_pow, hc, map_neg, map_one]
  have hpoly : Q u * (u - cVF c) = 1 + u ^ d := by
    unfold Q
    rw [geom_sum₂_mul, hcpow, sub_neg_eq_add, add_comm]
  have hlin : rvU (g * (1 + u ^ d)) = rvU ((g * (u - cVF c)) * cVF b) := by
    rw [← hpoly, mul_comm (Q u), ← mul_assoc]
    exact DiamondIntegral.Section6.rv_multiply_same_leading_term _ _ _ hQrv
  have hscale : (cVF (cancelScalar d c) * tElem) * cVF b = tElem := by
    change (C b⁻¹ * tElem) * C b = tElem
    rw [map_inv₀, mul_comm _ tElem, mul_assoc, inv_mul_cancel₀ hbV, mul_one]
  rw [hlin]
  constructor
  · intro h
    have h' := DiamondIntegral.Section6.rv_multiply_same_leading_term (cVF b)⁻¹ _ _ h
    have hcancel : (cVF b)⁻¹ * ((g * (u - cVF c)) * cVF b) = g * (u - cVF c) := by
      rw [mul_comm (g * (u - cVF c)) (cVF b), ← mul_assoc, inv_mul_cancel₀ hbV, one_mul]
    rw [hcancel] at h'
    simpa only [rvScalarT, cancelScalar, map_inv₀] using h'
  · intro h
    change rvU (g * (u - cVF c)) = rvU (cVF (cancelScalar d c) * tElem) at h
    simpa only [mul_comm (cVF b), hscale] using
      DiamondIntegral.Section6.rv_multiply_same_leading_term (cVF b) _ _ h

private theorem edgePoly_sumPow_roots (N M : ℕ+) :
    (edgePoly (sumPowPoly N M) ((N : ℚ) / M)).roots.toFinset = negOneRoots (Nat.gcd N M) := by
  set d : ℕ := Nat.gcd N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hpoly : edgePoly (sumPowPoly N M) ((N : ℚ) / M) = 1 + Polynomial.X ^ d :=
    (newton_example_sumPow N M).2.2.2.2.2.1
  have hne : (1 + Polynomial.X ^ d : Polynomial ℂ) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [zero_pow hd.ne'] at he
  rw [hpoly]
  ext c
  simp only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.mem_nthRoots hd, Polynomial.IsRoot.def, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
  exact ⟨fun h => eq_neg_of_add_eq_zero_right h, fun h => by rw [h, add_neg_cancel]⟩

private theorem sumPowPoly_ne_zero (N M : ℕ+) : sumPowPoly (N : ℕ) (M : ℕ) ≠ 0 := by
  have hedges : edgeSlopes (sumPowPoly N M) = {(N : ℚ) / M} := (newton_example_sumPow N M).1
  have hq : ((N : ℚ) / M) ∈ edgeSlopes (sumPowPoly N M) := by
    rw [hedges]
    exact Finset.mem_singleton_self _
  have hcard : 1 < (newtonFace (sumPowPoly N M) ((N : ℚ) / M)).card :=
    ((mem_edgeSlopes (sumPowPoly N M)).mp hq).2
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  exact MvPolynomial.support_nonempty.mp ⟨m, newtonFace_subset _ _ hm⟩

private theorem upperSlope_sumPow_top (N M : ℕ+) :
    upperSlope (sumPowPoly N M) ((N : ℚ) / M) = ⊤ := by
  have hslope1 : edgeSlope (sumPowPoly N M) 1 = (N : ℚ) / M := (newton_example_sumPow N M).2.2.1
  rw [← hslope1]
  exact (newton_regions (sumPowPoly N M)).2.2.1

private theorem upperSlope_sumPow_zero (N M : ℕ+) :
    upperSlope (sumPowPoly N M) 0 = (((N : ℚ) / M : ℚ) : WithTop ℚ) := by
  have hnum : numEdges (sumPowPoly N M) = 1 := (newton_example_sumPow N M).2.1
  have hslope1 : edgeSlope (sumPowPoly N M) 1 = (N : ℚ) / M := (newton_example_sumPow N M).2.2.1
  have hlast := (newton_slopes (sumPowPoly N M)).2.2.2.2
  rw [hnum] at hlast
  have hup := (newton_regions (sumPowPoly N M)).2.2.2 1 le_rfl (by omega)
  rwa [hlast, hslope1] at hup

private theorem faceBase_sumPow_slope (N M : ℕ+) :
    faceBase (sumPowPoly N M) ((N : ℚ) / M) = expPt N 0 := by
  have hslope1 : edgeSlope (sumPowPoly N M) 1 = (N : ℚ) / M := (newton_example_sumPow N M).2.2.1
  have hv0 : vertex (sumPowPoly N M) 0 = expPt N 0 := (newton_example_sumPow N M).2.2.2.1
  rw [← hslope1]
  exact hv0

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

private theorem compMap_sumPowPoly_apply (N M : ℕ) (a : A) :
    (compMap (sumPowPoly N M) G F a).val 0 = (G a).val 0 ^ N + (F a).val 0 ^ M := by
  rw [sumPowPoly, compMap_apply, cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map]
  simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]

private theorem volObj_eq_of_carrier_eq
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject D₁) = VolObj (vfSetObject D₂) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

private theorem milnorOp_sumPow_eq_of_carrier_eq (N M : ℕ)
    {D₁ D₂ : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {hD₁ : D₁.carrier ⊆ A.carrier} {hD₂ : D₂.carrier ⊆ A.carrier}
    (hcar : D₁.carrier = D₂.carrier) :
    milnorOp (mixedToS D₁) ((vfMapToS (mapCToS0 (compMap (sumPowPoly N M) G F))).restrict hD₁) =
      milnorOp (mixedToS D₂) ((vfMapToS (sumPowMap G F N M)).restrict hD₂) := by
  unfold milnorOp
  apply volObj_eq_of_carrier_eq
  ext x
  constructor
  · rintro ⟨d, rfl, hrv⟩
    refine ⟨⟨d.val, hcar ▸ d.property⟩, rfl, ?_⟩
    change rvU ((compMap (sumPowPoly N M) G F ⟨d.val, hD₁ d.property⟩).val 0) = rvU tElem at hrv
    rw [compMap_sumPowPoly_apply] at hrv
    exact hrv
  · rintro ⟨d, rfl, hrv⟩
    refine ⟨⟨d.val, hcar.symm ▸ d.property⟩, rfl, ?_⟩
    change rvU ((compMap (sumPowPoly N M) G F ⟨d.val, hD₁ (hcar.symm ▸ d.property)⟩).val 0) =
      rvU tElem
    rw [compMap_sumPowPoly_apply]
    exact hrv

private theorem newtonRegion_top_carrier_eq (N M : ℕ+) :
    (newtonRegion A G F ((N : ℚ) / M) (upperSlope (sumPowPoly N M) ((N : ℚ) / M))).carrier =
      (regionLt A G F N M).carrier := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hr : 0 < q.den := q.pos
  rw [upperSlope_sumPow_top]
  ext x
  refine exists_congr fun y => and_congr_right fun _ => ?_
  have hN : (N : ℕ) = d * q.num.natAbs := (slope_num N M).symm
  have hM : (M : ℕ) = d * q.den := (slope_den N M).symm
  have hlt_iff : Values.vfValueHom ((G y).val 0 ^ q.num.natAbs) <
      Values.vfValueHom ((F y).val 0 ^ q.den) ↔
      Values.vfValueHom ((G y).val 0 ^ (N : ℕ)) < Values.vfValueHom ((F y).val 0 ^ (M : ℕ)) := by
    rw [hN, hM]
    exact (pow_value_lt_pow_value_iff hp hr hd).symm
  constructor
  · rintro ⟨_, h0 | hlt, _⟩
    · exact absurd h0 hq.ne'
    · exact hlt_iff.mp hlt
  · intro hlt
    have hG : (G y).val 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow N.ne_zero, map_zero, ← Values.infinity_eq_zero] at hlt
      exact not_lt_of_ge (Values.le_infinity _) hlt
    exact ⟨fun h => hG h.1, Or.inr (hlt_iff.mpr hlt), fun _ hr' => absurd hr' WithTop.top_ne_coe⟩

private theorem newtonRegion_bottom_carrier_eq (N M : ℕ+) :
    (newtonRegion A G F 0 (upperSlope (sumPowPoly N M) 0)).carrier =
      (regionLt A F G M N).carrier := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hr : 0 < q.den := q.pos
  rw [upperSlope_sumPow_zero]
  ext x
  refine exists_congr fun y => and_congr_right fun _ => ?_
  have hN : (N : ℕ) = d * q.num.natAbs := (slope_num N M).symm
  have hM : (M : ℕ) = d * q.den := (slope_den N M).symm
  have hlt_iff : Values.vfValueHom ((F y).val 0 ^ q.den) <
      Values.vfValueHom ((G y).val 0 ^ q.num.natAbs) ↔
      Values.vfValueHom ((F y).val 0 ^ (M : ℕ)) < Values.vfValueHom ((G y).val 0 ^ (N : ℕ)) := by
    rw [hN, hM]
    exact (pow_value_lt_pow_value_iff hr hp hd).symm
  constructor
  · rintro ⟨_, _, hhi⟩
    exact hlt_iff.mp (hhi q rfl)
  · intro hlt
    have hF : (F y).val 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow M.ne_zero, map_zero, ← Values.infinity_eq_zero] at hlt
      exact not_lt_of_ge (Values.le_infinity _) hlt
    refine ⟨fun h => hF h.2, Or.inl rfl, fun r' hr' => ?_⟩
    have hqr : q = r' := WithTop.coe_eq_coe.mp hr'
    exact hqr ▸ hlt_iff.mpr hlt

private theorem edgeSlice_carrier_eq (N M : ℕ+) :
    (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (edgeSliceSet ((N : ℚ) / M) (faceBase (sumPowPoly N M) ((N : ℚ) / M)))
      (isRationalPolyhedralSet_edgeSliceSet _ _)).carrier =
      (equalSlice A G F N M).carrier := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hbase : faceBase (sumPowPoly N M) q = expPt N 0 := faceBase_sumPow_slope N M
  ext x
  constructor
  · rintro ⟨a, rfl, t, ⟨ht_rel, ht_val⟩, hcoord⟩
    rw [hbase, expPt_zero, expPt_one, pow_zero, mul_one] at ht_val
    let aC : A := ⟨a.val, a.property⟩
    have h0 : (t 0).val = Values.vfValueHom ((G aC).val 0) := hcoord 0
    have h1 : (t 1).val = Values.vfValueHom ((F aC).val 0) := hcoord 1
    have ht1M : t 1 ^ (M : ℕ) = ratVal 1 := by
      calc t 1 ^ (M : ℕ)
          = t 1 ^ (d * q.den) := by rw [slope_den N M]
        _ = (t 1 ^ q.den) ^ d := by rw [mul_comm, pow_mul]
        _ = (t 0 ^ q.num.natAbs) ^ d := by rw [ht_rel]
        _ = t 0 ^ (d * q.num.natAbs) := by rw [← pow_mul, mul_comm]
        _ = t 0 ^ (N : ℕ) := by rw [slope_num N M]
        _ = ratVal 1 := ht_val
    refine ⟨aC, rfl, ?_, ?_⟩
    · rw [map_pow, ← h0, ← gammaVal_pow, ht_val, ratVal_one_val]
    · rw [map_pow, ← h1, ← gammaVal_pow, ht1M, ratVal_one_val]
  · rintro ⟨a, rfl, hgv, hfv⟩
    have hG : (G a).val 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow N.ne_zero, map_zero, ← Values.infinity_eq_zero] at hgv
      exact tVal.property hgv.symm
    have hF : (F a).val 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow M.ne_zero, map_zero, ← Values.infinity_eq_zero] at hfv
      exact tVal.property hfv.symm
    let α : GammaU := posValue ((G a).val 0) hG
    let β : GammaU := posValue ((F a).val 0) hF
    have hαN : α ^ (N : ℕ) = ratVal 1 := by
      apply Subtype.ext
      rw [posValue_pow, hgv, ratVal_one_val]
    have hβM : β ^ (M : ℕ) = ratVal 1 := by
      apply Subtype.ext
      rw [posValue_pow, hfv, ratVal_one_val]
    have hrel : β ^ q.den = α ^ q.num.natAbs := by
      apply (pow_left_strictMono (M := GammaU) hd.ne').injective
      change (β ^ q.den) ^ d = (α ^ q.num.natAbs) ^ d
      rw [← pow_mul, mul_comm q.den d, slope_den N M, hβM,
        ← pow_mul, mul_comm q.num.natAbs d, slope_num N M, hαN]
    refine ⟨⟨a.val, a.property⟩, rfl, ![α, β], ⟨hrel, ?_⟩, fun i => ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hbase, expPt_zero, expPt_one,
        pow_zero, mul_one, hαN]
    · fin_cases i <;> rfl

private theorem ratio_pow_mul (N M : ℕ+) (a : A) (hg : (G a).val 0 ≠ 0) :
    (ratioMap A G F ((N : ℚ) / M) a).val 0 ^ Nat.gcd N M * (G a).val 0 ^ (N : ℕ) =
      (F a).val 0 ^ (M : ℕ) := by
  let q : ℚ := (N : ℚ) / M
  let d : ℕ := Nat.gcd N M
  have hgp : ((G a).val 0 ^ q.num.natAbs) ^ d = (G a).val 0 ^ (N : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.num.natAbs d, show d * q.num.natAbs = N from slope_num N M]
  have hfp : ((F a).val 0 ^ q.den) ^ d = (F a).val 0 ^ (M : ℕ) := by
    rw [← pow_mul, Nat.mul_comm q.den d, show d * q.den = M from slope_den N M]
  change ((F a).val 0 ^ q.den * ((G a).val 0 ^ q.num.natAbs)⁻¹) ^ d * (G a).val 0 ^ (N : ℕ) = _
  rw [mul_pow, inv_pow, hfp, hgp, inv_mul_cancel_right₀ (pow_ne_zero _ hg)]

private theorem edgeContactClass_sumPow_eq (N M : ℕ+) {c : ℂ}
    (hc : c ∈ negOneRoots (Nat.gcd N M)) :
    edgeContactClass A G F (sumPowPoly N M) ((N : ℚ) / M) c =
      contactClass A G F ((N : ℚ) / M) c N := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hcd : c ^ d = -1 := by
    simpa only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd] using hc
  rw [← cancelPiece_volume A G F N M hc]
  unfold edgeContactClass milnorOnSub milnorOp
  apply volObj_eq_of_carrier_eq
  ext x
  refine exists_congr fun y => and_congr_right fun _ => ?_
  obtain ⟨a, ha, hg, hclose⟩ := y.property
  have hya : (⟨y.val, contactSet_subset A G F q c y.property⟩ : A) = a := Subtype.ext ha.symm
  change rvU ((compMap (sumPowPoly N M) G F
      ⟨y.val, contactSet_subset A G F q c y.property⟩).val 0) = rvU tElem ↔
    rvU ((contactMap A G F q c (N : ℕ)
      ⟨y.val, contactSet_subset A G F q c y.property⟩).val 0) = rvScalarT (cancelScalar d c)
  rw [hya, compMap_sumPowPoly_apply]
  have hfac : (G a).val 0 ^ (N : ℕ) + (F a).val 0 ^ (M : ℕ) =
      (G a).val 0 ^ (N : ℕ) * (1 + (ratioMap A G F q a).val 0 ^ d) := by
    rw [mul_add, mul_one, mul_comm ((G a).val 0 ^ (N : ℕ))]
    exact congrArg (((G a).val 0 ^ (N : ℕ)) + ·) (ratio_pow_mul A G F N M a hg).symm
  rw [hfac]
  exact cancelRegion_scalar_iff hd hcd ((G a).val 0 ^ (N : ℕ)) ((ratioMap A G F q a).val 0) hclose

/-- **Corollary 3.5 (a) (comparison with [TS] Theorem 8.1).** For a pair `(A, G, F)`, positive
integers `N`, `M`, `P = G^N + F^M`, `q = N/M` and `d = gcd(N, M)`, the terms of Theorem 3.2 are those
of [TS] Theorem 8.1 (a):

* `T_0 = T_g` and `T_1 = T_f`, the tails of [TS] Proposition 6.2;
* `Ψ̇_1 − Ψ̈_1 = −Ψ(B_{N,M})`;
* `C_1(c) = C_q(c; N)` for every root `c` of `Q_1 = 1 + Y^d`, and `K_1 = K_q(d)`. -/
theorem corollary_3_5_a (hpair : IsPair A G F) (N M : ℕ+) :
    vertexTerm A G F (sumPowPoly N M) ((N : ℚ) / M) = tailG A G F N M ∧
      vertexTerm A G F (sumPowPoly N M) 0 = tailF A G F N M ∧
      edgePsiDot A G F (sumPowPoly N M) ((N : ℚ) / M) -
          edgePsiDdot A G F (sumPowPoly N M) ((N : ℚ) / M) =
        -psiConv WeightSeq.oneOne le_rfl (angularInputB A G F N M) ∧
      (∀ c ∈ (edgePoly (sumPowPoly N M) ((N : ℚ) / M)).roots.toFinset,
        edgeContactClass A G F (sumPowPoly N M) ((N : ℚ) / M) c =
          contactClass A G F ((N : ℚ) / M) c N) ∧
      edgeContactSum A G F (sumPowPoly N M) ((N : ℚ) / M) =
        contactTerm A G F ((N : ℚ) / M) (Nat.gcd N M) := by
  set P := sumPowPoly (N : ℕ) (M : ℕ)
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hP_ne : P ≠ 0 := sumPowPoly_ne_zero N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hedges : edgeSlopes P = {q} := (newton_example_sumPow N M).1
  have hqE : q ∈ edgeSlopes P := by
    rw [hedges]
    exact Finset.mem_singleton_self q
  have hroots : (edgePoly P q).roots.toFinset = negOneRoots d := edgePoly_sumPow_roots N M
  have hT0 : vertexTerm A G F P q = tailG A G F N M := by
    rw [← milnorOnSub_newtonRegion A G F P hpair hP_ne (Finset.mem_insert_of_mem hqE)]
    exact milnorOp_sumPow_eq_of_carrier_eq A G F N M (newtonRegion_top_carrier_eq A G F N M)
  have hT1 : vertexTerm A G F P 0 = tailF A G F N M := by
    rw [← milnorOnSub_newtonRegion A G F P hpair hP_ne (Finset.mem_insert_self 0 _)]
    exact milnorOp_sumPow_eq_of_carrier_eq A G F N M (newtonRegion_bottom_carrier_eq A G F N M)
  have hpsiDot : edgePsiDot A G F P q = psiDot WeightSeq.oneOne le_rfl (angularInputB A G F N M) := by
    rw [eq_7_1_a A G F N M]
    exact milnorOp_sumPow_eq_of_carrier_eq A G F N M (edgeSlice_carrier_eq A G F N M)
  have hrad_eq : ∀ c ∈ negOneRoots d, radialClass A G F q c = dq A G F q c := fun c hc => by
    have hcd : c ^ d = -1 := by
      simpa only [negOneRoots, Multiset.mem_toFinset, Polynomial.mem_nthRoots hd] using hc
    exact radialClass_eq_dq A G F q (negOneRoot_ne_zero hd hcd)
  have hpsiDdot : edgePsiDdot A G F P q =
      psiDdot WeightSeq.oneOne le_rfl (angularInputB A G F N M) := by
    rw [theorem_3_2_b A G F P hqE, lemma_7_3_b A G F N M, hroots]
    exact Finset.sum_congr rfl hrad_eq
  have hpsi : edgePsiDot A G F P q - edgePsiDdot A G F P q =
      -psiConv WeightSeq.oneOne le_rfl (angularInputB A G F N M) := by
    rw [hpsiDot, hpsiDdot, psiConv, AddMonoidHom.sub_apply, neg_sub]
  have hcontact : ∀ c ∈ (edgePoly P q).roots.toFinset,
      edgeContactClass A G F P q c = contactClass A G F q c N := fun c hc =>
    edgeContactClass_sumPow_eq A G F N M (hroots ▸ hc)
  have hsum : edgeContactSum A G F P q = contactTerm A G F q d := by
    unfold edgeContactSum edgeContactTerm contactTerm
    rw [hroots]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [edgeContactClass_sumPow_eq A G F N M hc, hrad_eq c hc, slope_num N M]
  exact ⟨hT0, hT1, hpsi, hcontact, hsum⟩

end NewtonTree.Section3
