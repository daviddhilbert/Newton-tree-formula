import NewtonTreeSection3.Terms
import NewtonTreeSection3.Dominance

/-! # Section 3: the part of the Milnor fiber in a slope interval (Step 2 of the proof of Theorem 3.2)

For a pair `(A, G, F)`, a nonzero polynomial `P` and `h = P(G, F)`: on the region `R` of a slope
interval with vertex `V = (i, j)`, the leading term of `h` is `c_V rv(G^i F^j)` (equation (3.1) of the
paper, from the dominance of `V`, `dominant_region`, and, on the zero sets, from the half-lines of the
Newton polygon), so by [TS] Lemma 4.4 (scalar slices) the part of the Milnor fiber of `h` in `R` has
the volume of the part of the Milnor fiber of `G^i F^j` in `R`, the vertex term:

* `rv_eq_vertex`: equation (3.1);
* `milnorOnSub_newtonRegion`: `𝒮_h([R_κ]) = T_κ`. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2

/-! ## Valuation, polynomial expansion, and scalar-slice helpers -/

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_lt_iff (x y : VFU) :
    valU x < valU y ↔ Values.vfValueHom y < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  exact not_congr (valU_le_iff y x)

private theorem valU_lt_one_iff (x : VFU) :
    valU x < 1 ↔ 1 < Values.vfValueHom x := by
  simpa only [map_one] using valU_lt_iff x 1

private theorem valU_cVF_eq_one {c : ℂ} (hc : c ≠ 0) : valU (cVF c) = 1 := by
  apply le_antisymm
  · exact (Valuation.mem_valuationSubring_iff valU _).mp (complex_mem_valuationSubring c)
  · have h := (valU_le_iff 1 (cVF c)).mpr
      (by rw [map_one, DiamondIntegral.Section8.Milnor.complex_value ambient c hc])
    simpa only [map_one] using h

private theorem cVF_ne_zero {c : ℂ} (hc : c ≠ 0) : cVF c ≠ 0 :=
  fun h => hc ((DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).injective
    (h.trans (map_zero _).symm))

private theorem rvU_eq_iff_valU_sub_lt {x y : VFU} (hx : x ≠ 0) (hy : y ≠ 0) :
    rvU x = rvU y ↔ valU (x - y) < valU x := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ valU (x - y) < valU x
  rw [← CanonicalRV.same_fibers valU Values.presentation_compatible x y,
    _root_.RVCalc.rv_eq_iff hx hy]

private theorem rvU_eq_of_valU_sub_lt {x y : VFU} (hx : x ≠ 0)
    (h : valU (x - y) < valU x) : rvU x = rvU y := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [sub_zero] at h
    exact lt_irrefl _ h
  exact (rvU_eq_iff_valU_sub_lt hx hy).mpr h

private def cTerm (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) (m : Fin 2 →₀ ℕ) : VFU :=
  cVF (P.coeff m) * (ab 0 ^ m 0 * ab 1 ^ m 1)

private theorem cEval_eq_sum (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval P ab = ∑ m ∈ P.support, cTerm P ab m := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [cTerm, Fin.prod_univ_two]

private theorem valU_cTerm (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    valU (cTerm P ab m) = valU (ab 0) ^ m 0 * valU (ab 1) ^ m 1 := by
  have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  simp only [cTerm, map_mul, map_pow, valU_cVF_eq_one hcoeff, one_mul]

private def posValue (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp
    ((Values.vrv_eq_infinity_iff _).mp h))⟩

private theorem posValue_pow (x : VFU) (hx : x ≠ 0) (k : ℕ) :
    (posValue x hx ^ k).val = Values.vfValueHom (x ^ k) :=
  (map_pow Values.gammaValHom (posValue x hx) k).trans (map_pow Values.vfValueHom x k).symm

private theorem posValue_monoValue {a b : VFU} (ha : a ≠ 0) (hb : b ≠ 0) (m : Fin 2 →₀ ℕ) :
    (monoValue (posValue a ha) (posValue b hb) m).val = Values.vfValueHom (a ^ m 0 * b ^ m 1) := by
  rw [monoValue, Values.gamma_val_mul, posValue_pow, posValue_pow, map_mul]

private theorem exp_ext' {m₁ m₂ : Fin 2 →₀ ℕ} (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) :
    m₁ = m₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem rvU_cEval_eq_cTerm_of_lt (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU)
    {V : Fin 2 →₀ ℕ} (hV : V ∈ P.support) (hT : cTerm P ab V ≠ 0)
    (hlt : ∀ m ∈ P.support, m ≠ V → valU (cTerm P ab m) < valU (cTerm P ab V)) :
    rvU (cEval P ab) = rvU (cTerm P ab V) := by
  have hTpos : 0 < valU (cTerm P ab V) := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hT)
  have hdiff : cEval P ab - cTerm P ab V = ∑ m ∈ P.support.erase V, cTerm P ab m := by
    rw [cEval_eq_sum, ← Finset.add_sum_erase _ _ hV, add_sub_cancel_left]
  have hsum_lt : valU (cTerm P ab V - cEval P ab) < valU (cTerm P ab V) := by
    rw [Valuation.map_sub_swap, hdiff]
    apply Valuation.map_sum_lt' valU hTpos
    intro m hm
    rw [Finset.mem_erase] at hm
    exact hlt m hm.2 hm.1
  exact (rvU_eq_of_valU_sub_lt hT hsum_lt).symm

private theorem rv_cVF_mul_eq_t_iff {c : ℂ} (hc : c ≠ 0) (y : VFU) :
    Section2.rv 𝕌 (cVF c * y) = Section2.rv 𝕌 tElem ↔ Section2.rv 𝕌 y = rvScalarT c⁻¹ := by
  have hcV : cVF c ≠ 0 := cVF_ne_zero hc
  have hinv : cVF c⁻¹ = (cVF c)⁻¹ :=
    map_inv₀ (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e) c
  let ν := RVOperations.rvHom (M := 𝕌)
  change ν (cVF c * y) = ν tElem ↔ ν y = ν (cVF c⁻¹ * tElem)
  constructor
  · intro h
    have hmul := congrArg (fun z => ν (cVF c⁻¹) * z) h
    rw [← map_mul, ← map_mul, ← mul_assoc, hinv, inv_mul_cancel₀ hcV, one_mul, ← hinv] at hmul
    exact hmul
  · intro h
    have hmul := congrArg (fun z => ν (cVF c) * z) h
    rw [← map_mul, ← map_mul, ← mul_assoc, hinv, mul_inv_cancel₀ hcV, one_mul] at hmul
    exact hmul

private theorem volObj_eq_of_carrier_eq {n : ℕ}
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject D₁) = VolObj (vfSetObject D₂) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
  (P : MvPolynomial (Fin 2) ℂ)

/-- **Equation (3.1).** Let `(A, G, F)` be a pair, `P ≠ 0`, `a` the lower end of a slope interval and
`V = faceBase P a` its vertex. At every point `x` of the region of the interval,
`rv(h(x)) = c_V rv(G(x)^i F(x)^j)` for `V = (i, j)`, `h = P(G, F)` (both sides `0` where the monomial
vanishes). -/
theorem rv_eq_vertex (hpair : IsPair A G F) (hP : P ≠ 0) {a : ℚ} (ha : a ∈ regionLowers P)
    (x : A) (hx : x.val ∈ (newtonRegion A G F a (upperSlope P a)).carrier) :
    rvU ((compMap P G F x).val 0) =
      rvU (cVF (P.coeff (faceBase P a)) * (compMap (monoPoly (faceBase P a)) G F x).val 0) := by
  obtain ⟨y, hyx, hnotboth, hlo, hhi⟩ := hx
  have hy : y = x := Subtype.ext hyx
  subst hy
  set V := faceBase P a
  set g := (G y).val 0
  set f := (F y).val 0
  have hVS : V ∈ P.support := newtonFace_subset P a (faceBase_mem P hP a)
  have hcV : P.coeff V ≠ 0 := MvPolynomial.mem_support_iff.mp hVS
  have hrhs : cVF (P.coeff V) * (compMap (monoPoly V) G F y).val 0 = cTerm P ![g, f] V := by
    rw [monoPoly, compMap_monomial_apply]
    rfl
  rw [compMap_apply, hrhs]
  by_cases hg0 : g = 0
  · have hf0 : f ≠ 0 := fun hf => hnotboth ⟨hg0, hf⟩
    have ha0 : a = 0 := by
      by_contra hane
      have hlt : Values.vfValueHom (g ^ a.num.natAbs) < Values.vfValueHom (f ^ a.den) :=
        hlo.resolve_left hane
      have hapos : 0 < a := lt_of_le_of_ne (regionLowers_nonneg P ha) (Ne.symm hane)
      have hpne : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hapos).ne'
      rw [hg0, zero_pow hpne, map_zero, ← Values.infinity_eq_zero] at hlt
      exact not_le_of_gt hlt (Values.le_infinity _)
    have hbase : ∀ m ∈ P.support, V 0 ≤ m 0 ∧ (m 0 = V 0 → V 1 ≤ m 1) := by
      intro m hm
      simpa only [V, ha0] using faceBase_zero P hm
    by_cases hV0 : V 0 = 0
    · have hT : cTerm P ![g, f] V ≠ 0 := by
        simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hV0, pow_zero, one_mul]
        exact mul_ne_zero (cVF_ne_zero hcV) (pow_ne_zero _ hf0)
      apply rvU_cEval_eq_cTerm_of_lt P ![g, f] hVS hT
      intro m hm hne
      by_cases hm0 : m 0 = 0
      · have h1le : V 1 ≤ m 1 := (hbase m hm).2 (hm0.trans hV0.symm)
        have h1lt : V 1 < m 1 :=
          lt_of_le_of_ne h1le (fun h1 => hne (exp_ext' (hm0.trans hV0.symm) h1.symm))
        rw [valU_cTerm P ![g, f] hm, valU_cTerm P ![g, f] hVS]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm0, hV0, pow_zero, one_mul]
        have hvf0 : 0 < valU f := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hf0)
        have hvf1 : valU f < 1 := (valU_lt_one_iff f).mpr (hpair.2 y)
        exact pow_lt_pow_right_of_lt_one₀ hvf0 hvf1 h1lt
      · have hm_zero : cTerm P ![g, f] m = 0 := by
          simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hg0, zero_pow hm0, zero_mul,
            mul_zero]
        rw [hm_zero, map_zero]
        exact zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hT)
    · have hsum0 : cEval P ![g, f] = 0 := by
        rw [cEval_eq_sum]
        apply Finset.sum_eq_zero
        intro m hm
        have hm0 : m 0 ≠ 0 :=
          Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hV0) (hbase m hm).1)
        simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hg0, zero_pow hm0, zero_mul,
          mul_zero]
      have hterm0 : cTerm P ![g, f] V = 0 := by
        simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hg0, zero_pow hV0, zero_mul,
          mul_zero]
      rw [hsum0, hterm0]
  · by_cases hf0 : f = 0
    · have htop : upperSlope P a = ⊤ := by
        cases hup : upperSlope P a with
        | top => rfl
        | coe r =>
          exfalso
          have hlt := hhi r hup
          rw [hf0, zero_pow r.den_nz, map_zero, ← Values.infinity_eq_zero] at hlt
          exact not_le_of_gt hlt (Values.le_infinity _)
      have hbase : ∀ m ∈ P.support, V 1 ≤ m 1 ∧ (m 1 = V 1 → V 0 ≤ m 0) :=
        fun m hm => faceBase_top P ha htop hm
      by_cases hV1 : V 1 = 0
      · have hT : cTerm P ![g, f] V ≠ 0 := by
          simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hV1, pow_zero, mul_one]
          exact mul_ne_zero (cVF_ne_zero hcV) (pow_ne_zero _ hg0)
        apply rvU_cEval_eq_cTerm_of_lt P ![g, f] hVS hT
        intro m hm hne
        by_cases hm1 : m 1 = 0
        · have h0le : V 0 ≤ m 0 := (hbase m hm).2 (hm1.trans hV1.symm)
          have h0lt : V 0 < m 0 :=
            lt_of_le_of_ne h0le (fun h0 => hne (exp_ext' h0.symm (hm1.trans hV1.symm)))
          rw [valU_cTerm P ![g, f] hm, valU_cTerm P ![g, f] hVS]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hm1, hV1, pow_zero, mul_one]
          have hvg0 : 0 < valU g := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hg0)
          have hvg1 : valU g < 1 := (valU_lt_one_iff g).mpr (hpair.1 y)
          exact pow_lt_pow_right_of_lt_one₀ hvg0 hvg1 h0lt
        · have hm_zero : cTerm P ![g, f] m = 0 := by
            simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hf0, zero_pow hm1, mul_zero]
          rw [hm_zero, map_zero]
          exact zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hT)
      · have hsum0 : cEval P ![g, f] = 0 := by
          rw [cEval_eq_sum]
          apply Finset.sum_eq_zero
          intro m hm
          have hm1 : m 1 ≠ 0 :=
            Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (Nat.pos_of_ne_zero hV1) (hbase m hm).1)
          simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hf0, zero_pow hm1, mul_zero]
        have hterm0 : cTerm P ![g, f] V = 0 := by
          simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hf0, zero_pow hV1, mul_zero]
        rw [hsum0, hterm0]
    · let α : GammaU := posValue g hg0
      let β : GammaU := posValue f hf0
      have hα : (1 : GammaU) < α := hpair.1 y
      have hβ : (1 : GammaU) < β := hpair.2 y
      have hlo' : a = 0 ∨ α ^ a.num.natAbs < β ^ a.den :=
        hlo.imp id fun hlt => by
          change (α ^ a.num.natAbs).val < (β ^ a.den).val
          rwa [posValue_pow, posValue_pow]
      have hhi' : ∀ b : ℚ, upperSlope P a = b → β ^ b.den < α ^ b.num.natAbs := fun b hb => by
        change (β ^ b.den).val < (α ^ b.num.natAbs).val
        rw [posValue_pow, posValue_pow]
        exact hhi b hb
      have hdom := (dominant_region P hP ha hα hβ hlo' hhi').2
      have hT : cTerm P ![g, f] V ≠ 0 :=
        mul_ne_zero (cVF_ne_zero hcV) (mul_ne_zero (pow_ne_zero _ hg0) (pow_ne_zero _ hf0))
      have hval_cTerm : ∀ m' ∈ P.support,
          Values.vfValueHom (cTerm P ![g, f] m') = (monoValue α β m').val := by
        intro m' hm'
        have hc' : P.coeff m' ≠ 0 := MvPolynomial.mem_support_iff.mp hm'
        simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
          DiamondIntegral.Section8.Milnor.complex_value ambient _ hc', one_mul]
        rw [← map_mul, ← posValue_monoValue hg0 hf0]
      apply rvU_cEval_eq_cTerm_of_lt P ![g, f] hVS hT
      intro m hm hne
      rw [valU_lt_iff, hval_cTerm V hVS, hval_cTerm m hm]
      exact hdom m hm hne

/-- **Step 2 of the proof of Theorem 3.2, the vertex part.** Let `(A, G, F)` be a pair, `P ≠ 0`, `a`
the lower end of a slope interval. The part of the Milnor fiber of `h = P(G, F)` in the region of the
interval has the volume `T` of the vertex term: `𝒮_h([R]) = 𝒮_{G^i F^j}([R])`. -/
theorem milnorOnSub_newtonRegion (hpair : IsPair A G F) (hP : P ≠ 0) {a : ℚ}
    (ha : a ∈ regionLowers P) :
    milnorOnSub A (compMap P G F) (newtonRegion A G F a (upperSlope P a))
        (newtonRegion_subset A G F a (upperSlope P a)) =
      vertexTerm A G F P a := by
  let R₀ := setCToS0 (newtonRegion A G F a (upperSlope P a))
  let hR := newtonRegion_subset A G F a (upperSlope P a)
  let mMap : GammaGroundMap R₀ (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
    (mapCToS0 (compMap (monoPoly (faceBase P a)) G F)).restrict hR
  have hcV : P.coeff (faceBase P a) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (newtonFace_subset P a (faceBase_mem P hP a))
  have hstep1 : milnorOnSub A (compMap P G F) (newtonRegion A G F a (upperSlope P a)) hR =
      VolObj (vfSetObject (scalarSlice (mixedToS R₀) (vfMapToS mMap) (P.coeff (faceBase P a))⁻¹)) := by
    unfold milnorOnSub milnorOp
    apply volObj_eq_of_carrier_eq
    ext x
    refine exists_congr fun d => and_congr_right fun _ => ?_
    let pt : A := ⟨d.val, hR d.property⟩
    change rvU ((compMap P G F pt).val 0) = rvU tElem ↔
      Section2.rv 𝕌 ((compMap (monoPoly (faceBase P a)) G F pt).val 0) =
        rvScalarT (P.coeff (faceBase P a))⁻¹
    rw [rv_eq_vertex A G F P hpair hP ha pt d.property]
    exact rv_cVF_mul_eq_t_iff hcV ((compMap (monoPoly (faceBase P a)) G F pt).val 0)
  have hstep2 : VolObj (vfSetObject (scalarSlice (mixedToS R₀) (vfMapToS mMap) (P.coeff (faceBase P a))⁻¹)) =
      milnorOp (mixedToS R₀) (vfMapToS mMap) :=
    lemma_4_4 R₀ mMap (P.coeff (faceBase P a))⁻¹ (inv_ne_zero hcV)
  have hstep3 : milnorOp (mixedToS R₀) (vfMapToS mMap) = vertexTerm A G F P a := by
    unfold vertexTerm milnorOnSub milnorOp
    exact volObj_eq_of_carrier_eq rfl
  exact hstep1.trans (hstep2.trans hstep3)

end NewtonTree.Section3
