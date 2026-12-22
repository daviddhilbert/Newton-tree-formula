import NewtonTreeSection5.Every
import NewtonTreeSection5.RadialOne

/-! # Section 5: polynomials without multiple factors (the paragraph after Theorem 5.4)

Let `P` be squarefree (no multiple factor in `ℂ[G, F]`), with a factorization `Φ` as in Theorem 5.4,
`P = P_0 ∏_l P_l^{μ_l}`. The factor `P_0` (with `P_0(0, 0) ≠ 0`) need not be constant (for instance
`P = G(1 + F)`), so `P` and `P_red` need not be equal and neither need their node polynomials: they
differ by the transforms of `P_0`, which keep the constant term `P_0(0, 0)`. What holds:

* all multiplicities `μ_l` are `1` (`theorem_5_4_squarefree_mult`);
* the Newton trees of `P_red` and of `P` have the same nodes (`theorem_5_4_squarefree_tree`), and
  corresponding nodes have the same pair, since `nodePair D v` does not depend on the polynomial;
* at corresponding nodes, the node polynomial `nodePoly P v` of `𝒯(P)` and `(P_red)_v = nodePoly Φ.red v`
  have the same Newton polygon, their edge polynomials differ by the factor `P_0(0, 0)` (so they have
  the same roots with the same multiplicities), and they have the same terms `T`, `Ψ̇`, `Ψ̈`, `C`, `K`
  of Definition 3.1 (`theorem_5_4_squarefree_terms`);
* at every node, the edge slopes and the simple roots of `P_v = nodePoly Φ.main v` are those of the node
  polynomial `nodePoly P v` of `𝒯(P)`; at every simple root, `μ^v_κ(c) = 1`,
  `D^{A_v, 1}_{q^v_κ}(c; P''_{v,κ,c}) = D^{A_v}_{q^v_κ}(c)` (Theorem 5.2 (a)) and `K^v_κ(c)` is the
  contact term of Theorem 4.4 (b); the terms of every node in the identity of Theorem 5.4 (a) are those
  of Theorem 4.4 (b) (`theorem_5_4_squarefree`);
* so the identity of Theorem 5.4 (a) is that of Theorem 4.4 (b), term by term
  (`theorem_5_4_squarefree_identity`). -/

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

variable {n : ℕ} (D : PairData n) {P : MvPolynomial (Fin 2) ℂ}

/-- **After Theorem 5.4, the multiplicities.** If `P` has no multiple factor, every multiplicity `μ_l`
of a factorization as in Theorem 5.4 is `1`. -/
theorem theorem_5_4_squarefree_mult (hsq : Squarefree P) (Φ : Factorization P) (l : Φ.ι) :
    Φ.mult l = 1 := by
  by_contra h
  have htwo : 2 ≤ Φ.mult l := by have := Φ.mult_pos l; omega
  have hpow : Φ.factor l * Φ.factor l ∣ Φ.factor l ^ Φ.mult l := by
    rw [← sq]
    exact pow_dvd_pow _ htwo
  have hprod : Φ.factor l ^ Φ.mult l ∣ Φ.main :=
    Finset.dvd_prod_of_mem (fun i => Φ.factor i ^ Φ.mult i) (Finset.mem_univ l)
  have hP : Φ.main ∣ P :=
    (congrArg (Φ.main ∣ ·) Φ.eq).mpr (dvd_mul_left _ _)
  exact (Φ.irreducible l).not_isUnit (hsq _ (hpow.trans (hprod.trans hP)))

private theorem main_eq_red (hsq : Squarefree P) (Φ : Factorization P) :
    Φ.main = Φ.red := by
  simp only [Factorization.main, Factorization.red, theorem_5_4_squarefree_mult hsq Φ, pow_one]

private theorem slopeWeight_pos_of_ne_zero {q : ℚ} (hq : 0 < q) {m : Fin 2 →₀ ℕ}
    (hm : m ≠ 0) : 0 < slopeWeight q m := by
  have hp : q.num.natAbs ≠ 0 := (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne').ne'
  apply Nat.pos_of_ne_zero
  intro hw
  simp only [slopeWeight, Nat.add_eq_zero_iff, mul_eq_zero, q.den_nz, hp, false_or] at hw
  apply hm
  ext i
  fin_cases i
  · exact hw.1
  · exact hw.2

private theorem constantCoeff_childPoly {R : MvPolynomial (Fin 2) ℂ}
    (hR : MvPolynomial.constantCoeff R ≠ 0) {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) :
    MvPolynomial.constantCoeff (childPoly R q c) = MvPolynomial.constantCoeff R := by
  have hm : 0 ∈ R.support := MvPolynomial.mem_support_iff.mpr hR
  have hshift : 0 ≤ -childShift R q := by
    have h := childShift_le R (q := q) hm
    simp only [uExp, Finsupp.zero_apply, Nat.cast_zero, zero_mul, sub_zero] at h
    omega
  simp only [childPoly, map_mul, map_sum, map_pow, map_add, MvPolynomial.constantCoeff_C,
    MvPolynomial.constantCoeff_X, add_zero]
  rw [Finset.sum_eq_single 0]
  · simp only [slopeWeight, uExp, Finsupp.zero_apply, mul_zero, add_zero, Nat.cast_zero,
      zero_mul, sub_zero, zero_sub, pow_zero, mul_one]
    rw [← zpow_natCast, Int.toNat_of_nonneg hshift, mul_left_comm, ← zpow_add₀ hc, add_neg_cancel,
      zpow_zero, mul_one, MvPolynomial.constantCoeff_eq]
  · intro m _ hne
    rw [zero_pow (slopeWeight_pos_of_ne_zero hq hne).ne', mul_zero, zero_mul]
  · exact fun hn => (hn hm).elim

private theorem constantCoeff_nodePoly {R : MvPolynomial (Fin 2) ℂ}
    (hR : MvPolynomial.constantCoeff R ≠ 0) {v : List (ℚ × ℂ)}
    (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) :
    MvPolynomial.constantCoeff (nodePoly R v) = MvPolynomial.constantCoeff R := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    have htail := ih (fun t ht => hv t (List.mem_cons_of_mem s ht))
    obtain ⟨hq, hc⟩ := hv s List.mem_cons_self
    exact (constantCoeff_childPoly (htail.symm ▸ hR) hq hc).trans htail

private theorem nodePoly_eq_unitPart_mul_red (hsq : Squarefree P) (Φ : Factorization P)
    {v : List (ℚ × ℂ)} (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) :
    nodePoly P v = nodePoly Φ.unitPart v * nodePoly Φ.red v := by
  have hfactor : P = Φ.unitPart * Φ.red := (show P = Φ.unitPart * Φ.main from Φ.eq).trans
    (congrArg (Φ.unitPart * ·) (main_eq_red hsq Φ))
  exact (congrArg (fun R => nodePoly R v) hfactor).trans
    (nodePoly_mul (fun h => Φ.unitPart_constantCoeff (by simp [h])) Φ.squarefree_red.ne_zero hv)

private theorem newtonFace_eq_singleton_zero {R : MvPolynomial (Fin 2) ℂ}
    (hR : MvPolynomial.constantCoeff R ≠ 0) {q : ℚ} (hq : 0 < q) :
    newtonFace R q = {0} := by
  have hmem : 0 ∈ R.support := MvPolynomial.mem_support_iff.mpr hR
  ext m
  rw [Finset.mem_singleton]
  constructor
  · intro hm
    have hw := slopeWeight_le_of_mem_newtonFace R hm hmem
    simp only [slopeWeight, Finsupp.zero_apply, mul_zero, add_zero] at hw
    by_contra hne
    exact (not_lt_of_ge hw) (slopeWeight_pos_of_ne_zero hq hne)
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨hmem, fun n _ => by simp [slopeWeight]⟩

private theorem edgePoly_mul_of_constantCoeff_ne_zero {S R : MvPolynomial (Fin 2) ℂ}
    (hS : MvPolynomial.constantCoeff S ≠ 0) (hR : R ≠ 0) {q : ℚ} (hq : 0 < q) :
    edgePoly (S * R) q = Polynomial.C (MvPolynomial.constantCoeff S) * edgePoly R q := by
  rw [lemma_5_3_a (fun h => hS (by simp [h])) hR hq]
  congr 1
  simp only [edgePoly, newtonFace_eq_singleton_zero hS hq, Finset.sum_singleton,
    faceStep, Finsupp.zero_apply, Nat.zero_sub, Nat.zero_div, Polynomial.monomial_zero_left,
    MvPolynomial.constantCoeff_eq]

private theorem mem_edgeSlopes_iff_natDegree_pos {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0)
    {q : ℚ} (hq : 0 < q) : q ∈ edgeSlopes R ↔ 0 < (edgePoly R q).natDegree := by
  refine ⟨edgePoly_natDegree_pos R, fun hdeg => (mem_edgeSlopes R).mpr ⟨hq, ?_⟩⟩
  rw [edgePoly_natDegree] at hdeg
  refine Finset.one_lt_card.mpr ⟨faceBase R q, faceBase_mem R hR q,
    faceTop R q, faceTop_mem R hR q, ?_⟩
  intro heq
  rw [← heq] at hdeg
  simp [faceStep] at hdeg

private theorem edgeSlopes_mul_of_constantCoeff_ne_zero {S R : MvPolynomial (Fin 2) ℂ}
    (hS : MvPolynomial.constantCoeff S ≠ 0) (hR : R ≠ 0) :
    edgeSlopes (S * R) = edgeSlopes R := by
  ext q
  by_cases hq : 0 < q
  · have hS' : S ≠ 0 := fun h => hS (by simp [h])
    rw [mem_edgeSlopes_iff_natDegree_pos (mul_ne_zero hS' hR) hq,
      mem_edgeSlopes_iff_natDegree_pos hR hq, edgePoly_mul_of_constantCoeff_ne_zero hS hR hq,
      Polynomial.natDegree_C_mul hS]
  · exact iff_of_false (fun h => hq (edgeSlopes_pos _ h)) (fun h => hq (edgeSlopes_pos _ h))

private theorem roots_mul_of_constantCoeff_ne_zero {S R : MvPolynomial (Fin 2) ℂ}
    (hS : MvPolynomial.constantCoeff S ≠ 0) (hR : R ≠ 0) {q : ℚ} (hq : 0 < q) :
    (edgePoly (S * R) q).roots = (edgePoly R q).roots := by
  rw [edgePoly_mul_of_constantCoeff_ne_zero hS hR hq, Polynomial.roots_C_mul _ hS]

/-- A factor with nonzero constant term preserves the base at every nonnegative slope. -/
private theorem faceBase_mul_of_constantCoeff_ne_zero {S R : MvPolynomial (Fin 2) ℂ}
    (hS : MvPolynomial.constantCoeff S ≠ 0) (hR : R ≠ 0) {q : ℚ} (hq : 0 ≤ q) :
    faceBase (S * R) q = faceBase R q := by
  have hS' : S ≠ 0 := fun h => hS (by simp [h])
  have hbase {b : ℚ} (hb : 0 < b) : faceBase (S * R) b = faceBase R b := by
    have hm := faceBase_mem S hS' b
    rw [newtonFace_eq_singleton_zero hS hb, Finset.mem_singleton] at hm
    rw [lemma_5_3_a_faceBase hS' hR hb, hm, zero_add]
  rcases hq.eq_or_lt with rfl | hq
  · -- Use a positive slope in the interval with lower endpoint zero.
    have hu : upperSlope (S * R) 0 = upperSlope R 0 := by
      simp only [upperSlope, edgeSlopes_mul_of_constantCoeff_ne_zero hS hR]
    have ⟨b, hb, hbu⟩ : ∃ b : ℚ, 0 < b ∧ (b : WithTop ℚ) < upperSlope R 0 := by
      cases he : upperSlope R 0 with
      | top => exact ⟨1, zero_lt_one, WithTop.coe_lt_top _⟩
      | coe u =>
        obtain ⟨b, hb, hbu⟩ := exists_between (upperSlope_mem R he).2
        exact ⟨b, hb, WithTop.coe_lt_coe.mpr hbu⟩
    have hfirst (T : MvPolynomial (Fin 2) ℂ) (hT : T ≠ 0)
        (hbu : (b : WithTop ℚ) < upperSlope T 0) : faceBase T b = faceBase T 0 := by
      have hm := faceBase_mem T hT b
      rw [newtonFace_of_mem_interval T hT (Finset.mem_insert_self _ _) hb hbu,
        Finset.mem_singleton] at hm
      exact hm
    rw [← hfirst (S * R) (mul_ne_zero hS' hR) (hu.symm ▸ hbu), ← hfirst R hR hbu]
    exact hbase hb
  · exact hbase hq

/-- **After Theorem 5.4, the trees.** If `P` has no multiple factor, the Newton trees of `P_red` and of
`P` have the same nodes. -/
theorem theorem_5_4_squarefree_tree (hsq : Squarefree P) (Φ : Factorization P) :
    newtonTree Φ.red = newtonTree P := by
  ext v
  induction v with
  | nil => exact iff_of_true (nil_mem_newtonTree _) (nil_mem_newtonTree _)
  | cons s v ih =>
    rw [cons_mem_newtonTree, cons_mem_newtonTree, ih]
    refine and_congr_right fun hv => ?_
    have hsteps := step_pos_of_mem_newtonTree hv
    have hS : MvPolynomial.constantCoeff (nodePoly Φ.unitPart v) ≠ 0 := by
      rw [constantCoeff_nodePoly Φ.unitPart_constantCoeff hsteps]
      exact Φ.unitPart_constantCoeff
    have hR := nodePoly_ne_zero_of_steps Φ.squarefree_red.ne_zero hsteps
    rw [nodePoly_eq_unitPart_mul_red hsq Φ hsteps, mem_childIndex, mem_childIndex,
      edgeSlopes_mul_of_constantCoeff_ne_zero hS hR]
    refine and_congr_right fun hq => ?_
    simp only [multipleRoots, ← Polynomial.count_roots,
      roots_mul_of_constantCoeff_ne_zero hS hR (edgeSlopes_pos _ hq)]

/-! ## Scalar invariance on definable subsets of a pair -/

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_lt_one_iff (x : VFU) : valU x < 1 ↔ 1 < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  simpa only [map_one] using not_congr (valU_le_iff 1 x)

private theorem valU_cVF_eq_one {c : ℂ} (hc : c ≠ 0) : valU (cVF c) = 1 := by
  apply le_antisymm
  · exact (Valuation.mem_valuationSubring_iff valU _).mp (complex_mem_valuationSubring c)
  · have h := (valU_le_iff 1 (cVF c)).mpr
      (by rw [map_one, DiamondIntegral.Section8.Milnor.complex_value ambient c hc])
    simpa only [map_one] using h

private theorem cVF_ne_zero {c : ℂ} (hc : c ≠ 0) : cVF c ≠ 0 :=
  fun h => hc ((ambientComplexFieldHom ambient.e).injective (h.trans (map_zero _).symm))

private def cTerm (R : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) (m : Fin 2 →₀ ℕ) : VFU :=
  cVF (R.coeff m) * (ab 0 ^ m 0 * ab 1 ^ m 1)

private theorem cEval_eq_sum (R : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval R ab = ∑ m ∈ R.support, cTerm R ab m := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [cTerm, Fin.prod_univ_two]

/-- Evaluating at two inputs of positive valuation preserves the leading term of the constant. -/
private theorem rvU_cEval_eq_constantCoeff (R : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU)
    (hR : MvPolynomial.constantCoeff R ≠ 0) (ha : 1 < Values.vfValueHom (ab 0))
    (hb : 1 < Values.vfValueHom (ab 1)) :
    rvU (cEval R ab) = rvU (cVF (MvPolynomial.constantCoeff R)) := by
  let k := cVF (MvPolynomial.constantCoeff R)
  have hk : k ≠ 0 := cVF_ne_zero hR
  have hkval : valU k = 1 := valU_cVF_eq_one hR
  have hmem : 0 ∈ R.support := MvPolynomial.mem_support_iff.mpr hR
  have hterm0 : cTerm R ab 0 = k := by
    simp [cTerm, k, MvPolynomial.constantCoeff_eq]
  have hdiff : cEval R ab - k = ∑ m ∈ R.support.erase 0, cTerm R ab m := by
    rw [cEval_eq_sum, ← Finset.add_sum_erase _ _ hmem, hterm0, add_sub_cancel_left]
  have ha' := (valU_lt_one_iff (ab 0)).mpr ha
  have hb' := (valU_lt_one_iff (ab 1)).mpr hb
  have hsmall : valU (k - cEval R ab) < 1 := by
    rw [Valuation.map_sub_swap, hdiff]
    apply Valuation.map_sum_lt' valU zero_lt_one
    intro m hm
    obtain ⟨hm0, hmR⟩ := Finset.mem_erase.mp hm
    have hcoords : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra! h
      apply hm0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [cTerm, map_mul, map_pow, valU_cVF_eq_one (MvPolynomial.mem_support_iff.mp hmR),
      one_mul]
    rcases hcoords with hi | hj
    · exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb'.le)).trans_lt
        (pow_lt_one₀ zero_le ha' hi)
    · exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ha'.le)).trans_lt
        (pow_lt_one₀ zero_le hb' hj)
  have heval : cEval R ab ≠ 0 := by
    intro h
    rw [h, sub_zero, hkval] at hsmall
    exact (lt_irrefl _ hsmall)
  symm
  change CanonicalRV.encodedRv k = CanonicalRV.encodedRv (cEval R ab)
  rw [← CanonicalRV.same_fibers valU Values.presentation_compatible k (cEval R ab),
    _root_.RVCalc.rv_eq_iff hk heval, hkval]
  exact hsmall

private theorem rv_cVF_mul_eq_t_iff {c : ℂ} (hc : c ≠ 0) (y : VFU) :
    rvU (cVF c * y) = rvU tElem ↔ rvU y = rvScalarT c⁻¹ := by
  have hcV : cVF c ≠ 0 := cVF_ne_zero hc
  have hinv : cVF c⁻¹ = (cVF c)⁻¹ := map_inv₀ (ambientComplexFieldHom ambient.e) c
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

private theorem volObj_eq_of_carrier_eq
    {A B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : A.carrier = B.carrier) :
    VolObj (vfSetObject A) = VolObj (vfSetObject B) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

private theorem rv_compMap_mul_eq_t_iff (hD : IsPair D.A D.G D.F)
    {S : MvPolynomial (Fin 2) ℂ} (hS : MvPolynomial.constantCoeff S ≠ 0)
    (R : MvPolynomial (Fin 2) ℂ) (x : D.A) :
    rvU ((compMap (S * R) D.G D.F x).val 0) = rvU tElem ↔
      rvU ((compMap R D.G D.F x).val 0) = rvScalarT (MvPolynomial.constantCoeff S)⁻¹ := by
  let ab : Fin 2 → VFU := ![(D.G x).val 0, (D.F x).val 0]
  change rvU (cEval (S * R) ab) = rvU tElem ↔
    rvU (cEval R ab) = rvScalarT (MvPolynomial.constantCoeff S)⁻¹
  have hmul : cEval (S * R) ab = cEval S ab * cEval R ab := by
    simp only [cEval, DiamondIntegral.Section8.Milnor.fN, map_mul]
  have hr := rvU_cEval_eq_constantCoeff S ab hS (hD.1 x) (hD.2 x)
  have hrv : rvU (cEval (S * R) ab) = rvU (cVF (MvPolynomial.constantCoeff S) * cEval R ab) := by
    let ν := RVOperations.rvHom (M := 𝕌)
    change ν (cEval (S * R) ab) = ν (cVF (MvPolynomial.constantCoeff S) * cEval R ab)
    change ν (cEval S ab) = ν (cVF (MvPolynomial.constantCoeff S)) at hr
    rw [hmul, map_mul, map_mul, hr]
  rw [hrv, rv_cVF_mul_eq_t_iff hS]

/-- The Milnor fiber on a definable subset is invariant under a factor with nonzero constant term. -/
private theorem milnorOp_restrict_mul_eq (hD : IsPair D.A D.G D.F)
    {S : MvPolynomial (Fin 2) ℂ} (hS : MvPolynomial.constantCoeff S ≠ 0)
    (R : MvPolynomial (Fin 2) ℂ)
    (B : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0))
    (hB : B.carrier ⊆ D.A.carrier) :
    milnorOp (mixedToS B) ((vfMapToS (mapCToS0 (compMap (S * R) D.G D.F))).restrict hB) =
      milnorOp (mixedToS B) ((vfMapToS (mapCToS0 (compMap R D.G D.F))).restrict hB) := by
  let H : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1)) :=
    (mapCToS0 (compMap R D.G D.F)).restrict hB
  let c := MvPolynomial.constantCoeff S
  calc
    _ = VolObj (vfSetObject (scalarSlice (mixedToS B) (vfMapToS H) c⁻¹)) := by
      unfold milnorOp
      apply volObj_eq_of_carrier_eq
      ext x
      exact exists_congr fun a => and_congr_right fun _ =>
        rv_compMap_mul_eq_t_iff D hD hS R ⟨a.val, hB a.property⟩
    _ = milnorOp (mixedToS B) (vfMapToS H) := lemma_4_4 B H c⁻¹ (inv_ne_zero hS)
    _ = _ := by
      unfold milnorOp
      exact volObj_eq_of_carrier_eq rfl

/-- A factor `S` with `S(0, 0) ≠ 0` changes none of the Newton data and none of the terms of
Definition 3.1 of a nonzero polynomial `R`, on a pair: the edge polynomials are multiplied by `S(0, 0)`. -/
private theorem terms_mul_of_constantCoeff_ne_zero (E : PairData n) (hE : IsPair E.A E.G E.F)
    {S R : MvPolynomial (Fin 2) ℂ} (hS : MvPolynomial.constantCoeff S ≠ 0) (hR : R ≠ 0) :
    (regionLowers R = regionLowers (S * R) ∧ edgeSlopes R = edgeSlopes (S * R) ∧
      ∀ q : ℚ, 0 ≤ q → faceBase R q = faceBase (S * R) q) ∧
    (∀ q ∈ edgeSlopes (S * R),
      edgePoly (S * R) q = Polynomial.C (MvPolynomial.constantCoeff S) * edgePoly R q ∧
        (edgePoly R q).roots = (edgePoly (S * R) q).roots) ∧
    (∀ a ∈ regionLowers (S * R), vertexTerm E.A E.G E.F R a = vertexTerm E.A E.G E.F (S * R) a) ∧
    (∀ q ∈ edgeSlopes (S * R),
      edgePsiDot E.A E.G E.F R q = edgePsiDot E.A E.G E.F (S * R) q ∧
        edgePsiDdot E.A E.G E.F R q = edgePsiDdot E.A E.G E.F (S * R) q) ∧
    (∀ q ∈ edgeSlopes (S * R), ∀ c : ℂ,
      edgeContactClass E.A E.G E.F R q c = edgeContactClass E.A E.G E.F (S * R) q c ∧
        edgeContactTerm E.A E.G E.F R q c = edgeContactTerm E.A E.G E.F (S * R) q c) := by
  have hslopes : edgeSlopes (S * R) = edgeSlopes R := edgeSlopes_mul_of_constantCoeff_ne_zero hS hR
  have hbase (q : ℚ) (hq : 0 ≤ q) : faceBase (S * R) q = faceBase R q :=
    faceBase_mul_of_constantCoeff_ne_zero hS hR hq
  have hroots (q : ℚ) (hq : q ∈ edgeSlopes (S * R)) :
      (edgePoly R q).roots = (edgePoly (S * R) q).roots :=
    (roots_mul_of_constantCoeff_ne_zero hS hR (edgeSlopes_pos _ hq)).symm
  have hclass (q : ℚ) (c : ℂ) :
      edgeContactClass E.A E.G E.F R q c = edgeContactClass E.A E.G E.F (S * R) q c :=
    (milnorOp_restrict_mul_eq E hE hS R (setCToS0 (contactSet E.A E.G E.F q c))
      (contactSet_subset E.A E.G E.F q c)).symm
  refine ⟨⟨?_, hslopes.symm, fun q hq => (hbase q hq).symm⟩, fun q hq =>
    ⟨edgePoly_mul_of_constantCoeff_ne_zero hS hR (edgeSlopes_pos _ hq), hroots q hq⟩,
    fun a ha => ?_, fun q hq => ⟨?_, ?_⟩, fun q _ c => ⟨hclass q c, ?_⟩⟩
  · simp only [regionLowers, hslopes]
  · simp only [vertexTerm, hbase a (regionLowers_nonneg (S * R) ha), upperSlope, hslopes]
  · let I := edgeSliceSet q (faceBase R q)
    let hI := isRationalPolyhedralSet_edgeSliceSet q (faceBase R q)
    let φ := mapCToS0 (pairMap E.G E.F)
    let B := valueRestrictTuple (setCToS0 E.A) φ I hI
    have hB := valueRestrictTuple_subset (setCToS0 E.A) φ I hI
    simp only [edgePsiDot, hbase q (edgeSlopes_pos _ hq).le]
    exact (milnorOp_restrict_mul_eq E hE hS R B hB).symm
  · have hqR : q ∈ edgeSlopes R := hslopes ▸ hq
    rw [theorem_3_2_b E.A E.G E.F R hqR, theorem_3_2_b E.A E.G E.F (S * R) hq, hroots q hq]
  · exact congrArg (· + radialClass E.A E.G E.F q c) (hclass q c)

/-- **After Theorem 5.4, corresponding nodes of `𝒯(P)` and `𝒯_red`.** Let `(A, G, F)` be a pair and `P`
a complex polynomial without multiple factor, with a factorization `P = P_0 P_red` as in Theorem 5.4.
Let `v` be a node of `𝒯(P)`, with the pair `(A_v, G_v, F_v) = nodePair D v`, the transform
`(P_red)_v = nodePoly Φ.red v` and the transform `P̃_v = nodePoly P v` of `P` itself. Then:

* (i) `P̃_v` and `(P_red)_v` have the same Newton polygon: the same edge slopes, the same lower ends
  of the slope intervals, and the same base points `faceBase` at every slope `q ≥ 0` (so the same
  vertices `V_κ`, the base points at the lower ends);
* (ii) at every edge slope, the edge polynomial of `P̃_v` is `P_0(0, 0)` times that of `(P_red)_v`,
  so the two have the same roots with the same multiplicities;
* (iii) the vertex terms `T^v_κ` agree;
* (iv) the edge terms `Ψ̇^v_κ` and `Ψ̈^v_κ` agree;
* (v) the contact classes `C^v_κ(c)` and the contact terms `K^v_κ(c) = C^v_κ(c) + D^{A_v}_{q^v_κ}(c)`
  agree. Definition 3.1 defines them at the roots `c` of the edge polynomial; their Lean definitions
  (`edgeContactClass`, `edgeContactTerm`) make sense for every `c ∈ ℂ`, and they agree for every `c`.

The pair `nodePair D v` of a node is a function of the pair `(A, G, F)` and the path `v` alone, not of
the polynomial, so corresponding nodes have the same pair; the two trees have the same nodes by
`theorem_5_4_squarefree_tree`. This gives claims (a)–(c) of the paragraph after Theorem 5.4. The
contact terms of the identity of Theorem 5.4 (a), at the roots simple for `(P_red)_v`, are compared in
`theorem_5_4_squarefree`, and claim (d) is `theorem_5_4_squarefree_identity`. No hypothesis on
`P(0, 0)` is needed. -/
theorem theorem_5_4_squarefree_terms (hD : IsPair D.A D.G D.F) (hsq : Squarefree P)
    (Φ : Factorization P) {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree P) :
    (regionLowers (nodePoly Φ.red v) = regionLowers (nodePoly P v) ∧
      edgeSlopes (nodePoly Φ.red v) = edgeSlopes (nodePoly P v) ∧
      ∀ q : ℚ, 0 ≤ q → faceBase (nodePoly Φ.red v) q = faceBase (nodePoly P v) q) ∧
    (∀ q ∈ edgeSlopes (nodePoly P v),
      edgePoly (nodePoly P v) q =
          Polynomial.C (MvPolynomial.constantCoeff Φ.unitPart) * edgePoly (nodePoly Φ.red v) q ∧
        (edgePoly (nodePoly Φ.red v) q).roots = (edgePoly (nodePoly P v) q).roots) ∧
    (∀ a ∈ regionLowers (nodePoly P v),
      vertexTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.red v) a =
        vertexTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) a) ∧
    (∀ q ∈ edgeSlopes (nodePoly P v),
      edgePsiDot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.red v) q =
          edgePsiDot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q ∧
        edgePsiDdot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.red v) q =
          edgePsiDdot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q) ∧
    (∀ q ∈ edgeSlopes (nodePoly P v), ∀ c : ℂ,
      edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.red v) q c =
          edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c ∧
        edgeContactTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.red v) q c =
          edgeContactTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c) := by
  have hsteps := step_pos_of_mem_newtonTree hv
  have hS0 := constantCoeff_nodePoly Φ.unitPart_constantCoeff hsteps
  have hS : MvPolynomial.constantCoeff (nodePoly Φ.unitPart v) ≠ 0 :=
    hS0.symm ▸ Φ.unitPart_constantCoeff
  have hR := nodePoly_ne_zero_of_steps Φ.squarefree_red.ne_zero hsteps
  rw [nodePoly_eq_unitPart_mul_red hsq Φ hsteps, ← hS0]
  exact terms_mul_of_constantCoeff_ne_zero (nodePair D v) (isPair_nodePair hD hv) hS hR

/-- **After Theorem 5.4, the terms of a node.** Let `(A, G, F)` be a pair and `P` a complex polynomial
without multiple factor with `P(0, 0) = 0`, with a factorization as in Theorem 5.4. At every node `v`
of `𝒯(P)`:

* (i) `P_v` and `nodePoly P v` have the same edge slopes, and for each slope the roots that are simple
  for `(P_red)_v` are the simple roots of the edge polynomial of `nodePoly P v`;
* (ii) at each such root, `μ^v_q(c) = 1`, `D^{A_v, 1}_q(c; P''_{v,q,c}) = D^{A_v}_q(c)`, and the
  contact term `K^v_q(c)` of Theorem 5.4 is the contact term `K^v_q(c)` of Theorem 4.4 (b);
* (iii) the terms of `v` in the identity of Theorem 5.4 (a) are its terms in the identity of
  Theorem 4.4 (b). -/
theorem theorem_5_4_squarefree (hD : IsPair D.A D.G D.F) (hsq : Squarefree P)
    (h0 : MvPolynomial.constantCoeff P = 0) (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree P) :
    (edgeSlopes (nodePoly Φ.main v) = edgeSlopes (nodePoly P v) ∧
      ∀ q ∈ edgeSlopes (nodePoly Φ.main v),
        simpleRoots (nodePoly Φ.red v) q = simpleRoots (nodePoly P v) q) ∧
    (∀ q ∈ edgeSlopes (nodePoly Φ.main v), ∀ c ∈ simpleRoots (nodePoly Φ.red v) q,
      Φ.rootMult v q c = 1 ∧
      dmuClass (nodePair D v).A (nodePair D v).G (nodePair D v).F q c (Φ.rootMult v q c)
          (Φ.rootCofactor v q c) =
        radialClass (nodePair D v).A (nodePair D v).G (nodePair D v).F q c ∧
      multContactTerm D Φ v q c =
        edgeContactTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c) ∧
    multNodeTerm D Φ v = nodeRadialTerm D P v + nodeContactTerm D P v := by
  -- The term comparison holds for every constant coefficient of P.
  have _ := h0
  let E := nodePair D v
  let S := nodePoly Φ.unitPart v
  let R := nodePoly Φ.red v
  let T := nodePoly P v
  have hE : IsPair E.A E.G E.F := isPair_nodePair hD hv
  have hsteps := step_pos_of_mem_newtonTree hv
  have hvred : v ∈ newtonTree Φ.red := (theorem_5_4_squarefree_tree hsq Φ).symm ▸ hv
  have hprod : T = S * R := nodePoly_eq_unitPart_mul_red hsq Φ hsteps
  have hS : MvPolynomial.constantCoeff S ≠ 0 :=
    (constantCoeff_nodePoly Φ.unitPart_constantCoeff hsteps).symm ▸ Φ.unitPart_constantCoeff
  have hR : R ≠ 0 := nodePoly_ne_zero_of_steps Φ.squarefree_red.ne_zero hsteps
  have hmain : nodePoly Φ.main v = R := congrArg (fun Q => nodePoly Q v) (main_eq_red hsq Φ)
  have hslopes : edgeSlopes T = edgeSlopes R :=
    hprod.symm ▸ edgeSlopes_mul_of_constantCoeff_ne_zero hS hR
  have hsimple (q : ℚ) (hq : q ∈ edgeSlopes R) : simpleRoots R q = simpleRoots T q := by
    rw [hprod]
    simp only [simpleRoots, ← Polynomial.count_roots,
      roots_mul_of_constantCoeff_ne_zero hS hR (edgeSlopes_pos _ hq)]
  have hbase (q : ℚ) (hq : 0 ≤ q) : faceBase T q = faceBase R q :=
    hprod.symm ▸ faceBase_mul_of_constantCoeff_ne_zero hS hR hq
  have hrootTerms (q : ℚ) (hq : q ∈ edgeSlopes (nodePoly Φ.main v)) (c : ℂ)
      (hc : c ∈ simpleRoots R q) :
      Φ.rootMult v q c = 1 ∧
        dmuClass E.A E.G E.F q c (Φ.rootMult v q c) (Φ.rootCofactor v q c) =
          radialClass E.A E.G E.F q c ∧
        multContactTerm D Φ v q c = edgeContactTerm E.A E.G E.F T q c := by
    obtain ⟨l, hl, _⟩ := theorem_5_4_a_factor Φ hvred hq hc
    obtain ⟨_, _, _, hm, hcofactor, hvalue, _⟩ :=
      theorem_5_4_a_factor_simple Φ hvred hq hc hl
    have hm1 := hm.trans (theorem_5_4_squarefree_mult hsq Φ l)
    have hc0 : c ≠ 0 := edgePoly_root_ne_zero R q
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc).1)
    have hdmu :
        dmuClass E.A E.G E.F q c (Φ.rootMult v q c) (Φ.rootCofactor v q c) =
          radialClass E.A E.G E.F q c := by
      rw [hm1]
      exact theorem_5_2_a_one E.A E.G E.F hE (edgeSlopes_pos _ hq) hc0 hcofactor hvalue
    refine ⟨hm1, hdmu, ?_⟩
    change edgeContactClass E.A E.G E.F (nodePoly Φ.main v) q c +
      dmuClass E.A E.G E.F q c (Φ.rootMult v q c) (Φ.rootCofactor v q c) =
        edgeContactClass E.A E.G E.F T q c + radialClass E.A E.G E.F q c
    rw [hdmu, hmain, hprod]
    exact congrArg (· + radialClass E.A E.G E.F q c)
      (milnorOp_restrict_mul_eq E hE hS R (setCToS0 (contactSet E.A E.G E.F q c))
        (contactSet_subset E.A E.G E.F q c)).symm
  refine ⟨⟨?_, ?_⟩, hrootTerms, ?_⟩
  · rw [hmain, hslopes]
  · intro q hq
    rw [hmain] at hq
    exact hsimple q hq
  have hregions : regionLowers T = regionLowers R := by
    simp only [regionLowers, hslopes]
  have hvertex : (∑ a ∈ regionLowers R, vertexTerm E.A E.G E.F R a) =
      ∑ a ∈ regionLowers R, vertexTerm E.A E.G E.F T a := by
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [vertexTerm, hbase a (regionLowers_nonneg R ha), upperSlope, hslopes]
  have hedge : (∑ q ∈ edgeSlopes R, edgePsiDot E.A E.G E.F R q) =
      ∑ q ∈ edgeSlopes R, edgePsiDot E.A E.G E.F T q := by
    refine Finset.sum_congr rfl fun q hq => ?_
    have hb := hbase q (edgeSlopes_pos R hq).le
    let I := edgeSliceSet q (faceBase R q)
    let hI := isRationalPolyhedralSet_edgeSliceSet q (faceBase R q)
    let φ := mapCToS0 (pairMap E.G E.F)
    let B := valueRestrictTuple (setCToS0 E.A) φ I hI
    have hB := valueRestrictTuple_subset (setCToS0 E.A) φ I hI
    simp only [edgePsiDot, hb]
    exact (milnorOp_restrict_mul_eq E hE hS R B hB).symm.trans
      (congrArg (fun Q =>
        milnorOnValuesTuple (setCToS0 E.A) (mapCToS0 (compMap Q E.G E.F)) φ I hI) hprod.symm)
  unfold multNodeTerm nodeRadialTerm nodeContactTerm
  change
    (∑ a ∈ regionLowers (nodePoly Φ.main v), vertexTerm E.A E.G E.F (nodePoly Φ.main v) a) +
      (∑ q ∈ edgeSlopes (nodePoly Φ.main v), edgePsiDot E.A E.G E.F (nodePoly Φ.main v) q) +
      (∑ q ∈ edgeSlopes (nodePoly Φ.main v), ∑ c ∈ simpleRoots R q,
        (-dmuClass E.A E.G E.F q c (Φ.rootMult v q c) (Φ.rootCofactor v q c) +
          multContactTerm D Φ v q c)) =
    (∑ a ∈ regionLowers T, vertexTerm E.A E.G E.F T a) +
      (∑ q ∈ edgeSlopes T, edgePsiDot E.A E.G E.F T q) -
      (∑ q ∈ edgeSlopes T, ∑ c ∈ simpleRoots T q, radialClass E.A E.G E.F q c) +
      ∑ q ∈ edgeSlopes T, ∑ c ∈ simpleRoots T q, edgeContactTerm E.A E.G E.F T q c
  rw [hmain, hvertex, hedge, hregions, hslopes, sub_eq_add_neg]
  conv_rhs => rw [add_assoc, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  let common := (∑ a ∈ regionLowers R, vertexTerm E.A E.G E.F T a) +
    ∑ q ∈ edgeSlopes R, edgePsiDot E.A E.G E.F T q
  refine congrArg (fun x : KMuHatVar => common + x) (Finset.sum_congr rfl fun q hq => ?_)
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← hsimple q hq]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨_, hdmu, hcontact⟩ := hrootTerms q (hmain.symm ▸ hq) c hc
  rw [hdmu, hcontact]

/-- **After Theorem 5.4, the identity.** Let `(A, G, F)` be a pair and `P` a complex polynomial without
multiple factor with `P(0, 0) = 0`, with a factorization as in Theorem 5.4. The right side of the
identity of Theorem 5.4 (a) is that of Theorem 4.4 (b), term by term, over the same (finite) set of
nodes. -/
theorem theorem_5_4_squarefree_identity (hD : IsPair D.A D.G D.F) (hsq : Squarefree P)
    (h0 : MvPolynomial.constantCoeff P = 0) (Φ : Factorization P) :
    ∑ v ∈ Φ.tree, multNodeTerm D Φ v =
      ∑ v ∈ (proposition_4_5_b hsq).toFinset, nodeRadialTerm D P v +
        ∑ v ∈ (proposition_4_5_b hsq).toFinset, nodeContactTerm D P v := by
  have htree : Φ.tree = (proposition_4_5_b hsq).toFinset := by
    ext v
    rw [Φ.mem_tree, Set.Finite.mem_toFinset, theorem_5_4_squarefree_tree hsq Φ]
  rw [htree, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v hv =>
    (theorem_5_4_squarefree D hD hsq h0 Φ ((Set.Finite.mem_toFinset _).mp hv)).2.2

end NewtonTree.Section5
