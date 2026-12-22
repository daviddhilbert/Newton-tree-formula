import NewtonTreeSection4

/-! # Section 5: initial forms and products (Definition 5.1 (1), Lemma 5.3)

For a nonzero complex polynomial `R = ∑_{(i, j)} c_{ij} G^i F^j` (`R : MvPolynomial (Fin 2) ℂ`, an
exponent `m : Fin 2 →₀ ℕ` standing for `(i, j) = (m 0, m 1)`) and a slope `q = p/r` in lowest terms:

* `initialForm R q = R_q`, the sum of the terms of `R` whose weight `L_q(i, j) = ir + jp` is minimal
  (the terms on the face `newtonFace R q` of Section 3), for every slope `q`, not only the edge slopes;
  its base point `(i_R, j_R)` is `faceBase R q` and its polynomial `Q_R` is `edgePoly R q`, so that
  `R_q = G^{i_R} F^{j_R} Q_R(F^r/G^p)` with `Q_R(0) ≠ 0` (**Definition 5.1 (1)**:
  `definition_5_1_initialForm`, `definition_5_1_edgePoly_zero`);
* after Definition 5.1: `R_q` is the constant `R(0, 0)` when `R(0, 0) ≠ 0`
  (`definition_5_1_constant`), and `(i_R, j_R) ≠ (0, 0)` when `R(0, 0) = 0`
  (`definition_5_1_base_ne_zero`);
* **Lemma 5.3**: initial forms, base points and edge polynomials are multiplicative
  (`lemma_5_3_a_initialForm`, `lemma_5_3_a_faceBase`, `lemma_5_3_a`), and so are the shifts
  `k_0` and the transforms `R_1` of Lemma 4.2 (`lemma_5_3_b_shift`, `lemma_5_3_b`);
* along a path whose steps `(q, c)` all have `q > 0` and `c ≠ 0` (for instance a node of a Newton tree),
  the transform of a product is the product of the transforms (`nodePoly_mul`, `nodePoly_prod`,
  `nodePoly_pow`), and the transform of a nonzero polynomial is nonzero (`childPoly_ne_zero`,
  `nodePoly_ne_zero_of_steps`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section5

open Classical
open NewtonTree.Section3 NewtonTree.Section4

/-! ## Initial forms (Definition 5.1 (1)) -/

/-- **Definition 5.1 (1), the initial form of slope `q`.** The sum `R_q` of the terms
`c_{ij} G^i F^j` of `R` with `ir + jp` minimal (`q = p/r` in lowest terms): the terms on the face
`newtonFace R q`. -/
def initialForm (R : MvPolynomial (Fin 2) ℂ) (q : ℚ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ newtonFace R q, MvPolynomial.monomial m (R.coeff m)

/-- **Definition 5.1 (1), the presentation of the initial form.** For every `R` and every slope
`q = p/r`, `R_q = G^{i_R} F^{j_R} Q_R(F^r/G^p)`, with `(i_R, j_R) = faceBase R q` and
`Q_R = edgePoly R q`, as an identity of values in any field with a ring map from `ℂ` at points
`(a, b)` with `a ≠ 0`. -/
theorem definition_5_1_initialForm (R : MvPolynomial (Fin 2) ℂ) (q : ℚ)
    {K : Type*} [Field K] (φ : ℂ →+* K) (a b : K) (ha : a ≠ 0) :
    MvPolynomial.eval₂ φ ![a, b] (initialForm R q) =
      a ^ faceBase R q 0 * b ^ faceBase R q 1 *
        Polynomial.eval₂ φ (b ^ q.den / a ^ q.num.natAbs) (edgePoly R q) := by
  rw [initialForm, MvPolynomial.eval₂_sum, ← sum_newtonFace_eq R φ q a b ha]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two]
  rfl

/-- **Definition 5.1 (1), `Q_R(0) ≠ 0`.** For a nonzero `R`, the polynomial `Q_R` of the initial form
of slope `q` does not vanish at `0`. -/
theorem definition_5_1_edgePoly_zero {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (q : ℚ) :
    (edgePoly R q).eval 0 ≠ 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, edgePoly_coeff_zero]
  exact MvPolynomial.mem_support_iff.mp (newtonFace_subset R q (faceBase_mem R hR q))

/-- **After Definition 5.1.** If `R(0, 0) ≠ 0`, the initial form of every slope `q > 0` is the
constant `R(0, 0)`. -/
theorem definition_5_1_constant {R : MvPolynomial (Fin 2) ℂ}
    (h0 : MvPolynomial.constantCoeff R ≠ 0) {q : ℚ} (hq : 0 < q) :
    initialForm R q = MvPolynomial.C (MvPolynomial.constantCoeff R) := by
  have hmem : (0 : Fin 2 →₀ ℕ) ∈ R.support := MvPolynomial.mem_support_iff.mpr h0
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hface : newtonFace R q = {0} := by
    ext m
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      have hweight := slopeWeight_le_of_mem_newtonFace R hm hmem
      simp only [slopeWeight, Finsupp.zero_apply, mul_zero, add_zero, Nat.le_zero,
        Nat.add_eq_zero_iff, mul_eq_zero, q.pos.ne', hp.ne', false_or] at hweight
      ext i
      fin_cases i
      · exact hweight.1
      · exact hweight.2
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨hmem, fun n _ => by simp [slopeWeight]⟩
  simp only [initialForm, hface, Finset.sum_singleton, MvPolynomial.C_apply,
    MvPolynomial.constantCoeff_eq]

/-- **After Definition 5.1.** If `R ≠ 0` and `R(0, 0) = 0`, the base point `(i_R, j_R)` of the
initial form of every slope is not `(0, 0)`. -/
theorem definition_5_1_base_ne_zero {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0)
    (h0 : MvPolynomial.constantCoeff R = 0) (q : ℚ) : faceBase R q ≠ 0 := by
  intro hbase
  have hmem := newtonFace_subset R q (faceBase_mem R hR q)
  rw [hbase, MvPolynomial.mem_support_iff] at hmem
  exact hmem h0

/-! ## Lemma 5.3 -/

private def weightPart {Γ : Type*} [DecidableEq Γ] (R : MvPolynomial (Fin 2) ℂ)
    (w : (Fin 2 →₀ ℕ) → Γ) (k : Γ) : MvPolynomial (Fin 2) ℂ :=
  ∑ m ∈ R.support.filter (fun m => w m = k), MvPolynomial.monomial m (R.coeff m)

private theorem coeff_weightPart {Γ : Type*} [DecidableEq Γ] (R : MvPolynomial (Fin 2) ℂ)
    (w : (Fin 2 →₀ ℕ) → Γ) (k : Γ) (m : Fin 2 →₀ ℕ) :
    (weightPart R w k).coeff m = if w m = k then R.coeff m else 0 := by
  rw [weightPart, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_filter]
  by_cases hm : m ∈ R.support
  · simp [hm]
  · simp [hm, MvPolynomial.notMem_support_iff.mp hm]

private theorem mem_support_weightPart {Γ : Type*} [DecidableEq Γ] {R : MvPolynomial (Fin 2) ℂ}
    {w : (Fin 2 →₀ ℕ) → Γ} {k : Γ} {m : Fin 2 →₀ ℕ} :
    m ∈ (weightPart R w k).support ↔ m ∈ R.support ∧ w m = k := by
  by_cases h : w m = k <;> simp [coeff_weightPart, h]

private theorem exists_add_of_mem_support_mul {R S : MvPolynomial (Fin 2) ℂ}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (R * S).support) :
    ∃ a ∈ R.support, ∃ b ∈ S.support, a + b = m :=
  Finset.mem_add.mp (MvPolynomial.support_mul R S hm)

private theorem weight_le_of_mem_support_mul {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {R S : MvPolynomial (Fin 2) ℂ} (w : (Fin 2 →₀ ℕ) →+ Γ)
    {k l : Γ} (hR : ∀ a ∈ R.support, k ≤ w a) (hS : ∀ b ∈ S.support, l ≤ w b)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (R * S).support) : k + l ≤ w m := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul hm
  rw [map_add]
  exact add_le_add (hR a ha) (hS b hb)

/-- At the sum of lower bounds, only terms of the two specified weights can contribute. -/
private theorem weightPart_mul {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {R S : MvPolynomial (Fin 2) ℂ} (w : (Fin 2 →₀ ℕ) →+ Γ)
    {k l : Γ} (hR : ∀ a ∈ R.support, k ≤ w a) (hS : ∀ b ∈ S.support, l ≤ w b) :
    weightPart (R * S) w (k + l) = weightPart R w k * weightPart S w l := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_weightPart]
  by_cases hm : w m = k + l
  · rw [ite_eq_left hm, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [coeff_weightPart, coeff_weightPart]
    by_cases h₁ : x.1 ∈ R.support
    · by_cases h₂ : x.2 ∈ S.support
      · have hw : w x.1 + w x.2 = k + l := by
          rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hx, hm]
        have hw₁ : w x.1 = k := le_antisymm
          (le_of_add_le_add_right (calc
            w x.1 + l ≤ w x.1 + w x.2 := add_le_add_right (hS _ h₂) _
            _ = k + l := hw)) (hR _ h₁)
        have hw₂ : w x.2 = l := by rw [hw₁] at hw; exact add_left_cancel hw
        simp [hw₁, hw₂]
      · simp [MvPolynomial.notMem_support_iff.mp h₂]
    · simp [MvPolynomial.notMem_support_iff.mp h₁]
  · rw [ite_eq_right hm, eq_comm]
    apply MvPolynomial.notMem_support_iff.mp
    intro h
    obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul h
    exact hm (by rw [map_add, (mem_support_weightPart.mp ha).2, (mem_support_weightPart.mp hb).2])

/-- If each lower bound is attained, their sum is attained in the support of the product. -/
private theorem weightPart_mul_attains {Γ : Type*} [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] {R S : MvPolynomial (Fin 2) ℂ} (w : (Fin 2 →₀ ℕ) →+ Γ)
    {k l : Γ} (hR : ∀ a ∈ R.support, k ≤ w a) (hS : ∀ b ∈ S.support, l ≤ w b)
    (hk : ∃ a ∈ R.support, w a = k) (hl : ∃ b ∈ S.support, w b = l) :
    ∃ m ∈ (R * S).support, w m = k + l := by
  obtain ⟨a, ha, hwa⟩ := hk
  obtain ⟨b, hb, hwb⟩ := hl
  have hA : weightPart R w k ≠ 0 :=
    MvPolynomial.support_nonempty.mp ⟨a, mem_support_weightPart.mpr ⟨ha, hwa⟩⟩
  have hB : weightPart S w l ≠ 0 :=
    MvPolynomial.support_nonempty.mp ⟨b, mem_support_weightPart.mpr ⟨hb, hwb⟩⟩
  have hAB : weightPart (R * S) w (k + l) ≠ 0 := by
    rw [weightPart_mul w hR hS]
    exact mul_ne_zero hA hB
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hAB
  exact ⟨m, mem_support_weightPart.mp hm⟩

private def slopeWeightAdd (q : ℚ) : (Fin 2 →₀ ℕ) →+ ℕ where
  toFun := slopeWeight q
  map_zero' := by simp [slopeWeight]
  map_add' a b := by simp only [slopeWeight, Finsupp.add_apply]; ring

private theorem newtonFace_eq_filter_weight {R : MvPolynomial (Fin 2) ℂ} {q : ℚ}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace R q) :
    newtonFace R q = R.support.filter (fun a => slopeWeight q a = slopeWeight q m) := by
  ext a
  rw [Finset.mem_filter]
  constructor
  · intro ha
    have haS := newtonFace_subset R q ha
    exact ⟨haS, le_antisymm (slopeWeight_le_of_mem_newtonFace R ha (newtonFace_subset R q hm))
      (slopeWeight_le_of_mem_newtonFace R hm haS)⟩
  · rintro ⟨ha, h⟩
    exact Finset.mem_filter.mpr ⟨ha, fun b hb => h ▸ slopeWeight_le_of_mem_newtonFace R hm hb⟩

private theorem initialForm_eq_weightPart {R : MvPolynomial (Fin 2) ℂ} {q : ℚ}
    {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace R q) :
    initialForm R q = weightPart R (slopeWeightAdd q) (slopeWeight q m) := by
  rw [initialForm, newtonFace_eq_filter_weight hm]
  rfl

private theorem support_initialForm {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (q : ℚ) :
    (initialForm R q).support = newtonFace R q := by
  have hm := faceBase_mem R hR q
  rw [initialForm_eq_weightPart hm, newtonFace_eq_filter_weight hm]
  ext a
  rw [mem_support_weightPart, Finset.mem_filter]
  rfl

/-- **Lemma 5.3 (a), initial forms.** For nonzero `R`, `R'` and a slope `q > 0`,
`(R R')_q = R_q R'_q`. -/
theorem lemma_5_3_a_initialForm {R R' : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    {q : ℚ} (hq : 0 < q) :
    initialForm (R * R') q = initialForm R q * initialForm R' q := by
  have _ := hq
  have ha := faceBase_mem R hR q
  have hb := faceBase_mem R' hR' q
  let w := slopeWeightAdd q
  have h₁ (m : Fin 2 →₀ ℕ) (hm : m ∈ R.support) : slopeWeight q (faceBase R q) ≤ w m :=
    slopeWeight_le_of_mem_newtonFace R ha hm
  have h₂ (m : Fin 2 →₀ ℕ) (hm : m ∈ R'.support) : slopeWeight q (faceBase R' q) ≤ w m :=
    slopeWeight_le_of_mem_newtonFace R' hb hm
  obtain ⟨m, hm, hw⟩ := weightPart_mul_attains w h₁ h₂
    ⟨_, newtonFace_subset R q ha, rfl⟩ ⟨_, newtonFace_subset R' q hb, rfl⟩
  have hmF : m ∈ newtonFace (R * R') q := by
    refine Finset.mem_filter.mpr ⟨hm, fun n hn => ?_⟩
    exact hw.le.trans (weight_le_of_mem_support_mul w h₁ h₂ hn)
  rw [initialForm_eq_weightPart hmF, initialForm_eq_weightPart ha, initialForm_eq_weightPart hb]
  change weightPart (R * R') w (w m) = _
  rw [hw]
  exact weightPart_mul w h₁ h₂

/-- **Lemma 5.3 (a), base points.** For nonzero `R`, `R'` and a slope `q > 0`, the base point of the
initial form of `R R'` is the sum of those of `R` and `R'`: `(i_{RR'}, j_{RR'}) = (i_R + i_{R'},
j_R + j_{R'})`. -/
theorem lemma_5_3_a_faceBase {R R' : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    {q : ℚ} (hq : 0 < q) :
    faceBase (R * R') q = faceBase R q + faceBase R' q := by
  let w : (Fin 2 →₀ ℕ) →+ ℕ :=
    { toFun := fun m => m 1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hS : (initialForm R q * initialForm R' q).support = newtonFace (R * R') q := by
    rw [← lemma_5_3_a_initialForm hR hR' hq, support_initialForm (mul_ne_zero hR hR')]
  have h₁ (a : Fin 2 →₀ ℕ) (ha : a ∈ (initialForm R q).support) : w (faceBase R q) ≤ w a :=
    faceBase_le R (support_initialForm hR q ▸ ha)
  have h₂ (b : Fin 2 →₀ ℕ) (hb : b ∈ (initialForm R' q).support) : w (faceBase R' q) ≤ w b :=
    faceBase_le R' (support_initialForm hR' q ▸ hb)
  obtain ⟨m, hm, hw⟩ := weightPart_mul_attains w h₁ h₂
    ⟨_, (support_initialForm hR q).symm ▸ faceBase_mem R hR q, rfl⟩
    ⟨_, (support_initialForm hR' q).symm ▸ faceBase_mem R' hR' q, rfl⟩
  have hmF := hS ▸ hm
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_mem_support_mul hm
  change (a + b) 1 = faceBase R q 1 + faceBase R' q 1 at hw
  rw [Finsupp.add_apply] at hw
  have hla := h₁ a ha
  have hlb := h₂ b hb
  change faceBase R q 1 ≤ a 1 at hla
  change faceBase R' q 1 ≤ b 1 at hlb
  have hae := eq_of_mem_newtonFace R (support_initialForm hR q ▸ ha) (faceBase_mem R hR q)
    (by omega)
  have hbe := eq_of_mem_newtonFace R' (support_initialForm hR' q ▸ hb) (faceBase_mem R' hR' q)
    (by omega)
  rw [← hae, ← hbe]
  apply eq_of_mem_newtonFace (R * R') (faceBase_mem _ (mul_ne_zero hR hR') q) hmF
  apply le_antisymm (faceBase_le _ hmF)
  have hbase : faceBase (R * R') q ∈ (initialForm R q * initialForm R' q).support :=
    hS.symm ▸ faceBase_mem _ (mul_ne_zero hR hR') q
  have hmin := weight_le_of_mem_support_mul w h₁ h₂ hbase
  change faceBase R q 1 + faceBase R' q 1 ≤ faceBase (R * R') q 1 at hmin
  rw [Finsupp.add_apply, hw]
  exact hmin

/-- **Lemma 5.3 (a).** For nonzero `R`, `R'` and a slope `q > 0`, `Q_{RR'} = Q_R Q_{R'}`. -/
theorem lemma_5_3_a {R R' : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    {q : ℚ} (hq : 0 < q) :
    edgePoly (R * R') q = edgePoly R q * edgePoly R' q := by
  have heval (T : MvPolynomial (Fin 2) ℂ) (b : ℂ) :
      MvPolynomial.eval₂ (RingHom.id ℂ) ![1, b] (initialForm T q) =
        b ^ faceBase T q 1 * (edgePoly T q).eval (b ^ q.den) := by
    simpa only [one_pow, one_mul, div_one, Polynomial.eval₂_id] using
      definition_5_1_initialForm T q (RingHom.id ℂ) 1 b one_ne_zero
  apply Polynomial.expand_injective q.pos
  apply mul_left_cancel₀ (pow_ne_zero (faceBase (R * R') q 1) (Polynomial.X_ne_zero (R := ℂ)))
  apply Polynomial.funext
  intro b
  have h := congrArg (MvPolynomial.eval₂ (RingHom.id ℂ) ![1, b])
    (lemma_5_3_a_initialForm hR hR' hq)
  rw [MvPolynomial.eval₂_mul, heval, heval, heval, lemma_5_3_a_faceBase hR hR' hq,
    Finsupp.add_apply, pow_add] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.expand_eq_comp_X_pow, Polynomial.eval_comp]
  rw [lemma_5_3_a_faceBase hR hR' hq, Finsupp.add_apply, pow_add, h]
  ac_rfl

private def uExpAdd (q : ℚ) : (Fin 2 →₀ ℕ) →+ ℤ where
  toFun := uExp q
  map_zero' := by simp [uExp]
  map_add' a b := by simp only [uExp, Finsupp.add_apply, Int.natCast_add]; ring

private theorem childShift_attained {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (q : ℚ) :
    ∃ m ∈ R.support, uExp q m = childShift R q := by
  obtain ⟨m, hm, hmin⟩ := R.support.exists_min_image (uExp q) (MvPolynomial.support_nonempty.mpr hR)
  refine ⟨m, hm, le_antisymm ?_ (childShift_le R hm)⟩
  rw [childShift, dite_eq_left (MvPolynomial.support_nonempty.mpr hR)]
  exact Finset.le_inf' _ _ hmin

/-- **Lemma 5.3 (b), the shifts.** For nonzero `R`, `R'` and a slope `q > 0`,
`k_0(RR') = k_0(R) + k_0(R')`. -/
theorem lemma_5_3_b_shift {R R' : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    {q : ℚ} (hq : 0 < q) :
    childShift (R * R') q = childShift R q + childShift R' q := by
  have _ := hq
  let w := uExpAdd q
  have h₁ (m : Fin 2 →₀ ℕ) (hm : m ∈ R.support) : childShift R q ≤ w m := childShift_le R hm
  have h₂ (m : Fin 2 →₀ ℕ) (hm : m ∈ R'.support) : childShift R' q ≤ w m := childShift_le R' hm
  obtain ⟨a, ha, hwa⟩ := weightPart_mul_attains w h₁ h₂
    (childShift_attained hR q) (childShift_attained hR' q)
  obtain ⟨m, hm, hwm⟩ := childShift_attained (mul_ne_zero hR hR') q
  apply le_antisymm ((childShift_le (R * R') ha).trans_eq hwa)
  exact (weight_le_of_mem_support_mul w h₁ h₂ hm).trans_eq hwm

/-- **Lemma 5.3 (b).** For nonzero `R`, `R'`, a slope `q > 0` and `c ∈ ℂ^×`, the transform of
Lemma 4.2 is multiplicative: `(RR')_1 = R_1 R'_1`. -/
theorem lemma_5_3_b {R R' : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) :
    childPoly (R * R') q c = childPoly R q c * childPoly R' q c := by
  let A := MvPolynomial (Fin 2) ℂ
  let K := FractionRing A
  let ι : A →+* K := algebraMap A K
  let φ : ℂ →+* K := ι.comp MvPolynomial.C
  let u : K := ι (MvPolynomial.C c + MvPolynomial.X 0)
  let w : K := ι (MvPolynomial.X 1)
  have hι : Function.Injective ι := IsFractionRing.injective A K
  have hu : u ≠ 0 := by
    intro h
    have h' : (MvPolynomial.C c + MvPolynomial.X 0 : A) = 0 := hι (h.trans ι.map_zero.symm)
    apply hc
    simpa only [map_add, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, add_zero,
      map_zero] using congrArg (MvPolynomial.constantCoeff : A →+* ℂ) h'
  have hw : w ≠ 0 := fun h => MvPolynomial.X_ne_zero (1 : Fin 2) (hι (h.trans ι.map_zero.symm))
  have hu_sub : u - φ c = ι (MvPolynomial.X 0) := by simp [u, φ]
  have heval : MvPolynomial.eval₂Hom φ ![u - φ c, w] = ι := by
    apply MvPolynomial.ringHom_ext
    · intro z
      simp [φ]
    · intro i
      fin_cases i <;> simp [hu_sub, w]
  have hsub (S : A) :
      MvPolynomial.eval₂ φ ![w ^ q.den * u ^ (-slopeB q), w ^ q.num.natAbs * u ^ slopeA q] S =
        (u / φ c) ^ childShift S q * ι (childPoly S q c) := by
    have h := childPoly_eval S φ q hc hu hw
    change _ = _ * MvPolynomial.eval₂Hom φ ![u - φ c, w] _ at h
    rwa [heval] at h
  have hscale : u / φ c ≠ 0 := div_ne_zero hu ((map_ne_zero φ).mpr hc)
  have h := hsub (R * R')
  rw [MvPolynomial.eval₂_mul, hsub R, hsub R', mul_mul_mul_comm, ← zpow_add₀ hscale,
    lemma_5_3_b_shift hR hR' hq] at h
  apply hι
  rw [map_mul]
  exact mul_left_cancel₀ (zpow_ne_zero _ hscale) h.symm

/-! ## Transforms along paths -/

/-- The slope weight and the exponent of `U` determine the original exponent by Bezout's identity. -/
private theorem slopeWeight_uExp_injective {q : ℚ} (hq : 0 < q) :
    Function.Injective (fun m : Fin 2 →₀ ℕ => (slopeWeight q m, uExp q m)) := by
  intro m n h
  have hw : (slopeWeight q m : ℤ) = (slopeWeight q n : ℤ) :=
    congrArg (fun x : ℕ × ℤ => (x.1 : ℤ)) h
  have hu : uExp q m = uExp q n := congrArg Prod.snd h
  simp only [slopeWeight, Nat.cast_add, Nat.cast_mul] at hw
  unfold uExp at hu
  have hb := (slope_bezout hq).1
  have h0 : (m 0 : ℤ) = (n 0 : ℤ) := by
    linear_combination (slopeA q : ℤ) * hw - (q.num.natAbs : ℤ) * hu -
      ((m 0 : ℤ) - n 0) * hb
  have h1 : (m 1 : ℤ) = (n 1 : ℤ) := by
    linear_combination slopeB q * hw + (q.den : ℤ) * hu - ((m 1 : ℤ) - n 1) * hb
  ext i
  fin_cases i
  · exact_mod_cast h0
  · exact_mod_cast h1

/-- The transform `R_1` of a nonzero polynomial, for a slope `q > 0` and `c ≠ 0`, is nonzero. -/
theorem childPoly_ne_zero {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) {q : ℚ} (hq : 0 < q)
    {c : ℂ} (hc : c ≠ 0) : childPoly R q c ≠ 0 := by
  let A := MvPolynomial (Fin 2) ℂ
  let ev : A →+* A := MvPolynomial.eval₂Hom MvPolynomial.C ![MvPolynomial.X 0 - MvPolynomial.C c,
    MvPolynomial.X 1]
  have hevC (a : ℂ) : ev (MvPolynomial.C a) = MvPolynomial.C a := MvPolynomial.eval₂Hom_C _ _ _
  have hevX (i : Fin 2) : ev (MvPolynomial.X i) =
      ![MvPolynomial.X 0 - MvPolynomial.C c, MvPolynomial.X 1] i := MvPolynomial.eval₂Hom_X' _ _ _
  have hev_translate : ev (MvPolynomial.C c + MvPolynomial.X 0) = MvPolynomial.X 0 := by
    rw [map_add, hevC, hevX, Matrix.cons_val_zero]
    abel
  let d (m : Fin 2 →₀ ℕ) := expPt (uExp q m - childShift R q).toNat (slopeWeight q m)
  have hd {m n : Fin 2 →₀ ℕ} (hm : m ∈ R.support) (hn : n ∈ R.support) (h : d m = d n) : m = n := by
    have hw : slopeWeight q m = slopeWeight q n := by
      simpa only [d, expPt_one] using congrArg (fun t : Fin 2 →₀ ℕ => t 1) h
    have hu : (((uExp q m - childShift R q).toNat : ℕ) : ℤ) =
        (((uExp q n - childShift R q).toNat : ℕ) : ℤ) :=
      congrArg (fun t : Fin 2 →₀ ℕ => (t 0 : ℤ)) h
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr (childShift_le R hm)),
      Int.toNat_of_nonneg (sub_nonneg.mpr (childShift_le R hn))] at hu
    have heq : uExp q m = uExp q n := by omega
    exact slopeWeight_uExp_injective hq (Prod.ext hw heq)
  have hev : ev (childPoly R q c) = MvPolynomial.C (c ^ childShift R q) *
      ∑ m ∈ R.support, MvPolynomial.monomial (d m) (R.coeff m) := by
    rw [childPoly, map_mul, map_sum, hevC]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp only [map_mul, map_pow, hevC, hev_translate, hevX, Matrix.cons_val_one, d, expPt_zero,
      expPt_one]
    ac_rfl
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hR
  intro h
  rw [h, map_zero] at hev
  have hc' : (MvPolynomial.C (c ^ childShift R q) : A) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (zpow_ne_zero _ hc)
  have hz := (mul_eq_zero.mp hev.symm).resolve_left hc'
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (R := ℂ) (d m)) hz
  rw [map_zero] at hcoeff
  change (∑ n ∈ R.support, MvPolynomial.monomial (d n) (R.coeff n)).coeff (d m) = 0 at hcoeff
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem m hm] at hcoeff
  · exact MvPolynomial.mem_support_iff.mp hm (by simpa using hcoeff)
  · intro n hn hne
    have hdne : d n ≠ d m := fun heq => hne (hd hn hm heq)
    simp [hdne]

/-- Along a path whose steps `(q, c)` all have `q > 0` and `c ≠ 0`, the transform of a nonzero
polynomial is nonzero. -/
theorem nodePoly_ne_zero_of_steps {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) {v : List (ℚ × ℂ)}
    (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) : nodePoly R v ≠ 0 := by
  induction v with
  | nil => exact hR
  | cons s v ih =>
    have htail := fun t ht => hv t (List.mem_cons_of_mem s ht)
    obtain ⟨hq, hc⟩ := hv s (List.mem_cons_self)
    exact childPoly_ne_zero (ih htail) hq hc

/-- **After Lemma 5.3.** Along a path whose steps `(q, c)` all have `q > 0` and `c ≠ 0`, the transform
of a product of two nonzero polynomials is the product of their transforms. -/
theorem nodePoly_mul {R R' : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (hR' : R' ≠ 0)
    {v : List (ℚ × ℂ)} (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) :
    nodePoly (R * R') v = nodePoly R v * nodePoly R' v := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    have htail := fun t ht => hv t (List.mem_cons_of_mem s ht)
    obtain ⟨hq, hc⟩ := hv s (List.mem_cons_self)
    simp only [nodePoly, ih htail]
    exact lemma_5_3_b (nodePoly_ne_zero_of_steps hR htail)
      (nodePoly_ne_zero_of_steps hR' htail) hq hc

private theorem childPoly_one (q : ℚ) (c : ℂ) :
    childPoly (1 : MvPolynomial (Fin 2) ℂ) q c = 1 := by
  simp [childPoly, childShift, uExp, slopeWeight]

private theorem nodePoly_one (v : List (ℚ × ℂ)) :
    nodePoly (1 : MvPolynomial (Fin 2) ℂ) v = 1 := by
  induction v with
  | nil => rfl
  | cons s v ih => simp only [nodePoly, ih, childPoly_one]

/-- **After Lemma 5.3.** Along a path whose steps `(q, c)` all have `q > 0` and `c ≠ 0`, the transform
of a finite product of nonzero polynomials is the product of their transforms. -/
theorem nodePoly_prod {ι : Type*} (s : Finset ι) (R : ι → MvPolynomial (Fin 2) ℂ)
    (hR : ∀ l ∈ s, R l ≠ 0) {v : List (ℚ × ℂ)} (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) :
    nodePoly (∏ l ∈ s, R l) v = ∏ l ∈ s, nodePoly (R l) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using nodePoly_one v
  | insert a s ha ih =>
    have htail := fun l hl => hR l (Finset.mem_insert_of_mem hl)
    have hprod : (∏ l ∈ s, R l) ≠ 0 := Finset.prod_ne_zero_iff.mpr htail
    simp only [Finset.prod_insert ha]
    rw [nodePoly_mul (hR a (Finset.mem_insert_self a s)) hprod hv, ih htail]

/-- **After Lemma 5.3.** Along a path whose steps `(q, c)` all have `q > 0` and `c ≠ 0`, the transform
of a power of a nonzero polynomial is the power of its transform. -/
theorem nodePoly_pow {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (k : ℕ)
    {v : List (ℚ × ℂ)} (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) :
    nodePoly (R ^ k) v = nodePoly R v ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using nodePoly_one v
  | succ k ih => rw [pow_succ, pow_succ, nodePoly_mul (pow_ne_zero k hR) hR hv, ih]

end NewtonTree.Section5
