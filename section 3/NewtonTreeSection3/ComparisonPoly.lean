import NewtonTreeSection3.Decomposition
import NewtonTreeSection3.Vertex
import AllExponentSection8
import AllExponentSection9

/-! # Section 3: comparison with [TS] Proposition 9.1 (Corollary 3.5 (b))

For a pair `(A, G, F)` and `P = G^N + P_1(F)` (`sumPolyPoly N P₁`), with `P_1` a complex polynomial
of least exponent `M ≥ 1` and lowest coefficient `c_2` (as in [TS] Proposition 9.1), `q = N/M` and
`d = gcd(N, M)`:

* `newton_sumPolyPoly`: the Newton data of `P` (one edge of slope `q`, `Q_1 = 1 + c_2 Y^d`);
* **Corollary 3.5 (b)** (`corollary_3_5_b`): the terms of Theorem 3.2 are those of [TS]
  Proposition 9.1 (a): the tails `T_0 = T_g`, `T_1 = T_f`, `Ψ̇_1 − Ψ̈_1 = −Ψ(B^{c_2}_{N,M})`,
  `C_1(c) = C_{q,P_1}(c; N)` and `K_1 = K_{q,P_1}` ([TS] `angularInputBc`, `contactClassP`,
  `contactTermP`). -/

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

/-- The polynomial `G^N + P_1(F)`, for a polynomial `P_1` in one variable. -/
def sumPolyPoly (N : ℕ) (P₁ : Polynomial ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ N + Polynomial.toMvPolynomial 1 P₁

/-! ## Helpers for the Newton data of `G^N + P_1(F)` -/

private theorem exp_ext {m₁ m₂ : Fin 2 →₀ ℕ} (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) :
    m₁ = m₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem single_zero_eq_expPt (k : ℕ) :
    Finsupp.single (0 : Fin 2) k = expPt k 0 := by
  apply exp_ext <;> simp

private theorem single_one_eq_expPt (k : ℕ) :
    Finsupp.single (1 : Fin 2) k = expPt 0 k := by
  apply exp_ext <;> simp

private theorem coeff_toMvPolynomial_one (P₁ : Polynomial ℂ) (m : Fin 2 →₀ ℕ) :
    (Polynomial.toMvPolynomial (1 : Fin 2) P₁).coeff m =
      if m 0 = 0 then P₁.coeff (m 1) else 0 := by
  induction P₁ using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial k c =>
    have hmon : Polynomial.toMvPolynomial (1 : Fin 2) (Polynomial.monomial k c) =
        MvPolynomial.monomial (expPt 0 k) c := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toMvPolynomial_C,
        Polynomial.toMvPolynomial_X, MvPolynomial.X_pow_eq_monomial, single_one_eq_expPt,
        MvPolynomial.C_mul_monomial, mul_one]
    rw [hmon, MvPolynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases hm0 : m 0 = 0
    · simp only [hm0, ↓reduceIte]
      by_cases hk : k = m 1
      · have hmeq : expPt 0 k = m := exp_ext hm0.symm hk
        rw [hmeq, hk]
        simp
      · have hmne : expPt 0 k ≠ m := fun h => hk (by rw [← h, expPt_one])
        simp [hk, hmne]
    · have hmne : expPt 0 k ≠ m := fun h => hm0 (by rw [← h, expPt_zero])
      simp [hm0, hmne]

private theorem coeff_sumPolyPoly (N : ℕ) (P₁ : Polynomial ℂ) (m : Fin 2 →₀ ℕ) :
    (sumPolyPoly N P₁).coeff m =
      (if expPt N 0 = m then (1 : ℂ) else 0) + (if m 0 = 0 then P₁.coeff (m 1) else 0) := by
  rw [sumPolyPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.X_pow_eq_monomial,
    single_zero_eq_expPt, MvPolynomial.coeff_monomial, coeff_toMvPolynomial_one]

private theorem mem_support_sumPolyPoly_iff (N : ℕ+) (P₁ : Polynomial ℂ) (m : Fin 2 →₀ ℕ) :
    m ∈ (sumPolyPoly N P₁).support ↔
      m = expPt N 0 ∨ (m 0 = 0 ∧ m 1 ∈ P₁.support) := by
  rw [MvPolynomial.mem_support_iff, Polynomial.mem_support_iff, coeff_sumPolyPoly]
  by_cases h0 : m = expPt N 0
  · subst h0
    simp [N.ne_zero]
  · have hne : expPt (N : ℕ) 0 ≠ m := Ne.symm h0
    simp only [h0, hne, ↓reduceIte, zero_add, false_or]
    by_cases hm0 : m 0 = 0
    · simp [hm0]
    · simp [hm0]

private theorem slopeWeight_expPt_zero_right (q : ℚ) (k : ℕ) :
    slopeWeight q (expPt k 0) = q.den * k := by
  simp [slopeWeight]

private theorem slopeWeight_expPt_zero_left (q : ℚ) (k : ℕ) :
    slopeWeight q (expPt 0 k) = q.num.natAbs * k := by
  simp [slopeWeight]

private theorem slopeWeight_eq_iff_div (N M : ℕ+) {q : ℚ} (hq : 0 ≤ q) :
    slopeWeight q (expPt N 0) = slopeWeight q (expPt 0 M) ↔ q = (N : ℚ) / M := by
  rw [slopeWeight_expPt_zero_right, slopeWeight_expPt_zero_left]
  have hnum : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    have h : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
    rw [← Int.cast_natCast, h]
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hM_ne : ((M : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr M.ne_zero
  rw [← Nat.cast_inj (R := ℚ)]
  push_cast
  rw [hnum]
  conv_rhs => rw [← Rat.num_div_den q]
  rw [div_eq_div_iff hden_ne hM_ne, mul_comm (q.den : ℚ), eq_comm]

/-- **The Newton data of `G^N + P_1(F)`.** If `P_1` has least exponent `M ≥ 1` and lowest coefficient
`c_2`, then `G^N + P_1(F)` has the single edge of slope `q_1 = N/M` from `V_0 = (N, 0)` to
`V_1 = (0, M)`, with the edge polynomial `Q_1 = 1 + c_2 Y^d`, `d = gcd(N, M)`; the higher powers of
`F` lie above it. -/
theorem newton_sumPolyPoly (N M : ℕ+) {P₁ : Polynomial ℂ} (hM : P₁.natTrailingDegree = M) :
    edgeSlopes (sumPolyPoly N P₁) = {(N : ℚ) / M} ∧
      faceBase (sumPolyPoly N P₁) ((N : ℚ) / M) = expPt N 0 ∧
      faceBase (sumPolyPoly N P₁) 0 = expPt 0 M ∧
      edgePoly (sumPolyPoly N P₁) ((N : ℚ) / M) =
        1 + Polynomial.C P₁.trailingCoeff * Polynomial.X ^ Nat.gcd N M := by
  set Q := sumPolyPoly (N : ℕ) P₁
  set m₀ : Fin 2 →₀ ℕ := expPt (N : ℕ) 0
  set m₁ : Fin 2 →₀ ℕ := expPt 0 (M : ℕ)
  set q₀ : ℚ := (N : ℚ) / (M : ℚ)
  have hc₂ : P₁.trailingCoeff ≠ 0 := AllExponent.Section9.trailingCoeff_ne_zero hM
  have hM_supp : (M : ℕ) ∈ P₁.support := by
    rw [Polynomial.mem_support_iff, ← hM]
    exact hc₂
  have hM_le : ∀ k ∈ P₁.support, (M : ℕ) ≤ k := by
    intro k hk
    rw [← hM]
    exact Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hk)
  have hm_ne : m₀ ≠ m₁ := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp only [m₀, m₁, expPt_zero] at h0
    exact N.ne_zero h0
  have hm₀S : m₀ ∈ Q.support := (mem_support_sumPolyPoly_iff N P₁ m₀).mpr (Or.inl rfl)
  have hm₁S : m₁ ∈ Q.support := (mem_support_sumPolyPoly_iff N P₁ m₁).mpr (Or.inr ⟨rfl, hM_supp⟩)
  have hQ_ne : Q ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, hm₀S⟩
  have hq₀_pos : 0 < q₀ := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hface_sub_pair : ∀ {q : ℚ}, 0 < q → newtonFace Q q ⊆ {m₀, m₁} := by
    intro q hq m hm
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases (mem_support_sumPolyPoly_iff N P₁ m).mp (newtonFace_subset Q q hm) with rfl | ⟨hm0, hm1⟩
    · exact Or.inl rfl
    · right
      have hm_eq : m = expPt 0 (m 1) := exp_ext hm0 rfl
      have hle : slopeWeight q m ≤ slopeWeight q m₁ :=
        slopeWeight_le_of_mem_newtonFace Q hm hm₁S
      rw [hm_eq, slopeWeight_expPt_zero_left, slopeWeight_expPt_zero_left] at hle
      have hp_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
      have h1_le : m 1 ≤ M := Nat.le_of_mul_le_mul_left hle hp_pos
      have h1_eq : m 1 = M := le_antisymm h1_le (hM_le (m 1) hm1)
      exact exp_ext hm0 h1_eq
  have hwt_q₀ : slopeWeight q₀ m₀ = slopeWeight q₀ m₁ :=
    (slopeWeight_eq_iff_div N M hq₀_pos.le).mpr rfl
  have hface_q₀ : newtonFace Q q₀ = {m₀, m₁} := by
    apply Finset.Subset.antisymm (hface_sub_pair hq₀_pos)
    intro m hm
    have hmin_m₁ : ∀ m' ∈ Q.support, slopeWeight q₀ m₁ ≤ slopeWeight q₀ m' := by
      intro m' hm'
      rcases (mem_support_sumPolyPoly_iff N P₁ m').mp hm' with rfl | ⟨hm'0, hm'1⟩
      · exact hwt_q₀.ge
      · have hm'_eq : m' = expPt 0 (m' 1) := exp_ext hm'0 rfl
        rw [hm'_eq, slopeWeight_expPt_zero_left, slopeWeight_expPt_zero_left]
        exact Nat.mul_le_mul_left _ (hM_le (m' 1) hm'1)
    rw [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨hm₀S, fun m' hm' => hwt_q₀.le.trans (hmin_m₁ m' hm')⟩
    · exact Finset.mem_filter.mpr ⟨hm₁S, hmin_m₁⟩
  have hedges : edgeSlopes Q = {q₀} := by
    ext q
    rw [mem_edgeSlopes, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hcard⟩
      have hsub := hface_sub_pair hq
      have hm₀F : m₀ ∈ newtonFace Q q := by
        by_contra hnot
        have hsub1 : newtonFace Q q ⊆ {m₁} := fun x hx => by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | h1
          · exact absurd hx hnot
          · exact h1
        have hle := Finset.card_le_card hsub1
        simp only [Finset.card_singleton] at hle
        omega
      have hm₁F : m₁ ∈ newtonFace Q q := by
        by_contra hnot
        have hsub0 : newtonFace Q q ⊆ {m₀} := fun x hx => by
          rcases Finset.mem_insert.mp (hsub hx) with rfl | h1
          · exact Finset.mem_singleton_self _
          · exact absurd (Finset.mem_singleton.mp h1 ▸ hx) hnot
        have hle := Finset.card_le_card hsub0
        simp only [Finset.card_singleton] at hle
        omega
      have hweq : slopeWeight q m₀ = slopeWeight q m₁ :=
        le_antisymm
          (slopeWeight_le_of_mem_newtonFace Q hm₀F hm₁S)
          (slopeWeight_le_of_mem_newtonFace Q hm₁F hm₀S)
      exact (slopeWeight_eq_iff_div N M hq.le).mp hweq
    · rintro rfl
      refine ⟨hq₀_pos, ?_⟩
      rw [hface_q₀, Finset.card_pair hm_ne]
      omega
  have hbase_q₀ : faceBase Q q₀ = m₀ := by
    have hm₀F : m₀ ∈ newtonFace Q q₀ := by
      rw [hface_q₀]
      exact Finset.mem_insert_self _ _
    have hle := faceBase_le Q hm₀F
    have h1 : faceBase Q q₀ 1 = m₀ 1 := by
      simp only [m₀, expPt_one] at hle ⊢
      omega
    exact eq_of_mem_newtonFace Q (faceBase_mem Q hQ_ne q₀) hm₀F h1
  have hbase_0 : faceBase Q 0 = m₁ := by
    have h0le := (faceBase_zero Q hm₁S).1
    have h0eq : faceBase Q 0 0 = 0 := by
      simp only [m₁, expPt_zero] at h0le
      omega
    have h1le : faceBase Q 0 1 ≤ M := (faceBase_zero Q hm₁S).2 (by simp [m₁, h0eq])
    have hmemS : faceBase Q 0 ∈ Q.support := newtonFace_subset Q 0 (faceBase_mem Q hQ_ne 0)
    rcases (mem_support_sumPolyPoly_iff N P₁ (faceBase Q 0)).mp hmemS with heq | ⟨_, h1S⟩
    · rw [heq, expPt_zero] at h0eq
      exact absurd h0eq N.ne_zero
    · exact exp_ext h0eq (le_antisymm h1le (hM_le _ h1S))
  have hpoly : edgePoly Q q₀ = 1 + Polynomial.C P₁.trailingCoeff * Polynomial.X ^ Nat.gcd N M := by
    rw [edgePoly, hface_q₀, Finset.sum_pair hm_ne]
    have hstep0 : faceStep Q q₀ m₀ = 0 := by
      rw [← hbase_q₀]
      simp [faceStep]
    have hstep1 : faceStep Q q₀ m₁ = Nat.gcd N M := by
      simp only [faceStep, hbase_q₀, m₀, m₁, expPt_one, Nat.sub_zero]
      conv_lhs => rw [← slope_den N M]
      exact Nat.mul_div_cancel _ q₀.pos
    have hc0 : Q.coeff m₀ = 1 := by
      rw [coeff_sumPolyPoly]
      simp [m₀, N.ne_zero]
    have hc1 : Q.coeff m₁ = P₁.trailingCoeff := by
      have hne : expPt (N : ℕ) 0 ≠ expPt 0 (M : ℕ) := hm_ne
      rw [coeff_sumPolyPoly]
      simp only [m₁, hne, ↓reduceIte, expPt_zero, expPt_one, zero_add]
      rw [← hM]
      rfl
    rw [hstep0, hstep1, hc0, hc1, Polynomial.monomial_zero_left, map_one,
      ← Polynomial.C_mul_X_pow_eq_monomial]
  exact ⟨hedges, hbase_q₀, hbase_0, hpoly⟩

/-! ## Helpers for Corollary 3.5 (b) -/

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

private theorem eval₂_toMvPolynomial {R S σ : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (v : σ → S) (i : σ) (p : Polynomial R) :
    MvPolynomial.eval₂ φ v (Polynomial.toMvPolynomial i p) = Polynomial.eval₂ φ (v i) p := by
  induction p using Polynomial.induction_on with
  | C r =>
    simp [Polynomial.toMvPolynomial_C]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.eval₂_add, Polynomial.eval₂_add, hp, hq]
  | monomial k r _ =>
    simp [Polynomial.toMvPolynomial_C, Polynomial.toMvPolynomial_X]

private theorem negOneRootScaled_ne_zero {d : ℕ} (hd : 0 < d) {c₂ c : ℂ}
    (hc : c₂ * c ^ d = -1) : c ≠ 0 := by
  intro h
  rw [h, zero_pow hd.ne', mul_zero] at hc
  exact neg_ne_zero.mpr one_ne_zero hc.symm

private theorem sumPolyPoly_ne_zero (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) : sumPolyPoly (N : ℕ) P₁ ≠ 0 := by
  have hedges : edgeSlopes (sumPolyPoly N P₁) = {(N : ℚ) / M} := (newton_sumPolyPoly N M hM).1
  have hq : ((N : ℚ) / M) ∈ edgeSlopes (sumPolyPoly N P₁) := by
    rw [hedges]
    exact Finset.mem_singleton_self _
  have hcard : 1 < (newtonFace (sumPolyPoly N P₁) ((N : ℚ) / M)).card :=
    ((mem_edgeSlopes (sumPolyPoly N P₁)).mp hq).2
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  exact MvPolynomial.support_nonempty.mp ⟨m, newtonFace_subset _ _ hm⟩

private theorem upperSlope_sumPoly_top (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    upperSlope (sumPolyPoly N P₁) ((N : ℚ) / M) = ⊤ := by
  unfold upperSlope
  rw [(newton_sumPolyPoly N M hM).1]
  have hfilt : Finset.filter (fun r => (N : ℚ) / M < r) {(N : ℚ) / M} = ∅ := by simp
  rw [hfilt]
  rfl

private theorem upperSlope_sumPoly_zero (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    upperSlope (sumPolyPoly N P₁) 0 = (((N : ℚ) / M : ℚ) : WithTop ℚ) := by
  have hqpos : (0 : ℚ) < (N : ℚ) / M := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  unfold upperSlope
  rw [(newton_sumPolyPoly N M hM).1]
  have hfilt : Finset.filter (fun r => (0 : ℚ) < r) {(N : ℚ) / M} = {(N : ℚ) / M} := by
    simp [hqpos]
  rw [hfilt, Finset.min_singleton]

private theorem edgePoly_sumPoly_roots (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    (edgePoly (sumPolyPoly N P₁) ((N : ℚ) / M)).roots.toFinset =
      AllExponent.Section9.negOneRootsScaled (Nat.gcd N M) P₁.trailingCoeff := by
  set d : ℕ := Nat.gcd N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hc₂ : P₁.trailingCoeff ≠ 0 := AllExponent.Section9.trailingCoeff_ne_zero hM
  have hpoly : edgePoly (sumPolyPoly N P₁) ((N : ℚ) / M) =
      1 + Polynomial.C P₁.trailingCoeff * Polynomial.X ^ d :=
    (newton_sumPolyPoly N M hM).2.2.2
  have hne : (1 + Polynomial.C P₁.trailingCoeff * Polynomial.X ^ d : Polynomial ℂ) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval (0 : ℂ)) h0
    simp [zero_pow hd.ne'] at he
  rw [hpoly]
  ext c
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def,
    AllExponent.Section9.mem_negOneRootsScaled hd hc₂]
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  exact ⟨fun h => eq_neg_of_add_eq_zero_right h, fun h => by rw [h, add_neg_cancel]⟩

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

private theorem compMap_sumPolyPoly_apply (N : ℕ) (P₁ : Polynomial ℂ) (a : A) :
    (compMap (sumPolyPoly N P₁) G F a).val 0 =
      (G a).val 0 ^ N + AllExponent.Section9.polyEval P₁ ((F a).val 0) := by
  rw [sumPolyPoly, compMap_apply, cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map,
    MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
    eval₂_toMvPolynomial]
  rfl

private theorem volObj_eq_of_carrier_eq
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject D₁) = VolObj (vfSetObject D₂) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

private theorem milnorOp_sumPoly_eq_of_carrier_eq (N : ℕ) (P₁ : Polynomial ℂ)
    {D₁ D₂ : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {hD₁ : D₁.carrier ⊆ A.carrier} {hD₂ : D₂.carrier ⊆ A.carrier}
    (hcar : D₁.carrier = D₂.carrier) :
    milnorOp (mixedToS D₁) ((vfMapToS (mapCToS0 (compMap (sumPolyPoly N P₁) G F))).restrict hD₁) =
      AllExponent.Section9.polyPart A G F N P₁ D₂ hD₂ := by
  unfold AllExponent.Section9.polyPart milnorOp
  apply volObj_eq_of_carrier_eq
  ext x
  constructor
  · rintro ⟨d, rfl, hrv⟩
    refine ⟨⟨d.val, hcar ▸ d.property⟩, rfl, ?_⟩
    change rvU ((compMap (sumPolyPoly N P₁) G F ⟨d.val, hD₁ d.property⟩).val 0) = rvU tElem at hrv
    rw [compMap_sumPolyPoly_apply] at hrv
    exact hrv
  · rintro ⟨d, rfl, hrv⟩
    refine ⟨⟨d.val, hcar.symm ▸ d.property⟩, rfl, ?_⟩
    change rvU ((compMap (sumPolyPoly N P₁) G F ⟨d.val, hD₁ (hcar.symm ▸ d.property)⟩).val 0) =
      rvU tElem
    rw [compMap_sumPolyPoly_apply]
    exact hrv

private theorem newtonRegion_top_carrier_eq (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    (newtonRegion A G F ((N : ℚ) / M) (upperSlope (sumPolyPoly N P₁) ((N : ℚ) / M))).carrier =
      (regionLt A G F N M).carrier := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hr : 0 < q.den := q.pos
  rw [upperSlope_sumPoly_top N M hM]
  ext x
  refine exists_congr fun y => and_congr_right fun _ => ?_
  have hN : (N : ℕ) = d * q.num.natAbs := (slope_num N M).symm
  have hM' : (M : ℕ) = d * q.den := (slope_den N M).symm
  have hlt_iff : Values.vfValueHom ((G y).val 0 ^ q.num.natAbs) <
      Values.vfValueHom ((F y).val 0 ^ q.den) ↔
      Values.vfValueHom ((G y).val 0 ^ (N : ℕ)) < Values.vfValueHom ((F y).val 0 ^ (M : ℕ)) := by
    rw [hN, hM']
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

private theorem newtonRegion_bottom_carrier_eq (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    (newtonRegion A G F 0 (upperSlope (sumPolyPoly N P₁) 0)).carrier =
      (regionLt A F G M N).carrier := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hq : 0 < q := div_pos (Nat.cast_pos.mpr N.pos) (Nat.cast_pos.mpr M.pos)
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne'
  have hr : 0 < q.den := q.pos
  rw [upperSlope_sumPoly_zero N M hM]
  ext x
  refine exists_congr fun y => and_congr_right fun _ => ?_
  have hN : (N : ℕ) = d * q.num.natAbs := (slope_num N M).symm
  have hM' : (M : ℕ) = d * q.den := (slope_den N M).symm
  have hlt_iff : Values.vfValueHom ((F y).val 0 ^ q.den) <
      Values.vfValueHom ((G y).val 0 ^ q.num.natAbs) ↔
      Values.vfValueHom ((F y).val 0 ^ (M : ℕ)) < Values.vfValueHom ((G y).val 0 ^ (N : ℕ)) := by
    rw [hN, hM']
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

private theorem edgeSlice_carrier_eq (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (edgeSliceSet ((N : ℚ) / M) (faceBase (sumPolyPoly N P₁) ((N : ℚ) / M)))
      (isRationalPolyhedralSet_edgeSliceSet _ _)).carrier =
      (equalSlice A G F N M).carrier := by
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hbase : faceBase (sumPolyPoly N P₁) q = expPt N 0 := (newton_sumPolyPoly N M hM).2.1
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

private theorem edgeContactClass_sumPoly_eq (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) (c : ℂ) :
    edgeContactClass A G F (sumPolyPoly N P₁) ((N : ℚ) / M) c =
      AllExponent.Section9.contactClassP A G F N M P₁ c := by
  unfold edgeContactClass milnorOnSub AllExponent.Section9.contactClassP milnorOpC milnorOp
  apply volObj_eq_of_carrier_eq
  ext x
  refine exists_congr fun y => and_congr_right fun _ => ?_
  obtain ⟨a, ha, hg, _⟩ := y.property
  have hya : (⟨y.val, contactSet_subset A G F ((N : ℚ) / M) c y.property⟩ : A) = a :=
    Subtype.ext ha.symm
  change rvU ((compMap (sumPolyPoly N P₁) G F
      ⟨y.val, contactSet_subset A G F ((N : ℚ) / M) c y.property⟩).val 0) = rvU tElem ↔
    rvU ((AllExponent.Section9.contactMapP A G F N M P₁
      ⟨y.val, contactSet_subset A G F ((N : ℚ) / M) c y.property⟩).val 0) = rvU tElem
  rw [hya, compMap_sumPolyPoly_apply,
    AllExponent.Section9.contactMapP_apply_of_ne_zero A G F N M hM a hg]
  rfl

/-- **Corollary 3.5 (b) (comparison with [TS] Proposition 9.1).** For a pair `(A, G, F)`, positive
integers `N`, `M`, a complex polynomial `P_1` of least exponent `M` with lowest coefficient `c_2`,
`P = G^N + P_1(F)` and `q = N/M`, the terms of Theorem 3.2 are those of [TS] Proposition 9.1 (a):

* `T_0 = T_g` and `T_1 = T_f`;
* `Ψ̇_1 − Ψ̈_1 = −Ψ(B^{c_2}_{N,M})`;
* `C_1(c) = C_{q,P_1}(c; N)` for every root `c` of `Q_1 = 1 + c_2 Y^d`, and `K_1 = K_{q,P_1}`. -/
theorem corollary_3_5_b (hpair : IsPair A G F) (N M : ℕ+) {P₁ : Polynomial ℂ}
    (hM : P₁.natTrailingDegree = M) :
    vertexTerm A G F (sumPolyPoly N P₁) ((N : ℚ) / M) = tailG A G F N M ∧
      vertexTerm A G F (sumPolyPoly N P₁) 0 = tailF A G F N M ∧
      edgePsiDot A G F (sumPolyPoly N P₁) ((N : ℚ) / M) -
          edgePsiDdot A G F (sumPolyPoly N P₁) ((N : ℚ) / M) =
        -psiConv WeightSeq.oneOne le_rfl
          (AllExponent.Section9.angularInputBc A G F N M P₁.trailingCoeff
            (AllExponent.Section9.trailingCoeff_ne_zero hM)) ∧
      (∀ c ∈ (edgePoly (sumPolyPoly N P₁) ((N : ℚ) / M)).roots.toFinset,
        edgeContactClass A G F (sumPolyPoly N P₁) ((N : ℚ) / M) c =
          AllExponent.Section9.contactClassP A G F N M P₁ c) ∧
      edgeContactSum A G F (sumPolyPoly N P₁) ((N : ℚ) / M) =
        AllExponent.Section9.contactTermP A G F N M P₁ := by
  set P := sumPolyPoly (N : ℕ) P₁
  set q : ℚ := (N : ℚ) / M
  set d : ℕ := Nat.gcd N M
  have hP_ne : P ≠ 0 := sumPolyPoly_ne_zero N M hM
  have hd : 0 < d := Nat.gcd_pos_of_pos_left _ N.pos
  have hc₂ : P₁.trailingCoeff ≠ 0 := AllExponent.Section9.trailingCoeff_ne_zero hM
  have hedges : edgeSlopes P = {q} := (newton_sumPolyPoly N M hM).1
  have hqE : q ∈ edgeSlopes P := by
    rw [hedges]
    exact Finset.mem_singleton_self q
  have hroots : (edgePoly P q).roots.toFinset =
      AllExponent.Section9.negOneRootsScaled d P₁.trailingCoeff :=
    edgePoly_sumPoly_roots N M hM
  have hT0 : vertexTerm A G F P q = tailG A G F N M := by
    rw [← milnorOnSub_newtonRegion A G F P hpair hP_ne (Finset.mem_insert_of_mem hqE),
      ← AllExponent.Section9.polyPart_regionLt_gf A G F hpair.2 N M hM]
    exact milnorOp_sumPoly_eq_of_carrier_eq A G F N P₁ (newtonRegion_top_carrier_eq A G F N M hM)
  have hT1 : vertexTerm A G F P 0 = tailF A G F N M := by
    rw [← milnorOnSub_newtonRegion A G F P hpair hP_ne (Finset.mem_insert_self 0 _),
      ← AllExponent.Section9.polyPart_regionLt_fg A G F hpair.2 N M hM]
    exact milnorOp_sumPoly_eq_of_carrier_eq A G F N P₁
      (newtonRegion_bottom_carrier_eq A G F N M hM)
  have hpsiDot : edgePsiDot A G F P q =
      psiDot WeightSeq.oneOne le_rfl
        (AllExponent.Section9.angularInputBc A G F N M P₁.trailingCoeff hc₂) := by
    rw [← AllExponent.Section9.polyPart_equalSlice A G F N M hM]
    exact milnorOp_sumPoly_eq_of_carrier_eq A G F N P₁ (edgeSlice_carrier_eq A G F N M hM)
  have hrad_eq : ∀ c ∈ AllExponent.Section9.negOneRootsScaled d P₁.trailingCoeff,
      radialClass A G F q c = dq A G F q c := fun c hc => by
    have hcd : P₁.trailingCoeff * c ^ d = -1 :=
      (AllExponent.Section9.mem_negOneRootsScaled hd hc₂ c).mp hc
    exact radialClass_eq_dq A G F q (negOneRootScaled_ne_zero hd hcd)
  have hpsiDdot : edgePsiDdot A G F P q =
      psiDdot WeightSeq.oneOne le_rfl
        (AllExponent.Section9.angularInputBc A G F N M P₁.trailingCoeff hc₂) := by
    rw [theorem_3_2_b A G F P hqE,
      AllExponent.Section9.psiDdot_angularInputBc A G F N M P₁.trailingCoeff hc₂, hroots]
    exact Finset.sum_congr rfl hrad_eq
  have hpsi : edgePsiDot A G F P q - edgePsiDdot A G F P q =
      -psiConv WeightSeq.oneOne le_rfl
        (AllExponent.Section9.angularInputBc A G F N M P₁.trailingCoeff hc₂) := by
    rw [hpsiDot, hpsiDdot, psiConv, AddMonoidHom.sub_apply, neg_sub]
  have hcontact : ∀ c ∈ (edgePoly P q).roots.toFinset,
      edgeContactClass A G F P q c = AllExponent.Section9.contactClassP A G F N M P₁ c :=
    fun c _ => edgeContactClass_sumPoly_eq A G F N M hM c
  have hsum : edgeContactSum A G F P q = AllExponent.Section9.contactTermP A G F N M P₁ := by
    unfold edgeContactSum edgeContactTerm AllExponent.Section9.contactTermP
    rw [hroots]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [edgeContactClass_sumPoly_eq A G F N M hM c, hrad_eq c hc]
  exact ⟨hT0, hT1, hpsi, hcontact, hsum⟩

end NewtonTree.Section3
