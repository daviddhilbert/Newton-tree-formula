import NewtonTreeSection3.NewtonDefs

/-! # Section 3: the Newton data of a polynomial (facts)

For the slope-indexed Newton data of `NewtonDefs`:

* `mem_edgeSlopes`: the edge slopes are the positive slopes whose face has at least two points;
* basic facts on faces, edge polynomials and slope intervals, used in the proofs of Theorem 3.2;
* the lemmas `newton_slopes`, `newton_regions`, `newton_vertices`, `newton_edges`, `newton_edgePoly`,
  `newton_halfLines` and `newton_face_region`, which say that `edgeSlope P κ = q_κ`,
  `vertex P κ = V_κ` and `edgePoly P q_κ = Q_κ` are the slopes, vertices and edge polynomials of the
  Newton polygon, in the paper's indexing; `newton_example_sumPow` is the example `G^N + F^M`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section3

open Classical

variable (P : MvPolynomial (Fin 2) ℂ)

private theorem exp_ext {m₁ m₂ : Fin 2 →₀ ℕ} (h0 : m₁ 0 = m₂ 0) (h1 : m₁ 1 = m₂ 1) :
    m₁ = m₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private theorem rat_num_natAbs_cast {q : ℚ} (hq : 0 ≤ q) :
    ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
  have h : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [← Int.cast_natCast, h]

private theorem slopeWeight_cast {q : ℚ} (hq : 0 ≤ q) (m : Fin 2 →₀ ℕ) :
    (slopeWeight q m : ℚ) = (q.den : ℚ) * ((m 0 : ℚ) + q * (m 1 : ℚ)) := by
  unfold slopeWeight
  push_cast
  rw [rat_num_natAbs_cast hq]
  have hq_eq : (q.num : ℚ) = (q.den : ℚ) * q := by
    calc (q.num : ℚ)
        = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) :=
          (mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)).symm
      _ = (q.den : ℚ) * q := by rw [Rat.num_div_den]
  rw [hq_eq]
  ring

private theorem slopeWeight_le_iff {q : ℚ} (hq : 0 ≤ q) (m₁ m₂ : Fin 2 →₀ ℕ) :
    slopeWeight q m₁ ≤ slopeWeight q m₂ ↔
      (m₁ 0 : ℚ) + q * (m₁ 1 : ℚ) ≤ (m₂ 0 : ℚ) + q * (m₂ 1 : ℚ) := by
  rw [← Nat.cast_le (α := ℚ), slopeWeight_cast hq, slopeWeight_cast hq]
  exact mul_le_mul_iff_right₀ (Nat.cast_pos.mpr q.pos)

private theorem slopeWeight_eq_iff {q : ℚ} (hq : 0 ≤ q) (m₁ m₂ : Fin 2 →₀ ℕ) :
    slopeWeight q m₁ = slopeWeight q m₂ ↔
      (m₁ 0 : ℚ) + q * (m₁ 1 : ℚ) = (m₂ 0 : ℚ) + q * (m₂ 1 : ℚ) := by
  rw [← Nat.cast_inj (R := ℚ), slopeWeight_cast hq, slopeWeight_cast hq]
  exact mul_right_inj' (Nat.cast_ne_zero.mpr q.den_nz)

/-- A rational `q` is an edge slope if and only if it is positive and its face has at least two
points. -/
theorem mem_edgeSlopes {q : ℚ} : q ∈ edgeSlopes P ↔ 0 < q ∧ 1 < (newtonFace P q).card := by
  simp only [edgeSlopes, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
    and_iff_right_iff_imp]
  rintro ⟨hq, hcard⟩
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hm₁S : m₁ ∈ P.support := (Finset.mem_filter.mp hm₁).1
  have hm₂S : m₂ ∈ P.support := (Finset.mem_filter.mp hm₂).1
  have hw : slopeWeight q m₁ = slopeWeight q m₂ :=
    le_antisymm ((Finset.mem_filter.mp hm₁).2 m₂ hm₂S) ((Finset.mem_filter.mp hm₂).2 m₁ hm₁S)
  have h1ne : m₁ 1 ≠ m₂ 1 := by
    intro h1
    apply hne
    have h0 : m₁ 0 = m₂ 0 := by
      have hw' : q.den * m₁ 0 + q.num.natAbs * m₁ 1 = q.den * m₂ 0 + q.num.natAbs * m₂ 1 := hw
      rw [h1] at hw'
      exact Nat.eq_of_mul_eq_mul_left q.pos (Nat.add_right_cancel hw')
    exact exp_ext h0 h1
  refine ⟨(m₁, m₂), ⟨hm₁S, hm₂S⟩, ?_⟩
  have hrat := (slopeWeight_eq_iff hq.le m₁ m₂).mp hw
  have hden : (m₂ 1 : ℚ) - (m₁ 1 : ℚ) ≠ 0 := by
    intro h0
    apply h1ne
    exact_mod_cast (sub_eq_zero.mp h0).symm
  dsimp only [pairSlope]
  rw [div_eq_iff hden]
  linarith

/-! ## Faces: basic facts (API for the proofs of Theorem 3.2) -/

theorem newtonFace_subset (q : ℚ) : newtonFace P q ⊆ P.support :=
  Finset.filter_subset _ _

theorem slopeWeight_le_of_mem_newtonFace {q : ℚ} {m m' : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q)
    (hm' : m' ∈ P.support) : slopeWeight q m ≤ slopeWeight q m' :=
  (Finset.mem_filter.mp hm).2 m' hm'

theorem newtonFace_nonempty (hP : P ≠ 0) (q : ℚ) : (newtonFace P q).Nonempty := by
  have hS : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  obtain ⟨m, hmS, hmMin⟩ := P.support.exists_min_image (slopeWeight q) hS
  exact ⟨m, Finset.mem_filter.mpr ⟨hmS, hmMin⟩⟩

theorem faceBase_mem (hP : P ≠ 0) (q : ℚ) : faceBase P q ∈ newtonFace P q := by
  have h := newtonFace_nonempty P hP q
  simp only [faceBase, h, ↓reduceDIte]
  exact (Classical.choose_spec ((newtonFace P q).exists_min_image (fun m => m 1) h)).1

theorem faceTop_mem (hP : P ≠ 0) (q : ℚ) : faceTop P q ∈ newtonFace P q := by
  have h := newtonFace_nonempty P hP q
  simp only [faceTop, h, ↓reduceDIte]
  exact (Classical.choose_spec ((newtonFace P q).exists_max_image (fun m => m 1) h)).1

theorem faceBase_le {q : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) : faceBase P q 1 ≤ m 1 := by
  have h : (newtonFace P q).Nonempty := ⟨m, hm⟩
  simp only [faceBase, h, ↓reduceDIte]
  exact (Classical.choose_spec ((newtonFace P q).exists_min_image (fun m => m 1) h)).2 m hm

theorem le_faceTop {q : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) : m 1 ≤ faceTop P q 1 := by
  have h : (newtonFace P q).Nonempty := ⟨m, hm⟩
  simp only [faceTop, h, ↓reduceDIte]
  exact (Classical.choose_spec ((newtonFace P q).exists_max_image (fun m => m 1) h)).2 m hm

/-- Two points of a face with the same `j` are equal. -/
theorem eq_of_mem_newtonFace {q : ℚ} {m m' : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q)
    (hm' : m' ∈ newtonFace P q) (h : m 1 = m' 1) : m = m' := by
  have hw : slopeWeight q m = slopeWeight q m' :=
    le_antisymm (slopeWeight_le_of_mem_newtonFace P hm (newtonFace_subset P q hm'))
      (slopeWeight_le_of_mem_newtonFace P hm' (newtonFace_subset P q hm))
  have h0 : m 0 = m' 0 := by
    have hw' : q.den * m 0 + q.num.natAbs * m 1 = q.den * m' 0 + q.num.natAbs * m' 1 := hw
    rw [h] at hw'
    exact Nat.eq_of_mul_eq_mul_left q.pos (Nat.add_right_cancel hw')
  exact exp_ext h0 h

/-- A point of the face of slope `q` is `faceBase P q + k(−p, r)` with `k = faceStep P q m`. -/
theorem faceStep_spec {q : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) :
    m 1 = faceBase P q 1 + faceStep P q m * q.den ∧
      faceBase P q 0 = m 0 + faceStep P q m * q.num.natAbs := by
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, newtonFace_subset P q hm⟩
  set m0 := faceBase P q
  have hm0 : m0 ∈ newtonFace P q := faceBase_mem P hP q
  have hw : slopeWeight q m = slopeWeight q m0 :=
    le_antisymm (slopeWeight_le_of_mem_newtonFace P hm (newtonFace_subset P q hm0))
      (slopeWeight_le_of_mem_newtonFace P hm0 (newtonFace_subset P q hm))
  have hle1 : m0 1 ≤ m 1 := faceBase_le P hm
  have hle0 : m 0 ≤ m0 0 := by
    have hmul : q.den * m 0 ≤ q.den * m0 0 := by
      have : q.den * m 0 + q.num.natAbs * m0 1 ≤ q.den * m0 0 + q.num.natAbs * m0 1 := by
        calc q.den * m 0 + q.num.natAbs * m0 1
            ≤ q.den * m 0 + q.num.natAbs * m 1 :=
              Nat.add_le_add_left (Nat.mul_le_mul_left _ hle1) _
          _ = q.den * m0 0 + q.num.natAbs * m0 1 := hw
      exact Nat.le_of_add_le_add_right this
    exact Nat.le_of_mul_le_mul_left hmul q.pos
  have hsub : q.num.natAbs * (m 1 - m0 1) = q.den * (m0 0 - m 0) := by
    have hwt : q.den * m 0 + q.num.natAbs * m 1 = q.den * m0 0 + q.num.natAbs * m0 1 := hw
    zify [hle1, hle0] at hwt ⊢
    linarith
  have hdvd : q.den ∣ (m 1 - m0 1) :=
    q.reduced.symm.dvd_of_dvd_mul_left ⟨m0 0 - m 0, hsub⟩
  have h1eq : faceStep P q m * q.den = m 1 - m0 1 := Nat.div_mul_cancel hdvd
  have h0eq : faceStep P q m * q.num.natAbs = m0 0 - m 0 := by
    apply Nat.eq_of_mul_eq_mul_left q.pos
    calc q.den * (faceStep P q m * q.num.natAbs)
        = q.num.natAbs * (faceStep P q m * q.den) := by ring
      _ = q.num.natAbs * (m 1 - m0 1) := by rw [h1eq]
      _ = q.den * (m0 0 - m 0) := hsub
  omega

theorem faceStep_injOn (q : ℚ) : Set.InjOn (faceStep P q) (newtonFace P q : Set _) := by
  intro m hm m' hm' h
  have h1 : m 1 = m' 1 := by
    rw [(faceStep_spec P hm).1, (faceStep_spec P hm').1, h]
  exact eq_of_mem_newtonFace P hm hm' h1

theorem edgePoly_coeff {q : ℚ} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ newtonFace P q) : (edgePoly P q).coeff (faceStep P q m) = P.coeff m := by
  rw [edgePoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp only [Polynomial.coeff_monomial, ↓reduceIte]
  · intro m' hm' hne
    have hne' : faceStep P q m' ≠ faceStep P q m :=
      fun heq => hne (faceStep_injOn P q hm' hm heq)
    simp only [Polynomial.coeff_monomial, hne', ↓reduceIte]
  · intro hnot
    exact absurd hm hnot

theorem edgePoly_coeff_zero (q : ℚ) :
    (edgePoly P q).coeff 0 = P.coeff (faceBase P q) := by
  by_cases hP : P = 0
  · subst hP
    simp [edgePoly, newtonFace]
  · have h0 : faceStep P q (faceBase P q) = 0 := by simp [faceStep]
    rw [← h0, edgePoly_coeff P (faceBase_mem P hP q)]

theorem edgePoly_natDegree (q : ℚ) :
    (edgePoly P q).natDegree = faceStep P q (faceTop P q) := by
  by_cases hP : P = 0
  · subst hP
    simp [edgePoly, newtonFace, faceStep, faceBase, faceTop]
  · apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      rw [edgePoly, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m hm
      have hle : faceStep P q m ≤ faceStep P q (faceTop P q) :=
        Nat.div_le_div_right (Nat.sub_le_sub_right (le_faceTop P hm) _)
      have hne : faceStep P q m ≠ k := (lt_of_le_of_lt hle hk).ne
      simp only [Polynomial.coeff_monomial, hne, ↓reduceIte]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [edgePoly_coeff P (faceTop_mem P hP q)]
      exact MvPolynomial.mem_support_iff.mp (newtonFace_subset P q (faceTop_mem P hP q))

theorem edgePoly_leadingCoeff (q : ℚ) :
    (edgePoly P q).leadingCoeff = P.coeff (faceTop P q) := by
  by_cases hP : P = 0
  · subst hP
    simp [edgePoly, newtonFace]
  · rw [Polynomial.leadingCoeff, edgePoly_natDegree, edgePoly_coeff P (faceTop_mem P hP q)]

theorem edgePoly_ne_zero (hP : P ≠ 0) (q : ℚ) : edgePoly P q ≠ 0 := by
  intro h0
  have hcoeff : P.coeff (faceBase P q) ≠ 0 :=
    MvPolynomial.mem_support_iff.mp (newtonFace_subset P q (faceBase_mem P hP q))
  rw [← edgePoly_coeff_zero P q, h0, Polynomial.coeff_zero] at hcoeff
  exact hcoeff rfl

theorem edgePoly_root_ne_zero (q : ℚ) {c : ℂ} (hc : c ∈ (edgePoly P q).roots) :
    c ≠ 0 := by
  by_cases hP : P = 0
  · subst hP
    have h0 : edgePoly (0 : MvPolynomial (Fin 2) ℂ) q = 0 := by simp [edgePoly, newtonFace]
    rw [h0, Polynomial.roots_zero] at hc
    exact absurd hc (Multiset.notMem_zero c)
  · rintro rfl
    have hroot : (edgePoly P q).IsRoot 0 := (Polynomial.mem_roots (edgePoly_ne_zero P hP q)).mp hc
    rw [Polynomial.IsRoot.def, ← Polynomial.coeff_zero_eq_eval_zero, edgePoly_coeff_zero] at hroot
    exact MvPolynomial.mem_support_iff.mp (newtonFace_subset P q (faceBase_mem P hP q)) hroot

theorem edgeSlopes_pos {q : ℚ} (hq : q ∈ edgeSlopes P) : 0 < q :=
  ((mem_edgeSlopes P).mp hq).1

theorem edgePoly_natDegree_pos {q : ℚ} (hq : q ∈ edgeSlopes P) : 0 < (edgePoly P q).natDegree := by
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₁, newtonFace_subset P q hm₁⟩
  have htop : faceBase P q ≠ faceTop P q := by
    intro heq
    have h1 : m₁ = faceBase P q := by
      have hle1 := faceBase_le P hm₁
      have hle2 := le_faceTop P hm₁
      rw [← heq] at hle2
      exact eq_of_mem_newtonFace P hm₁ (faceBase_mem P hP q) (le_antisymm hle2 hle1)
    have h2 : m₂ = faceBase P q := by
      have hle1 := faceBase_le P hm₂
      have hle2 := le_faceTop P hm₂
      rw [← heq] at hle2
      exact eq_of_mem_newtonFace P hm₂ (faceBase_mem P hP q) (le_antisymm hle2 hle1)
    exact hne (h1.trans h2.symm)
  rw [edgePoly_natDegree]
  apply Nat.pos_of_ne_zero
  intro h0
  have hbase0 : faceStep P q (faceBase P q) = 0 := by simp [faceStep]
  exact htop (faceStep_injOn P q (faceBase_mem P hP q) (faceTop_mem P hP q) (hbase0.trans h0.symm))

/-- The edge polynomial evaluated at `F^r/G^p`, times `G^i F^j` for the base point, is the face part
of `P(G, F)`: for `a ≠ 0` in a commutative field `K` with a ring map from `ℂ`,
`∑_{m ∈ face} c_m a^{m 0} b^{m 1} = a^{i} b^{j} Q(b^r / a^p)`. -/
theorem sum_newtonFace_eq {K : Type*} [Field K] (φ : ℂ →+* K) (q : ℚ)
    (a b : K) (ha : a ≠ 0) :
    ∑ m ∈ newtonFace P q, φ (P.coeff m) * (a ^ m 0 * b ^ m 1) =
      a ^ faceBase P q 0 * b ^ faceBase P q 1 *
        Polynomial.eval₂ φ (b ^ q.den / a ^ q.num.natAbs) (edgePoly P q) := by
  set y : K := b ^ q.den / a ^ q.num.natAbs
  rw [edgePoly, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Polynomial.eval₂_monomial]
  obtain ⟨h1, h0⟩ := faceStep_spec P hm
  have hmon : a ^ m 0 * b ^ m 1 =
      (a ^ faceBase P q 0 * b ^ faceBase P q 1) * y ^ faceStep P q m := by
    have hap : a ^ (faceStep P q m * q.num.natAbs) ≠ 0 := pow_ne_zero _ ha
    dsimp only [y]
    rw [div_pow, ← pow_mul, ← pow_mul, h0, h1, pow_add, pow_add,
      mul_comm q.den (faceStep P q m), mul_comm q.num.natAbs (faceStep P q m)]
    field_simp [hap]
  rw [hmon]
  ring

/-! ## Slope intervals: basic facts -/

theorem regionLowers_nonneg {a : ℚ} (ha : a ∈ regionLowers P) : 0 ≤ a := by
  rcases Finset.mem_insert.mp ha with rfl | hmem
  · exact le_refl 0
  · exact (edgeSlopes_pos P hmem).le

theorem lt_upperSlope (a : ℚ) : (a : WithTop ℚ) < upperSlope P a := by
  unfold upperSlope
  cases h : ((edgeSlopes P).filter (fun q => a < q)).min with
  | top => exact WithTop.coe_lt_top a
  | coe b =>
    have hb := Finset.mem_of_min h
    exact WithTop.coe_lt_coe.mpr (Finset.mem_filter.mp hb).2

theorem upperSlope_mem {a b : ℚ} (hb : upperSlope P a = b) : b ∈ edgeSlopes P ∧ a < b :=
  Finset.mem_filter.mp (Finset.mem_of_min hb)

/-- No edge slope lies strictly between `a` and `upperSlope P a`. -/
theorem upperSlope_le {a q : ℚ} (hq : q ∈ edgeSlopes P) (haq : a < q) :
    upperSlope P a ≤ q :=
  Finset.min_le (Finset.mem_filter.mpr ⟨hq, haq⟩)

/-- Faces move monotonically: for `0 ≤ s < s'`, a point of the face of slope `s'` has `j` at most,
and `i` at least, those of a point of the face of slope `s`. -/
theorem newtonFace_mono {s s' : ℚ} (hs : 0 ≤ s) (hss' : s < s') {m m' : Fin 2 →₀ ℕ}
    (hm : m ∈ newtonFace P s) (hm' : m' ∈ newtonFace P s') : m' 1 ≤ m 1 ∧ m 0 ≤ m' 0 := by
  have hs' : 0 ≤ s' := hs.trans hss'.le
  have h1 : (m 0 : ℚ) + s * (m 1 : ℚ) ≤ (m' 0 : ℚ) + s * (m' 1 : ℚ) :=
    (slopeWeight_le_iff hs m m').mp
      (slopeWeight_le_of_mem_newtonFace P hm (newtonFace_subset P s' hm'))
  have h2 : (m' 0 : ℚ) + s' * (m' 1 : ℚ) ≤ (m 0 : ℚ) + s' * (m 1 : ℚ) :=
    (slopeWeight_le_iff hs' m' m).mp
      (slopeWeight_le_of_mem_newtonFace P hm' (newtonFace_subset P s hm))
  have hsub : 0 < s' - s := sub_pos.mpr hss'
  have h1_le : (m' 1 : ℚ) ≤ (m 1 : ℚ) := by
    have hmul : (s' - s) * ((m' 1 : ℚ) - (m 1 : ℚ)) ≤ 0 := by linarith
    have hle0 : (m' 1 : ℚ) - (m 1 : ℚ) ≤ 0 := nonpos_of_mul_nonpos_right hmul hsub
    linarith
  have h0_le : (m 0 : ℚ) ≤ (m' 0 : ℚ) := by
    have : 0 ≤ s * ((m 1 : ℚ) - (m' 1 : ℚ)) := mul_nonneg hs (sub_nonneg.mpr h1_le)
    linarith
  exact ⟨by exact_mod_cast h1_le, by exact_mod_cast h0_le⟩

private theorem exists_edgeSlope_of_lt_faceBase_snd {a : ℚ} (ha : 0 ≤ a)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) (hlt : m 1 < faceBase P a 1) :
    ∃ q ∈ edgeSlopes P, a < q ∧ q ≤ pairSlope m (faceBase P a) ∧
      faceBase P a ∈ newtonFace P q := by
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  set u := faceBase P a
  have huF : u ∈ newtonFace P a := faceBase_mem P hP a
  have huS : u ∈ P.support := newtonFace_subset P a huF
  set T := P.support.filter (fun w => w 1 < u 1)
  have hmT : m ∈ T := Finset.mem_filter.mpr ⟨hm, hlt⟩
  obtain ⟨w₀, hw₀T, hw₀min⟩ := T.exists_min_image (fun w => pairSlope w u) ⟨m, hmT⟩
  have hw₀S : w₀ ∈ P.support := (Finset.mem_filter.mp hw₀T).1
  have hw₀lt : w₀ 1 < u 1 := (Finset.mem_filter.mp hw₀T).2
  set q := pairSlope w₀ u
  have hden_pos : (0 : ℚ) < (u 1 : ℚ) - (w₀ 1 : ℚ) := by
    have : (w₀ 1 : ℚ) < (u 1 : ℚ) := Nat.cast_lt.mpr hw₀lt
    linarith
  have haq_le : a ≤ q := by
    have hw := (slopeWeight_le_iff ha u w₀).mp (slopeWeight_le_of_mem_newtonFace P huF hw₀S)
    dsimp only [q, pairSlope]
    rw [le_div_iff₀ hden_pos]
    linarith
  have haq : a < q := by
    apply lt_of_le_of_ne haq_le
    intro heq
    have hmul : a * ((u 1 : ℚ) - (w₀ 1 : ℚ)) = (w₀ 0 : ℚ) - (u 0 : ℚ) := by
      rw [heq]
      dsimp only [q, pairSlope]
      exact div_mul_cancel₀ _ hden_pos.ne'
    have hweq : slopeWeight a w₀ = slopeWeight a u :=
      (slopeWeight_eq_iff ha w₀ u).mpr (by linarith)
    have hw₀F : w₀ ∈ newtonFace P a := Finset.mem_filter.mpr ⟨hw₀S, fun x hx =>
      hweq ▸ slopeWeight_le_of_mem_newtonFace P huF hx⟩
    exact not_le_of_gt hw₀lt (faceBase_le P hw₀F)
  have hqpos : 0 < q := lt_of_le_of_lt ha haq
  have hqle : q ≤ pairSlope m u := hw₀min m hmT
  have huFq : u ∈ newtonFace P q := by
    refine Finset.mem_filter.mpr ⟨huS, fun x hxS => (slopeWeight_le_iff hqpos.le u x).mpr ?_⟩
    by_cases hxlt : x 1 < u 1
    · have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, hxlt⟩
      have hqx : q ≤ pairSlope x u := hw₀min x hxT
      have hxden : (0 : ℚ) < (u 1 : ℚ) - (x 1 : ℚ) := by
        have : (x 1 : ℚ) < (u 1 : ℚ) := Nat.cast_lt.mpr hxlt
        linarith
      dsimp only [pairSlope] at hqx
      rw [le_div_iff₀ hxden] at hqx
      linarith
    · push Not at hxlt
      have hwa := (slopeWeight_le_iff ha u x).mp (slopeWeight_le_of_mem_newtonFace P huF hxS)
      have hdiff : (0 : ℚ) ≤ (x 1 : ℚ) - (u 1 : ℚ) := by
        have : (u 1 : ℚ) ≤ (x 1 : ℚ) := Nat.cast_le.mpr hxlt
        linarith
      have hmul : a * ((x 1 : ℚ) - (u 1 : ℚ)) ≤ q * ((x 1 : ℚ) - (u 1 : ℚ)) :=
        mul_le_mul_of_nonneg_right haq.le hdiff
      linarith
  have hw₀_wt : slopeWeight q w₀ = slopeWeight q u := by
    apply (slopeWeight_eq_iff hqpos.le w₀ u).mpr
    have hmul : q * ((u 1 : ℚ) - (w₀ 1 : ℚ)) = (w₀ 0 : ℚ) - (u 0 : ℚ) :=
      div_mul_cancel₀ _ hden_pos.ne'
    linarith
  have hw₀Fq : w₀ ∈ newtonFace P q := Finset.mem_filter.mpr ⟨hw₀S, fun x hx =>
    hw₀_wt ▸ slopeWeight_le_of_mem_newtonFace P huFq hx⟩
  have hne : w₀ ≠ u := fun h => by rw [h] at hw₀lt; exact lt_irrefl _ hw₀lt
  have hcard : 1 < (newtonFace P q).card := Finset.one_lt_card.mpr ⟨w₀, hw₀Fq, u, huFq, hne⟩
  exact ⟨q, (mem_edgeSlopes P).mpr ⟨hqpos, hcard⟩, haq, hqle, huFq⟩

/-- The vertex of a slope interval is the top point of the face of its upper end. -/
theorem faceTop_upperSlope {a b : ℚ} (ha : a ∈ regionLowers P)
    (hb : upperSlope P a = b) : faceTop P b = faceBase P a := by
  obtain ⟨hbE, hab⟩ := upperSlope_mem P hb
  have ha0 : 0 ≤ a := regionLowers_nonneg P ha
  have hbcard : 1 < (newtonFace P b).card := ((mem_edgeSlopes P).mp hbE).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hbcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P b hm₀⟩
  have huF : faceBase P a ∈ newtonFace P a := faceBase_mem P hP a
  have hvF : faceTop P b ∈ newtonFace P b := faceTop_mem P hP b
  have hmono := newtonFace_mono P ha0 hab huF hvF
  by_cases hlt : faceTop P b 1 < faceBase P a 1
  · exfalso
    obtain ⟨q, hqE, haq, hqle, huFq⟩ :=
      exists_edgeSlope_of_lt_faceBase_snd P ha0 (newtonFace_subset P b hvF) hlt
    have hqb : q ≤ b := by
      have hw := (slopeWeight_le_iff (ha0.trans hab.le) (faceTop P b) (faceBase P a)).mp
        (slopeWeight_le_of_mem_newtonFace P hvF (newtonFace_subset P a huF))
      have hden : (0 : ℚ) < (faceBase P a 1 : ℚ) - (faceTop P b 1 : ℚ) := by
        have : (faceTop P b 1 : ℚ) < (faceBase P a 1 : ℚ) := Nat.cast_lt.mpr hlt
        linarith
      have hp : pairSlope (faceTop P b) (faceBase P a) ≤ b := by
        dsimp only [pairSlope]
        rw [div_le_iff₀ hden]
        linarith
      exact hqle.trans hp
    have hbq : b ≤ q := by
      have hle := upperSlope_le P hqE haq
      rw [hb] at hle
      exact WithTop.coe_le_coe.mp hle
    have hq_eq : q = b := le_antisymm hqb hbq
    rw [hq_eq] at huFq
    have hle_top := le_faceTop P huFq
    omega
  · have h1eq : faceTop P b 1 = faceBase P a 1 := le_antisymm hmono.1 (Nat.le_of_not_lt hlt)
    have hw := (slopeWeight_le_iff (ha0.trans hab.le) (faceTop P b) (faceBase P a)).mp
      (slopeWeight_le_of_mem_newtonFace P hvF (newtonFace_subset P a huF))
    rw [h1eq] at hw
    have h0le : faceTop P b 0 ≤ faceBase P a 0 := by
      have : (faceTop P b 0 : ℚ) ≤ (faceBase P a 0 : ℚ) := by linarith
      exact_mod_cast this
    exact exp_ext (le_antisymm h0le hmono.2) h1eq

/-- The face of every slope strictly inside a slope interval is the vertex of the interval. -/
theorem newtonFace_of_mem_interval (hP : P ≠ 0) {a s : ℚ} (ha : a ∈ regionLowers P) (has : a < s)
    (hsb : (s : WithTop ℚ) < upperSlope P a) : newtonFace P s = {faceBase P a} := by
  have ha0 : 0 ≤ a := regionLowers_nonneg P ha
  have huF : faceBase P a ∈ newtonFace P a := faceBase_mem P hP a
  have hne : (newtonFace P s).Nonempty := newtonFace_nonempty P hP s
  have hsub : ∀ v ∈ newtonFace P s, v = faceBase P a := by
    intro v hv
    have hmono := newtonFace_mono P ha0 has huF hv
    by_cases hlt : v 1 < faceBase P a 1
    · exfalso
      obtain ⟨q, hqE, haq, hqle, _⟩ :=
        exists_edgeSlope_of_lt_faceBase_snd P ha0 (newtonFace_subset P s hv) hlt
      have hqs : q ≤ s := by
        have hw := (slopeWeight_le_iff (ha0.trans has.le) v (faceBase P a)).mp
          (slopeWeight_le_of_mem_newtonFace P hv (newtonFace_subset P a huF))
        have hden : (0 : ℚ) < (faceBase P a 1 : ℚ) - (v 1 : ℚ) := by
          have : (v 1 : ℚ) < (faceBase P a 1 : ℚ) := Nat.cast_lt.mpr hlt
          linarith
        have hp : pairSlope v (faceBase P a) ≤ s := by
          dsimp only [pairSlope]
          rw [div_le_iff₀ hden]
          linarith
        exact hqle.trans hp
      have hlt_top : (q : WithTop ℚ) < upperSlope P a :=
        lt_of_le_of_lt (WithTop.coe_le_coe.mpr hqs) hsb
      exact not_le_of_gt hlt_top (upperSlope_le P hqE haq)
    · have h1eq : v 1 = faceBase P a 1 := le_antisymm hmono.1 (Nat.le_of_not_lt hlt)
      have hw := (slopeWeight_le_iff (ha0.trans has.le) v (faceBase P a)).mp
        (slopeWeight_le_of_mem_newtonFace P hv (newtonFace_subset P a huF))
      rw [h1eq] at hw
      have h0le : v 0 ≤ faceBase P a 0 := by
        have : (v 0 : ℚ) ≤ (faceBase P a 0 : ℚ) := by linarith
        exact_mod_cast this
      exact exp_ext (le_antisymm h0le hmono.2) h1eq
  ext v
  simp only [Finset.mem_singleton]
  constructor
  · exact hsub v
  · rintro rfl
    obtain ⟨w, hw⟩ := hne
    rwa [← hsub w hw]

/-- The vertex of the top slope interval has the least `j` on the support, and the least `i` among the
points of the support with that `j`. -/
theorem faceBase_top {a : ℚ} (ha : a ∈ regionLowers P) (htop : upperSlope P a = ⊤)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    faceBase P a 1 ≤ m 1 ∧ (m 1 = faceBase P a 1 → faceBase P a 0 ≤ m 0) := by
  have ha0 : 0 ≤ a := regionLowers_nonneg P ha
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  have huF : faceBase P a ∈ newtonFace P a := faceBase_mem P hP a
  constructor
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, hqE, haq, _, _⟩ := exists_edgeSlope_of_lt_faceBase_snd P ha0 hm hlt
    have hle := upperSlope_le P hqE haq
    rw [htop] at hle
    exact not_lt_of_ge hle (WithTop.coe_lt_top q)
  · intro h1eq
    have hw := slopeWeight_le_of_mem_newtonFace P huF hm
    have hw' : a.den * faceBase P a 0 + a.num.natAbs * faceBase P a 1 ≤
        a.den * m 0 + a.num.natAbs * m 1 := hw
    rw [h1eq] at hw'
    exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hw') a.pos

/-- The vertex of the bottom slope interval (lower end `0`) has the least `i` on the support, and the
least `j` among the points of the support with that `i`. -/
theorem faceBase_zero {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    faceBase P 0 0 ≤ m 0 ∧ (m 0 = faceBase P 0 0 → faceBase P 0 1 ≤ m 1) := by
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, hm⟩
  have huF : faceBase P 0 ∈ newtonFace P 0 := faceBase_mem P hP 0
  have hw0 : ∀ x : Fin 2 →₀ ℕ, slopeWeight 0 x = x 0 := by
    intro x
    simp [slopeWeight]
  constructor
  · have hw := slopeWeight_le_of_mem_newtonFace P huF hm
    rwa [hw0, hw0] at hw
  · intro h0eq
    have hmF : m ∈ newtonFace P 0 := by
      refine Finset.mem_filter.mpr ⟨hm, fun x hx => ?_⟩
      have hw := slopeWeight_le_of_mem_newtonFace P huF hx
      rw [hw0, hw0] at hw ⊢
      rw [h0eq]
      exact hw
    exact faceBase_le P hmF

/-! ## The paper's description -/

private theorem edgeList_pairwise_gt : (edgeList P).Pairwise (· > ·) := by
  have hsorted : (edgeList P).Pairwise (· ≥ ·) := Finset.pairwise_sort (edgeSlopes P) (· ≥ ·)
  have hnodup : (edgeList P).Nodup := Finset.sort_nodup (edgeSlopes P) (· ≥ ·)
  rw [List.pairwise_iff_getElem] at hsorted ⊢
  intro i j hi hj hij
  have hge := hsorted i j hi hj hij
  have hne : (edgeList P)[i] ≠ (edgeList P)[j] :=
    fun heq => hij.ne ((List.Nodup.getElem_inj_iff hnodup).mp heq)
  exact lt_of_le_of_ne hge hne.symm

/-- **Newton data: the slopes.** The list `[q_1, …, q_{h_P}]` has length `h_P`, its entries are the
edge slopes, they are positive and strictly decreasing, and `q_{h_P+1} = 0`. -/
theorem newton_slopes :
    (edgeList P).length = numEdges P ∧
      edgeSlopes P = (Finset.Icc 1 (numEdges P)).image (edgeSlope P) ∧
      (∀ κ ∈ Finset.Icc 1 (numEdges P), 0 < edgeSlope P κ) ∧
      (∀ κ, 1 ≤ κ → κ < numEdges P → edgeSlope P (κ + 1) < edgeSlope P κ) ∧
      edgeSlope P (numEdges P + 1) = 0 := by
  have hlen : (edgeList P).length = numEdges P := Finset.length_sort _
  have himg : edgeSlopes P = (Finset.Icc 1 (numEdges P)).image (edgeSlope P) := by
    ext q
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hq
      have hql : q ∈ edgeList P := (Finset.mem_sort _).mpr hq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hql
      refine ⟨i + 1, ⟨by omega, by omega⟩, ?_⟩
      simp only [edgeSlope, Nat.add_sub_cancel]
      exact List.getD_eq_getElem _ _ hi
    · rintro ⟨κ, ⟨hκ1, hκ2⟩, rfl⟩
      have hi : κ - 1 < (edgeList P).length := by omega
      have hget : edgeSlope P κ = (edgeList P)[κ - 1] := List.getD_eq_getElem _ _ hi
      rw [hget]
      exact (Finset.mem_sort _).mp (List.getElem_mem hi)
  refine ⟨hlen, himg, ?_, ?_, ?_⟩
  · intro κ hκ
    apply edgeSlopes_pos P
    rw [himg]
    exact Finset.mem_image.mpr ⟨κ, hκ, rfl⟩
  · intro κ hκ1 hκ2
    have hi1 : κ - 1 < (edgeList P).length := by omega
    have hi2 : κ < (edgeList P).length := by omega
    have h1 : edgeSlope P κ = (edgeList P)[κ - 1] := List.getD_eq_getElem _ _ hi1
    have h2 : edgeSlope P (κ + 1) = (edgeList P)[κ] := by
      simp only [edgeSlope, Nat.add_sub_cancel]
      exact List.getD_eq_getElem _ _ hi2
    rw [h1, h2]
    exact List.pairwise_iff_getElem.mp (edgeList_pairwise_gt P) (κ - 1) κ hi1 hi2 (by omega)
  · simp only [edgeSlope, Nat.add_sub_cancel]
    exact List.getD_eq_default _ _ hlen.le

private theorem edgeSlope_strictAnti {κ₁ κ₂ : ℕ} (hlt : κ₁ < κ₂) (hκ₂ : κ₂ ≤ numEdges P) :
    edgeSlope P (κ₂ + 1) < edgeSlope P (κ₁ + 1) := by
  have ⟨hlen, _, hpos, _, hlast⟩ := newton_slopes P
  by_cases hlt2 : κ₂ < numEdges P
  · have hi1 : κ₁ < (edgeList P).length := by omega
    have hi2 : κ₂ < (edgeList P).length := by omega
    have h1 : edgeSlope P (κ₁ + 1) = (edgeList P)[κ₁] := by
      simp only [edgeSlope, Nat.add_sub_cancel]
      exact List.getD_eq_getElem _ _ hi1
    have h2 : edgeSlope P (κ₂ + 1) = (edgeList P)[κ₂] := by
      simp only [edgeSlope, Nat.add_sub_cancel]
      exact List.getD_eq_getElem _ _ hi2
    rw [h1, h2]
    exact List.pairwise_iff_getElem.mp (edgeList_pairwise_gt P) κ₁ κ₂ hi1 hi2 hlt
  · have heq : κ₂ = numEdges P := by omega
    rw [heq, hlast]
    exact hpos (κ₁ + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- **Newton data: the slope intervals.** The lower ends of the open slope intervals are the
`q_{κ+1}`, `0 ≤ κ ≤ h_P`, each once; the interval with lower end `q_{κ+1}` has the upper end `q_κ`,
which is `⊤` (that is, `q_0 = ∞`) for `κ = 0`. -/
theorem newton_regions :
    regionLowers P = (Finset.range (numEdges P + 1)).image (fun κ => edgeSlope P (κ + 1)) ∧
      Set.InjOn (fun κ => edgeSlope P (κ + 1)) (Finset.range (numEdges P + 1) : Set ℕ) ∧
      upperSlope P (edgeSlope P 1) = ⊤ ∧
      ∀ κ, 1 ≤ κ → κ ≤ numEdges P → upperSlope P (edgeSlope P (κ + 1)) = (edgeSlope P κ : WithTop ℚ) := by
  have ⟨_, himg, _, _, hlast⟩ := newton_slopes P
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext q
    simp only [regionLowers, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro (rfl | hq)
      · exact ⟨numEdges P, Nat.lt_succ_self _, hlast⟩
      · rw [himg] at hq
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
        rw [Finset.mem_Icc] at hj
        exact ⟨j - 1, by omega, by congr 1; omega⟩
    · rintro ⟨κ, hκ, rfl⟩
      by_cases heq : κ = numEdges P
      · left
        rw [heq, hlast]
      · right
        rw [himg]
        exact Finset.mem_image.mpr ⟨κ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  · intro κ₁ hκ₁ κ₂ hκ₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at hκ₁ hκ₂
    rcases lt_trichotomy κ₁ κ₂ with hlt | rfl | hgt
    · exact absurd heq (edgeSlope_strictAnti P hlt (by omega)).ne'
    · rfl
    · exact absurd heq (edgeSlope_strictAnti P hgt (by omega)).ne
  · rw [upperSlope, Finset.min_eq_top, Finset.filter_eq_empty_iff]
    intro q hq
    rw [himg] at hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    rw [Finset.mem_Icc] at hj
    by_cases hj1 : j = 1
    · rw [hj1]
      exact lt_irrefl _
    · have hlt := edgeSlope_strictAnti P (κ₁ := 0) (κ₂ := j - 1) (by omega) (by omega)
      have hj' : j - 1 + 1 = j := by omega
      rw [hj'] at hlt
      exact not_lt_of_gt hlt
  · intro κ hκ1 hκ2
    have hqκ : edgeSlope P κ ∈ edgeSlopes P := by
      rw [himg]
      exact Finset.mem_image.mpr ⟨κ, Finset.mem_Icc.mpr ⟨hκ1, hκ2⟩, rfl⟩
    have hltκ : edgeSlope P (κ + 1) < edgeSlope P κ := by
      have h := edgeSlope_strictAnti P (κ₁ := κ - 1) (κ₂ := κ) (by omega) hκ2
      have hk : κ - 1 + 1 = κ := by omega
      rwa [hk] at h
    apply le_antisymm
    · exact upperSlope_le P hqκ hltκ
    · rw [upperSlope]
      apply Finset.le_min
      intro q hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hqE, hqgt⟩ := hq
      rw [himg] at hqE
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hqE
      rw [Finset.mem_Icc] at hj
      have hjle : j ≤ κ := by
        by_contra hgt
        push Not at hgt
        by_cases heq : j = κ + 1
        · rw [heq] at hqgt
          exact lt_irrefl _ hqgt
        · have h := edgeSlope_strictAnti P (κ₁ := κ) (κ₂ := j - 1) (by omega) (by omega)
          have hj' : j - 1 + 1 = j := by omega
          rw [hj'] at h
          exact not_lt_of_gt h hqgt
      by_cases heq : j = κ
      · rw [heq]
      · have h := edgeSlope_strictAnti P (κ₁ := j - 1) (κ₂ := κ - 1) (by omega) (by omega)
        have hj' : j - 1 + 1 = j := by omega
        have hk' : κ - 1 + 1 = κ := by omega
        rw [hj', hk'] at h
        exact WithTop.coe_le_coe.mpr h.le

/-- **Newton data: the vertices.** For `P ≠ 0`, the vertices `V_κ = (i_κ, j_κ)`, `0 ≤ κ ≤ h_P`, lie in
the support, and `i_0 > i_1 > ⋯ > i_{h_P}`, `j_0 < j_1 < ⋯ < j_{h_P}`. -/
theorem newton_vertices (hP : P ≠ 0) :
    (∀ κ ≤ numEdges P, vertex P κ ∈ P.support) ∧
      ∀ κ < numEdges P, vertex P (κ + 1) 0 < vertex P κ 0 ∧ vertex P κ 1 < vertex P (κ + 1) 1 := by
  have ⟨_, himg, _, _, _⟩ := newton_slopes P
  have ⟨hreg, _, _, hupper⟩ := newton_regions P
  constructor
  · intro κ _
    exact newtonFace_subset P _ (faceBase_mem P hP _)
  · intro κ hκ
    set q := edgeSlope P (κ + 1)
    have hqE : q ∈ edgeSlopes P := by
      rw [himg]
      exact Finset.mem_image.mpr ⟨κ + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hqpos : 0 < q := edgeSlopes_pos P hqE
    have ha_mem : edgeSlope P (κ + 2) ∈ regionLowers P := by
      rw [hreg]
      exact Finset.mem_image.mpr ⟨κ + 1, Finset.mem_range.mpr (by omega), rfl⟩
    have hup : upperSlope P (edgeSlope P (κ + 2)) = (q : WithTop ℚ) :=
      hupper (κ + 1) (by omega) (by omega)
    have htop_eq : faceTop P q = vertex P (κ + 1) :=
      faceTop_upperSlope P ha_mem hup
    have hbase_eq : faceBase P q = vertex P κ := rfl
    have hspec := faceStep_spec P (faceTop_mem P hP q)
    set d := faceStep P q (faceTop P q)
    have hd_pos : 0 < d := by
      dsimp only [d]
      rw [← edgePoly_natDegree]
      exact edgePoly_natDegree_pos P hqE
    have hp_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne'
    have h1 : faceTop P q 1 = faceBase P q 1 + d * q.den := hspec.1
    have h0 : faceBase P q 0 = faceTop P q 0 + d * q.num.natAbs := hspec.2
    rw [htop_eq, hbase_eq] at h1 h0
    have hmul0 : 0 < d * q.num.natAbs := Nat.mul_pos hd_pos hp_pos
    have hmul1 : 0 < d * q.den := Nat.mul_pos hd_pos q.pos
    omega

/-- **Newton data: the edges.** For `P ≠ 0` and `1 ≤ κ ≤ h_P`, with `q = q_κ = p/r` in lowest terms
and `d = deg Q_κ`:

* `d ≥ 1` and `V_κ − V_{κ−1} = d (−p, r)`;
* the form `L_κ = L_q` takes the value `m_κ` (`edgeLevel`) at `V_{κ−1}` and `V_κ`, `L_κ ≥ m_κ` on
  `S`, and the face of slope `q` is the set of points of `S` where `L_κ = m_κ`;
* `V_{κ−1}` and `V_κ` are the points of the face with the least and the largest `j`;
* the points of `S` on the edge are the points `V_{κ−1} + k(−p, r)`, `0 ≤ k ≤ d`, that lie in `S`. -/
theorem newton_edges (κ : ℕ) (hκ₁ : 1 ≤ κ) (hκ : κ ≤ numEdges P) :
    1 ≤ (edgePoly P (edgeSlope P κ)).natDegree ∧
      vertex P (κ - 1) 0 =
        vertex P κ 0 + (edgePoly P (edgeSlope P κ)).natDegree * (edgeSlope P κ).num.natAbs ∧
      vertex P κ 1 =
        vertex P (κ - 1) 1 + (edgePoly P (edgeSlope P κ)).natDegree * (edgeSlope P κ).den ∧
      edgeLevel P (edgeSlope P κ) = slopeWeight (edgeSlope P κ) (vertex P (κ - 1)) ∧
      edgeLevel P (edgeSlope P κ) = slopeWeight (edgeSlope P κ) (vertex P κ) ∧
      (∀ m ∈ P.support, edgeLevel P (edgeSlope P κ) ≤ slopeWeight (edgeSlope P κ) m) ∧
      newtonFace P (edgeSlope P κ) =
        P.support.filter (fun m => slopeWeight (edgeSlope P κ) m = edgeLevel P (edgeSlope P κ)) ∧
      faceBase P (edgeSlope P κ) = vertex P (κ - 1) ∧
      faceTop P (edgeSlope P κ) = vertex P κ ∧
      newtonFace P (edgeSlope P κ) =
        ((Finset.range ((edgePoly P (edgeSlope P κ)).natDegree + 1)).image (fun k =>
          expPt (vertex P (κ - 1) 0 - k * (edgeSlope P κ).num.natAbs)
            (vertex P (κ - 1) 1 + k * (edgeSlope P κ).den))).filter (· ∈ P.support) := by
  have ⟨_, himg, _, _, _⟩ := newton_slopes P
  have ⟨hreg, _, _, hupper⟩ := newton_regions P
  set q := edgeSlope P κ
  have hqE : q ∈ edgeSlopes P := by
    rw [himg]
    exact Finset.mem_image.mpr ⟨κ, Finset.mem_Icc.mpr ⟨hκ₁, hκ⟩, rfl⟩
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hqE).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
  have hbase_eq : faceBase P q = vertex P (κ - 1) := by
    simp only [vertex, Nat.sub_add_cancel hκ₁, q]
  have ha_mem : edgeSlope P (κ + 1) ∈ regionLowers P := by
    rw [hreg]
    exact Finset.mem_image.mpr ⟨κ, Finset.mem_range.mpr (by omega), rfl⟩
  have htop_eq : faceTop P q = vertex P κ :=
    faceTop_upperSlope P ha_mem (hupper κ hκ₁ hκ)
  have hdeg_pos : 1 ≤ (edgePoly P q).natDegree := edgePoly_natDegree_pos P hqE
  have hspec := faceStep_spec P (faceTop_mem P hP q)
  have hdeg : (edgePoly P q).natDegree = faceStep P q (faceTop P q) := edgePoly_natDegree P q
  have h0eq : vertex P (κ - 1) 0 = vertex P κ 0 + (edgePoly P q).natDegree * q.num.natAbs := by
    rw [hdeg, ← hbase_eq, ← htop_eq]
    exact hspec.2
  have h1eq : vertex P κ 1 = vertex P (κ - 1) 1 + (edgePoly P q).natDegree * q.den := by
    rw [hdeg, ← hbase_eq, ← htop_eq]
    exact hspec.1
  have hbaseF : faceBase P q ∈ newtonFace P q := faceBase_mem P hP q
  have htopF : faceTop P q ∈ newtonFace P q := faceTop_mem P hP q
  have hlev_base : edgeLevel P q = slopeWeight q (vertex P (κ - 1)) := by
    rw [edgeLevel, hbase_eq]
  have hlev_top : edgeLevel P q = slopeWeight q (vertex P κ) := by
    rw [edgeLevel, ← htop_eq]
    exact le_antisymm
      (slopeWeight_le_of_mem_newtonFace P hbaseF (newtonFace_subset P q htopF))
      (slopeWeight_le_of_mem_newtonFace P htopF (newtonFace_subset P q hbaseF))
  have hlev_le : ∀ m ∈ P.support, edgeLevel P q ≤ slopeWeight q m :=
    fun m hm => slopeWeight_le_of_mem_newtonFace P hbaseF hm
  have hface_filt : newtonFace P q =
      P.support.filter (fun m => slopeWeight q m = edgeLevel P q) := by
    ext m
    simp only [newtonFace, Finset.mem_filter]
    constructor
    · rintro ⟨hmS, hmMin⟩
      exact ⟨hmS, le_antisymm (hmMin _ (newtonFace_subset P q hbaseF)) (hlev_le m hmS)⟩
    · rintro ⟨hmS, hmeq⟩
      exact ⟨hmS, fun m' hm' => hmeq ▸ hlev_le m' hm'⟩
  have hface_img : newtonFace P q =
      ((Finset.range ((edgePoly P q).natDegree + 1)).image (fun k =>
        expPt (vertex P (κ - 1) 0 - k * q.num.natAbs)
          (vertex P (κ - 1) 1 + k * q.den))).filter (· ∈ P.support) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hm
      refine ⟨⟨faceStep P q m, ?_, ?_⟩, newtonFace_subset P q hm⟩
      · rw [hdeg]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.sub_le_sub_right (le_faceTop P hm) _))
      · obtain ⟨h1, h0⟩ := faceStep_spec P hm
        rw [hbase_eq] at h1 h0
        apply exp_ext
        · simp only [expPt_zero]
          omega
        · simp only [expPt_one]
          exact h1.symm
    · rintro ⟨⟨k, hk, rfl⟩, hmS⟩
      rw [hface_filt, Finset.mem_filter]
      refine ⟨hmS, ?_⟩
      have hk_le : k * q.num.natAbs ≤ vertex P (κ - 1) 0 := by
        have hk' : k ≤ (edgePoly P q).natDegree := Nat.lt_succ_iff.mp hk
        calc k * q.num.natAbs
            ≤ (edgePoly P q).natDegree * q.num.natAbs := Nat.mul_le_mul_right _ hk'
          _ ≤ vertex P (κ - 1) 0 := by omega
      rw [hlev_base]
      unfold slopeWeight
      simp only [expPt_zero, expPt_one]
      zify [hk_le]
      ring
  exact ⟨hdeg_pos, h0eq, h1eq, hlev_base, hlev_top, hlev_le, hface_filt,
    hbase_eq, htop_eq, hface_img⟩

/-- **Newton data: the edge polynomials.** For `P ≠ 0` and `1 ≤ κ ≤ h_P`, with `q = q_κ = p/r` and
`d = deg Q_κ`: the coefficient of `Y^k` in `Q_κ` is `c_{V_{κ−1} + k(−p, r)}` for `0 ≤ k ≤ d` (zero
off the support), `Q_κ(0) = c_{κ−1} ≠ 0`, the leading coefficient of `Q_κ` is `c_κ`, and the roots
of `Q_κ` lie in `ℂ^×`. -/
theorem newton_edgePoly (κ : ℕ) (hκ₁ : 1 ≤ κ) (hκ : κ ≤ numEdges P) :
    (∀ k ≤ (edgePoly P (edgeSlope P κ)).natDegree,
        (edgePoly P (edgeSlope P κ)).coeff k =
          P.coeff (expPt (vertex P (κ - 1) 0 - k * (edgeSlope P κ).num.natAbs)
            (vertex P (κ - 1) 1 + k * (edgeSlope P κ).den))) ∧
      (edgePoly P (edgeSlope P κ)).coeff 0 = P.coeff (vertex P (κ - 1)) ∧
      P.coeff (vertex P (κ - 1)) ≠ 0 ∧
      (edgePoly P (edgeSlope P κ)).leadingCoeff = P.coeff (vertex P κ) ∧
      ∀ c ∈ (edgePoly P (edgeSlope P κ)).roots, c ≠ 0 := by
  have ⟨_, _, _, _, _, _, _, hbase_eq, htop_eq, hface_img⟩ := newton_edges P κ hκ₁ hκ
  set q := edgeSlope P κ
  have ⟨_, himg, _, _, _⟩ := newton_slopes P
  have hqE : q ∈ edgeSlopes P := by
    rw [himg]
    exact Finset.mem_image.mpr ⟨κ, Finset.mem_Icc.mpr ⟨hκ₁, hκ⟩, rfl⟩
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hqE).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    set m := expPt (vertex P (κ - 1) 0 - k * q.num.natAbs) (vertex P (κ - 1) 1 + k * q.den)
    by_cases hmS : m ∈ P.support
    · have hmF : m ∈ newtonFace P q := by
        rw [hface_img, Finset.mem_filter]
        exact ⟨Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩, hmS⟩
      have hstep : faceStep P q m = k := by
        simp only [faceStep, hbase_eq, m, expPt_one, Nat.add_sub_cancel_left]
        exact Nat.mul_div_cancel k q.pos
      rw [← hstep, edgePoly_coeff P hmF]
    · rw [MvPolynomial.notMem_support_iff.mp hmS]
      rw [edgePoly, Polynomial.finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro m' hm'
      have hne : faceStep P q m' ≠ k := by
        intro heq
        obtain ⟨h1, h0⟩ := faceStep_spec P hm'
        rw [hbase_eq, heq] at h1 h0
        have hm'_eq : m' = m := by
          apply exp_ext
          · simp only [m, expPt_zero]
            omega
          · simp only [m, expPt_one]
            exact h1
        exact hmS (hm'_eq ▸ newtonFace_subset P q hm')
      simp only [Polynomial.coeff_monomial, hne, ↓reduceIte]
  · rw [edgePoly_coeff_zero, hbase_eq]
  · rw [← hbase_eq]
    exact MvPolynomial.mem_support_iff.mp (newtonFace_subset P q (faceBase_mem P hP q))
  · rw [edgePoly_leadingCoeff, htop_eq]
  · exact fun c hc => edgePoly_root_ne_zero P q hc

/-- **Newton data: the two unbounded faces.** For `P ≠ 0`: `j ≥ j_0` on `S`, and the points of `S`
with `j = j_0` lie on the horizontal half-line from `V_0`; `i ≥ i_{h_P}` on `S`, and the points of
`S` with `i = i_{h_P}` lie on the vertical half-line from `V_{h_P}`. -/
theorem newton_halfLines :
    (∀ m ∈ P.support, vertex P 0 1 ≤ m 1 ∧ (m 1 = vertex P 0 1 → vertex P 0 0 ≤ m 0)) ∧
      ∀ m ∈ P.support, vertex P (numEdges P) 0 ≤ m 0 ∧
        (m 0 = vertex P (numEdges P) 0 → vertex P (numEdges P) 1 ≤ m 1) := by
  have ⟨_, _, _, _, hlast⟩ := newton_slopes P
  have ⟨hreg, _, htop, _⟩ := newton_regions P
  constructor
  · intro m hm
    have hmem : edgeSlope P 1 ∈ regionLowers P := by
      rw [hreg]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩
    exact faceBase_top P hmem htop hm
  · intro m hm
    have hv : vertex P (numEdges P) = faceBase P 0 := by
      simp only [vertex, hlast]
    rw [hv]
    exact faceBase_zero P hm

/-- **Newton data: the vertex of a slope interval.** For `P ≠ 0`, `0 ≤ κ ≤ h_P` and a rational
slope `s` in the open interval `(q_{κ+1}, q_κ)` (with `q_0 = ∞`, `q_{h_P+1} = 0`), the vertex `V_κ`
is the only point of `S` at which `L_s` is minimal. -/
theorem newton_face_region (hP : P ≠ 0) (κ : ℕ) (hκ : κ ≤ numEdges P) (s : ℚ)
    (hlo : edgeSlope P (κ + 1) < s) (hhi : κ = 0 ∨ s < edgeSlope P κ) :
    newtonFace P s = {vertex P κ} := by
  have ⟨hreg, _, htop, hupper⟩ := newton_regions P
  have ha : edgeSlope P (κ + 1) ∈ regionLowers P := by
    rw [hreg]
    exact Finset.mem_image.mpr ⟨κ, Finset.mem_range.mpr (Nat.lt_succ_of_le hκ), rfl⟩
  have hsb : (s : WithTop ℚ) < upperSlope P (edgeSlope P (κ + 1)) := by
    rcases hhi with rfl | hlt
    · rw [htop]
      exact WithTop.coe_lt_top s
    · by_cases h0 : κ = 0
      · subst h0
        rw [htop]
        exact WithTop.coe_lt_top s
      · rw [hupper κ (by omega) hκ]
        exact WithTop.coe_lt_coe.mpr hlt
  exact newtonFace_of_mem_interval P hP ha hlo hsb

/-- **Example after the Newton data: `G^N + F^M`.** For `P = G^N + F^M`: `h_P = 1`, `V_0 = (N, 0)`,
`V_1 = (0, M)`, `q_1 = N/M`, `d_1 = gcd(N, M)` and `Q_1 = 1 + Y^{d_1}`. -/
theorem newton_example_sumPow (N M : ℕ+) :
    edgeSlopes (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ) =
        {(N : ℚ) / M} ∧
      numEdges (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ) = 1 ∧
      edgeSlope (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ) 1 =
        (N : ℚ) / M ∧
      vertex (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ) 0 =
        expPt N 0 ∧
      vertex (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ) 1 =
        expPt 0 M ∧
      edgePoly (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ)
          ((N : ℚ) / M) = 1 + Polynomial.X ^ Nat.gcd N M ∧
      (edgePoly (MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ) : MvPolynomial (Fin 2) ℂ)
          ((N : ℚ) / M)).natDegree = Nat.gcd N M := by
  set Q : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ (N : ℕ) + MvPolynomial.X 1 ^ (M : ℕ)
  set m₀ : Fin 2 →₀ ℕ := expPt (N : ℕ) 0
  set m₁ : Fin 2 →₀ ℕ := expPt 0 (M : ℕ)
  set q₀ : ℚ := (N : ℚ) / (M : ℚ)
  have hNpos : 0 < (N : ℕ) := N.pos
  have hMpos : 0 < (M : ℕ) := M.pos
  have hm_ne : m₀ ≠ m₁ := by
    intro h
    have h0 := congrFun (congrArg DFunLike.coe h) 0
    simp only [m₀, m₁, expPt_zero] at h0
    omega
  have hQ_eq : Q = MvPolynomial.monomial m₀ 1 + MvPolynomial.monomial m₁ 1 := by
    dsimp only [Q]
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial]
    have hs0 : Finsupp.single (0 : Fin 2) (N : ℕ) = m₀ := by
      apply exp_ext
      · simp [m₀]
      · simp [m₀]
    have hs1 : Finsupp.single (1 : Fin 2) (M : ℕ) = m₁ := by
      apply exp_ext
      · simp [m₁]
      · simp [m₁]
    rw [hs0, hs1]
  have hcoeff : ∀ m, Q.coeff m = (if m₀ = m then (1 : ℂ) else 0) + (if m₁ = m then 1 else 0) := by
    intro m
    rw [hQ_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  have hsupp : Q.support = {m₀, m₁} := by
    ext m
    rw [MvPolynomial.mem_support_iff, hcoeff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h0 : m = m₀
    · subst h0
      simp [hm_ne.symm]
    · by_cases h1 : m = m₁
      · subst h1
        simp [hm_ne]
      · simp [h0, h1, Ne.symm h0, Ne.symm h1]
  have hQ_ne : Q ≠ 0 := by
    intro h
    have : m₀ ∈ Q.support := by rw [hsupp]; exact Finset.mem_insert_self _ _
    rw [h, MvPolynomial.support_zero] at this
    exact Finset.notMem_empty _ this
  have hq₀_pos : 0 < q₀ := div_pos (Nat.cast_pos.mpr hNpos) (Nat.cast_pos.mpr hMpos)
  have hwt_iff : ∀ {q : ℚ}, 0 ≤ q → (slopeWeight q m₀ = slopeWeight q m₁ ↔ q = q₀) := by
    intro q hq
    rw [slopeWeight_eq_iff hq]
    simp only [m₀, m₁, expPt_zero, expPt_one, Nat.cast_zero, mul_zero, add_zero, zero_add]
    have hMne : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
    dsimp only [q₀]
    rw [eq_div_iff hMne]
    exact eq_comm
  have hface_q₀ : newtonFace Q q₀ = {m₀, m₁} := by
    have hweq : slopeWeight q₀ m₀ = slopeWeight q₀ m₁ := (hwt_iff hq₀_pos.le).mpr rfl
    ext m
    simp only [newtonFace, Finset.mem_filter, hsupp, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · intro hm
      refine ⟨hm, fun m' hm' => ?_⟩
      rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl <;> simp [hweq]
  have hedges : edgeSlopes Q = {q₀} := by
    ext q
    rw [mem_edgeSlopes, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, hcard⟩
      have hm₀F : m₀ ∈ newtonFace Q q := by
        by_contra hnot
        have hsub : newtonFace Q q ⊆ {m₁} := by
          intro x hx
          have hxS := newtonFace_subset Q q hx
          rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl
          · exact absurd hx hnot
          · exact Finset.mem_singleton_self _
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        omega
      have hm₁F : m₁ ∈ newtonFace Q q := by
        by_contra hnot
        have hsub : newtonFace Q q ⊆ {m₀} := by
          intro x hx
          have hxS := newtonFace_subset Q q hx
          rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hxS
          rcases hxS with rfl | rfl
          · exact Finset.mem_singleton_self _
          · exact absurd hx hnot
        have hle := Finset.card_le_card hsub
        simp only [Finset.card_singleton] at hle
        omega
      have hweq : slopeWeight q m₀ = slopeWeight q m₁ :=
        le_antisymm
          (slopeWeight_le_of_mem_newtonFace Q hm₀F (newtonFace_subset Q q hm₁F))
          (slopeWeight_le_of_mem_newtonFace Q hm₁F (newtonFace_subset Q q hm₀F))
      exact (hwt_iff hq.le).mp hweq
    · rintro rfl
      refine ⟨hq₀_pos, ?_⟩
      rw [hface_q₀, Finset.card_pair hm_ne]
      omega
  have hnum : numEdges Q = 1 := by
    rw [numEdges, hedges, Finset.card_singleton]
  have hslope1 : edgeSlope Q 1 = q₀ := by
    simp only [edgeSlope, edgeList, hedges, Finset.sort_singleton]
    rfl
  have hbase_q₀ : faceBase Q q₀ = m₀ := by
    have hm₀F : m₀ ∈ newtonFace Q q₀ := by rw [hface_q₀]; exact Finset.mem_insert_self _ _
    have hle := faceBase_le Q hm₀F
    have h1 : faceBase Q q₀ 1 = m₀ 1 := by
      simp only [m₀, expPt_one] at hle ⊢
      omega
    exact eq_of_mem_newtonFace Q (faceBase_mem Q hQ_ne q₀) hm₀F h1
  have htop_q₀ : faceTop Q q₀ = m₁ := by
    have hm₁F : m₁ ∈ newtonFace Q q₀ := by
      rw [hface_q₀]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hle := le_faceTop Q hm₁F
    have hmem := faceTop_mem Q hQ_ne q₀
    rw [hface_q₀, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · rw [h] at hle
      simp only [m₀, m₁, expPt_one] at hle
      omega
    · exact h
  have hv0 : vertex Q 0 = m₀ := by
    simp only [vertex, Nat.zero_add, hslope1, hbase_q₀]
  have hv1 : vertex Q 1 = m₁ := by
    have hne1 := (newton_edges Q 1 le_rfl (by omega)).2.2.2.2.2.2.2.2.1
    rw [hslope1, htop_q₀] at hne1
    exact hne1.symm
  have hstep1 : faceStep Q q₀ m₁ = Nat.gcd N M := by
    have hm₁F : m₁ ∈ newtonFace Q q₀ := by
      rw [hface_q₀]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    obtain ⟨h1, h0⟩ := faceStep_spec Q hm₁F
    rw [hbase_q₀] at h1 h0
    simp only [m₀, m₁, expPt_zero, expPt_one, zero_add] at h1 h0
    calc faceStep Q q₀ m₁
        = faceStep Q q₀ m₁ * 1 := (Nat.mul_one _).symm
      _ = faceStep Q q₀ m₁ * Nat.gcd q₀.num.natAbs q₀.den := by rw [q₀.reduced]
      _ = Nat.gcd (faceStep Q q₀ m₁ * q₀.num.natAbs) (faceStep Q q₀ m₁ * q₀.den) :=
          (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd N M := by rw [← h0, ← h1]
  have hpoly : edgePoly Q q₀ = 1 + Polynomial.X ^ Nat.gcd N M := by
    rw [edgePoly, hface_q₀, Finset.sum_pair hm_ne]
    have hstep0 : faceStep Q q₀ m₀ = 0 := by
      rw [← hbase_q₀]
      simp [faceStep]
    have hc0 : Q.coeff m₀ = 1 := by simp [hcoeff, hm_ne.symm]
    have hc1 : Q.coeff m₁ = 1 := by simp [hcoeff, hm_ne]
    rw [hstep0, hstep1, hc0, hc1, Polynomial.monomial_zero_left, map_one,
      Polynomial.monomial_one_right_eq_X_pow]
  have hdeg : (edgePoly Q q₀).natDegree = Nat.gcd N M := by
    rw [edgePoly_natDegree, htop_q₀, hstep1]
  exact ⟨hedges, hnum, hslope1, hv0, hv1, hpoly, hdeg⟩

end NewtonTree.Section3
