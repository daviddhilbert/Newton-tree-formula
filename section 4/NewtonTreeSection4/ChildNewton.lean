import NewtonTreeSection4.ChildPoly

/-! # Section 4: the Newton polygon of the polynomial of the substitution (Lemma 4.2 (c))

For an edge slope `q` of `P`, `c ∈ ℂ` and the polynomial `P_1 = childPoly P q c` of `ChildPoly`, with
`m = m_q` the value of `L_q` on the edge and, when `c` is a root of the edge polynomial `Q` of slope `q`,
`μ` its multiplicity:

* `partDegF Q k`, the sum of the terms of `Q` of degree `k` in the second variable;
* `lemma_4_2_c_constantCoeff`: `P_1(0, 0) = 0`;
* `lemma_4_2_c_lowest`: the terms of `P_1` have degree at least `m` in `F_1`, and those of degree `m`
  sum to `c^{k_0} F_1^m (c + G_1)^{k_1} Q(c + G_1)` for some `k_1 ≥ 0`;
* `lemma_4_2_c_ne_zero`: `P_1 ≠ 0`;
* `lemma_4_2_c_vertex`: the first vertex `V_0` of the Newton polygon of `P_1` is `(μ, m)`;
* `lemma_4_2_c_edges`: the sum over the edges of `P_1` of `d' p'` (the decrease of the exponent of
  `G_1` along the edge) is at most `μ`;
* `lemma_4_2_c_mult`: every root of every edge polynomial of `P_1` has multiplicity at most `μ`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section4

open Classical
open NewtonTree.Section3

variable (P : MvPolynomial (Fin 2) ℂ)

/-- The sum of the terms of `Q` of degree `k` in the second variable. -/
def partDegF (Q : MvPolynomial (Fin 2) ℂ) (k : ℕ) : MvPolynomial (Fin 2) ℂ :=
  ∑ e ∈ Q.support.filter (fun e => e 1 = k), MvPolynomial.monomial e (Q.coeff e)

private theorem ne_zero_of_mem_edgeSlopes {q : ℚ} (hq : q ∈ edgeSlopes P) : P ≠ 0 := by
  have hcard := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  exact MvPolynomial.support_nonempty.mp ⟨m, newtonFace_subset P q hm⟩

private theorem weight_second (e : Fin 2 →₀ ℕ) : Finsupp.weight ![0, 1] e = e 1 := by
  rw [Finsupp.weight_eq_sum, Fin.sum_univ_two]
  change e 0 • (0 : ℕ) + e 1 • (1 : ℕ) = e 1
  simp

private theorem partDegF_eq_weightedHomogeneousComponent
    (Q : MvPolynomial (Fin 2) ℂ) (k : ℕ) :
    partDegF Q k = MvPolynomial.weightedHomogeneousComponent ![0, 1] k Q := by
  rw [MvPolynomial.weightedHomogeneousComponent_apply]
  simp only [partDegF, weight_second]

private theorem coeff_partDegF (Q : MvPolynomial (Fin 2) ℂ) (k : ℕ) (e : Fin 2 →₀ ℕ) :
    (partDegF Q k).coeff e = if e 1 = k then Q.coeff e else 0 := by
  rw [partDegF_eq_weightedHomogeneousComponent, MvPolynomial.coeff_weightedHomogeneousComponent,
    weight_second]

private theorem partDegF_childPoly (q : ℚ) (c : ℂ) (k : ℕ) :
    partDegF (childPoly P q c) k = MvPolynomial.C (c ^ childShift P q) *
      ∑ m ∈ P.support.filter (fun m => slopeWeight q m = k),
        MvPolynomial.C (P.coeff m) * MvPolynomial.X 1 ^ slopeWeight q m *
          (MvPolynomial.C c + MvPolynomial.X 0) ^ (uExp q m - childShift P q).toNat := by
  let w : Fin 2 → ℕ := ![0, 1]
  have hG : MvPolynomial.IsWeightedHomogeneous w
      (MvPolynomial.C c + MvPolynomial.X 0) 0 :=
    (MvPolynomial.isWeightedHomogeneous_C w c).add (MvPolynomial.isWeightedHomogeneous_X ℂ w 0)
  have hF : MvPolynomial.IsWeightedHomogeneous w (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) 1 :=
    MvPolynomial.isWeightedHomogeneous_X ℂ w 1
  rw [partDegF_eq_weightedHomogeneousComponent, childPoly,
    MvPolynomial.weightedHomogeneousComponent_C_mul, map_sum, Finset.sum_filter]
  refine congrArg (MvPolynomial.C (c ^ childShift P q) * ·) (Finset.sum_congr rfl ?_)
  intro m _
  have hterm : MvPolynomial.IsWeightedHomogeneous w
      (MvPolynomial.C (P.coeff m) * MvPolynomial.X 1 ^ slopeWeight q m *
        (MvPolynomial.C c + MvPolynomial.X 0) ^ (uExp q m - childShift P q).toNat)
      (slopeWeight q m) := by
    simpa only [Nat.nsmul_eq_mul, mul_one, mul_zero, add_zero] using
      (((hF.pow (slopeWeight q m)).C_mul (P.coeff m)).mul
        (hG.pow (uExp q m - childShift P q).toNat))
  rw [MvPolynomial.weightedHomogeneousComponent_of_mem hterm]
  simp only [eq_comm (a := k) (b := slopeWeight q m)]

private theorem childExponent_eq_of_mem_newtonFace {q : ℚ} (hq : q ∈ edgeSlopes P)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ newtonFace P q) :
    (uExp q m - childShift P q).toNat =
      (uExp q (faceBase P q) - childShift P q).toNat + faceStep P q m := by
  obtain ⟨h1, h0⟩ := faceStep_spec P hm
  have h1' : (m 1 : ℤ) = (faceBase P q 1 : ℤ) + (faceStep P q m : ℤ) * q.den := by
    exact_mod_cast h1
  have h0' : (faceBase P q 0 : ℤ) = (m 0 : ℤ) + (faceStep P q m : ℤ) * q.num.natAbs := by
    exact_mod_cast h0
  have hu : uExp q m = uExp q (faceBase P q) + (faceStep P q m : ℤ) := by
    have hb := (slope_bezout (edgeSlopes_pos P hq)).1
    unfold uExp
    linear_combination (slopeA q : ℤ) * h1' + slopeB q * h0' + (faceStep P q m : ℤ) * hb
  have hbase := faceBase_mem P (ne_zero_of_mem_edgeSlopes P hq) q
  have hshift := childShift_le P (q := q) (newtonFace_subset P q hbase)
  rw [hu, ← sub_add_eq_add_sub, Int.toNat_add_nat (sub_nonneg.mpr hshift)]

/-- **Lemma 4.2 (c), no constant term.** For an edge slope `q` of `P` and any `c`, `P_1(0, 0) = 0`. -/
theorem lemma_4_2_c_constantCoeff {q : ℚ} (hq : q ∈ edgeSlopes P) (c : ℂ) :
    MvPolynomial.constantCoeff (childPoly P q c) = 0 := by
  have hp : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr (edgeSlopes_pos P hq)).ne'
  have weight_pos {m : Fin 2 →₀ ℕ} (hm : m ≠ 0) : 0 < slopeWeight q m := by
    have hcoord : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra! h
      apply hm
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hcoord with hi | hj
    · exact (Nat.mul_pos q.pos (Nat.pos_of_ne_zero hi)).trans_le (Nat.le_add_right _ _)
    · exact (Nat.mul_pos hp (Nat.pos_of_ne_zero hj)).trans_le (Nat.le_add_left _ _)
  have hzero : (0 : Fin 2 →₀ ℕ) ∉ P.support := by
    intro hz
    have hsub : newtonFace P q ⊆ {0} := by
      intro m hm
      have hle := slopeWeight_le_of_mem_newtonFace P hm hz
      simp only [slopeWeight, Finsupp.zero_apply, mul_zero, add_zero] at hle
      exact Finset.mem_singleton.mpr (by
        by_contra hne
        exact (not_lt_of_ge hle) (weight_pos hne))
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    exact (not_lt_of_ge hle) ((mem_edgeSlopes P).mp hq).2
  unfold childPoly
  rw [map_mul, map_sum, mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro m hm
  have hpos := weight_pos (fun he => hzero (he ▸ hm))
  simp only [map_mul, map_pow, MvPolynomial.constantCoeff_X, zero_pow hpos.ne', mul_zero, zero_mul]

/-- **Lemma 4.2 (c), the terms of least degree in `F_1`.** For an edge slope `q` of `P` and any `c`,
every term of `P_1` has degree at least `m_q` in `F_1`, and the terms of degree `m_q` sum to
`c^{k_0} F_1^{m_q} (c + G_1)^{k_1} Q_q(c + G_1)` for some `k_1 ≥ 0`, where `Q_q` is the edge
polynomial. -/
theorem lemma_4_2_c_lowest {q : ℚ} (hq : q ∈ edgeSlopes P) (c : ℂ) :
    (∀ e ∈ (childPoly P q c).support, edgeLevel P q ≤ e 1) ∧
      ∃ k₁ : ℕ, partDegF (childPoly P q c) (edgeLevel P q) =
        MvPolynomial.C (c ^ childShift P q) * MvPolynomial.X 1 ^ edgeLevel P q *
          (MvPolynomial.C c + MvPolynomial.X 0) ^ k₁ *
          Polynomial.aeval (MvPolynomial.C c + MvPolynomial.X 0) (edgePoly P q) := by
  have hbase := faceBase_mem P (ne_zero_of_mem_edgeSlopes P hq) q
  have hbaseS := newtonFace_subset P q hbase
  have hmin {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : edgeLevel P q ≤ slopeWeight q m :=
    slopeWeight_le_of_mem_newtonFace P hbase hm
  constructor
  · intro e he
    by_contra! hlt
    have hfilter : P.support.filter (fun m => slopeWeight q m = e 1) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hmS, hweight⟩ := Finset.mem_filter.mp hm
      have hle := hmin hmS
      rw [hweight] at hle
      exact (not_lt_of_ge hle) hlt
    have hzero : partDegF (childPoly P q c) (e 1) = 0 := by
      rw [partDegF_childPoly, hfilter, Finset.sum_empty, mul_zero]
    have hz := congrArg (fun Q : MvPolynomial (Fin 2) ℂ => Q.coeff e) hzero
    rw [coeff_partDegF, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at hz
    exact MvPolynomial.mem_support_iff.mp he hz
  · have hface : newtonFace P q = P.support.filter (fun m => slopeWeight q m = edgeLevel P q) := by
      ext m
      simp only [newtonFace, Finset.mem_filter]
      constructor
      · rintro ⟨hm, h⟩
        exact ⟨hm, le_antisymm (h _ hbaseS) (hmin hm)⟩
      · rintro ⟨hm, h⟩
        exact ⟨hm, fun m' hm' => h.trans_le (hmin hm')⟩
    refine ⟨(uExp q (faceBase P q) - childShift P q).toNat, ?_⟩
    rw [partDegF_childPoly, ← hface, edgePoly, map_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := hm
    rw [hface, Finset.mem_filter] at hm'
    rw [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, hm'.2,
      childExponent_eq_of_mem_newtonFace P hq hm, pow_add]
    ac_rfl

private theorem aeval_C_add_X_injective (c : ℂ) :
    Function.Injective
      (Polynomial.aeval (R := ℂ) (MvPolynomial.C c + MvPolynomial.X (0 : Fin 2))) := by
  let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval ![Polynomial.X - Polynomial.C c, 0]
  have hvalue : ev (MvPolynomial.C c + MvPolynomial.X 0) = Polynomial.X := by
    calc
      ev (MvPolynomial.C c + MvPolynomial.X 0) =
          Polynomial.C c + (Polynomial.X - Polynomial.C c) := by simp [ev]
      _ = Polynomial.X := by abel
  refine Function.LeftInverse.injective (g := ev) (fun Q => ?_)
  rw [← Polynomial.aeval_algHom_apply ev, hvalue, Polynomial.aeval_X_left_apply]

private theorem constantCoeff_aeval_C_add_X (c : ℂ) (Q : Polynomial ℂ) :
    MvPolynomial.constantCoeff (Polynomial.aeval (MvPolynomial.C c + MvPolynomial.X (0 : Fin 2)) Q) =
      Q.eval c := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, MvPolynomial.constantCoeff_comp_algebraMap,
    map_add, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, add_zero,
    Polynomial.eval₂_id]

/-- **Lemma 4.2 (c), `P_1 ≠ 0`.** For an edge slope `q` of `P` and a root `c` of its edge polynomial,
`P_1 ≠ 0`. -/
theorem lemma_4_2_c_ne_zero {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).IsRoot c) :
    childPoly P q c ≠ 0 := by
  have hQ := edgePoly_ne_zero P (ne_zero_of_mem_edgeSlopes P hq) q
  have hc₀ := edgePoly_root_ne_zero P q ((Polynomial.mem_roots hQ).mpr hc)
  obtain ⟨k, hpart⟩ := (lemma_4_2_c_lowest P hq c).2
  have htranslated :
      Polynomial.aeval (MvPolynomial.C c + MvPolynomial.X (0 : Fin 2)) (edgePoly P q) ≠ 0 := by
    intro h
    apply hQ
    apply aeval_C_add_X_injective c
    simpa only [map_zero] using h
  have hbase : (MvPolynomial.C c + MvPolynomial.X (0 : Fin 2)) ≠ 0 := by
    intro h
    apply hc₀
    simpa only [map_add, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, add_zero,
      map_zero] using congrArg (MvPolynomial.constantCoeff : MvPolynomial (Fin 2) ℂ →+* ℂ) h
  have hscale : (MvPolynomial.C (c ^ childShift P q) : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (zpow_ne_zero _ hc₀)
  have hvar : (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ) ≠ 0 :=
    MvPolynomial.X_ne_zero _
  intro hzero
  have hpart_zero : partDegF (childPoly P q c) (edgeLevel P q) = 0 := by
    rw [hzero]
    simp [partDegF]
  exact (mul_ne_zero
    (mul_ne_zero (mul_ne_zero hscale (pow_ne_zero _ hvar)) (pow_ne_zero _ hbase))
    htranslated) (hpart.symm.trans hpart_zero)

/-- **Lemma 4.2 (c), the first vertex.** For an edge slope `q` of `P` and a root `c` of multiplicity
`μ` of its edge polynomial, the first vertex `V_0` of the Newton polygon of `P_1` is `(μ, m_q)`. -/
theorem lemma_4_2_c_vertex {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).IsRoot c) :
    vertex (childPoly P q c) 0 = expPt ((edgePoly P q).rootMultiplicity c) (edgeLevel P q) := by
  obtain ⟨hmin, k, hlowest⟩ := lemma_4_2_c_lowest P hq c
  let Q := edgePoly P q
  let μ := Q.rootMultiplicity c
  let m := edgeLevel P q
  let A : MvPolynomial (Fin 2) ℂ := MvPolynomial.C c + MvPolynomial.X 0
  let d := expPt μ m
  change partDegF (childPoly P q c) m =
    MvPolynomial.C (c ^ childShift P q) * MvPolynomial.X 1 ^ m * A ^ k *
      Polynomial.aeval A Q at hlowest
  have hQ : Q ≠ 0 := edgePoly_ne_zero P (ne_zero_of_mem_edgeSlopes P hq) q
  have hc₀ := edgePoly_root_ne_zero P q ((Polynomial.mem_roots hQ).mpr hc)
  obtain ⟨R, hR, hRdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ c
  have hR₀ : R.eval c ≠ 0 := fun h => hRdvd (Polynomial.dvd_iff_isRoot.mpr h)
  have hA : Polynomial.aeval A Q = MvPolynomial.X 0 ^ μ * Polynomial.aeval A R := by
    have h := congrArg (Polynomial.aeval A) hR
    simpa only [map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      MvPolynomial.algebraMap_eq, A, add_sub_cancel_left] using h
  let B : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (c ^ childShift P q) * A ^ k * Polynomial.aeval A R
  have hB : MvPolynomial.constantCoeff B ≠ 0 := by
    simp only [B, map_mul, map_pow, A, map_add, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X, add_zero, constantCoeff_aeval_C_add_X]
    exact mul_ne_zero (mul_ne_zero (zpow_ne_zero _ hc₀) (pow_ne_zero _ hc₀)) hR₀
  have hexp : Finsupp.single (0 : Fin 2) μ + Finsupp.single (1 : Fin 2) m = d := by
    ext i
    fin_cases i <;> simp [d]
  have hmonomial :
      (MvPolynomial.X 0 ^ μ * MvPolynomial.X 1 ^ m : MvPolynomial (Fin 2) ℂ) =
        MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, hexp]
  have hfactor : partDegF (childPoly P q c) m = MvPolynomial.monomial d 1 * B := by
    rw [hlowest, hA, ← hmonomial]
    dsimp only [B]
    ac_rfl
  have hcoeff (e : Fin 2 →₀ ℕ) (he : e 1 = m) :
      (childPoly P q c).coeff e = (MvPolynomial.monomial d 1 * B).coeff e := by
    rw [← hfactor, coeff_partDegF, ite_eq_left he]
  have hd1 : d 1 = m := expPt_one μ m
  have hdS : d ∈ (childPoly P q c).support := by
    have hfirst : (MvPolynomial.monomial d 1 * B).coeff d = MvPolynomial.constantCoeff B := by
      simpa only [add_zero, one_mul, MvPolynomial.constantCoeff_eq] using
        MvPolynomial.coeff_monomial_mul (0 : Fin 2 →₀ ℕ) d (1 : ℂ) B
    rwa [MvPolynomial.mem_support_iff, hcoeff d hd1, hfirst]
  have hmin₀ (e : Fin 2 →₀ ℕ) (heS : e ∈ (childPoly P q c).support) (he : e 1 = m) :
      d 0 ≤ e 0 := by
    by_contra! h
    have hnot : ¬ d ≤ e := fun hle => (not_le_of_gt h) (Finsupp.le_def.mp hle 0)
    have hn := MvPolynomial.mem_support_iff.mp heS
    rw [hcoeff e he, MvPolynomial.coeff_monomial_mul', ite_eq_right hnot] at hn
    exact hn rfl
  let V := vertex (childPoly P q c) 0
  change V = d
  have hvS : V ∈ (childPoly P q c).support :=
    (newton_vertices _ (lemma_4_2_c_ne_zero P hq hc)).1 0 (Nat.zero_le _)
  have hV := (newton_halfLines (childPoly P q c)).1 d hdS
  have hV1 : V 1 = d 1 := le_antisymm hV.1 (by rw [hd1]; exact hmin V hvS)
  have hV0 : V 0 = d 0 := le_antisymm (hV.2 hV1.symm) (hmin₀ V hvS (hV1.trans hd1))
  ext i
  fin_cases i
  · exact hV0
  · exact hV1

/-- **Lemma 4.2 (c), the edges of `P_1`.** For an edge slope `q` of `P` and a root `c` of multiplicity
`μ` of its edge polynomial, the sum over the edges of `P_1`, of slope `q' = p'/r'` and edge polynomial
of degree `d'`, of `d' p'` is at most `μ`. -/
theorem lemma_4_2_c_edges {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).IsRoot c) :
    ∑ q' ∈ edgeSlopes (childPoly P q c),
        (edgePoly (childPoly P q c) q').natDegree * q'.num.natAbs ≤
      (edgePoly P q).rootMultiplicity c := by
  let Q := childPoly P q c
  have hslopes := (newton_slopes Q).2.1
  have hinj : Set.InjOn (edgeSlope Q) ↑(Finset.Icc 1 (numEdges Q)) := by
    apply Finset.injOn_of_card_image_eq
    rw [← hslopes, Nat.card_Icc, Nat.add_sub_cancel, numEdges]
  let decrease (κ : ℕ) :=
    (edgePoly Q (edgeSlope Q κ)).natDegree * (edgeSlope Q κ).num.natAbs
  have hsum (n : ℕ) (hn : n ≤ numEdges Q) :
      vertex Q n 0 + ∑ κ ∈ Finset.Icc 1 n, decrease κ = vertex Q 0 0 := by
    induction n with
    | zero => rw [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, add_zero]
    | succ n ih =>
      have hindex : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      rw [Finset.sum_Icc_succ_top hindex]
      have hstep : vertex Q n 0 = vertex Q (n + 1) 0 + decrease (n + 1) :=
        (newton_edges Q (n + 1) hindex hn).2.1
      rw [← add_assoc, add_right_comm, ← hstep]
      exact ih ((Nat.le_succ n).trans hn)
  change (∑ q' ∈ edgeSlopes Q, (edgePoly Q q').natDegree * q'.num.natAbs) ≤ _
  rw [hslopes, Finset.sum_image hinj]
  have hv : vertex Q 0 0 = (edgePoly P q).rootMultiplicity c := by
    simpa only [expPt_zero] using
      congrArg (fun e : Fin 2 →₀ ℕ => e 0) (lemma_4_2_c_vertex P hq hc)
  rw [← hv]
  exact (Nat.le_add_left _ _).trans_eq (hsum (numEdges Q) le_rfl)

/-- **Lemma 4.2 (c), the multiplicities.** For an edge slope `q` of `P` and a root `c` of multiplicity
`μ` of its edge polynomial, every root of every edge polynomial of `P_1` has multiplicity at most
`μ`. -/
theorem lemma_4_2_c_mult {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).IsRoot c)
    {q' : ℚ} (hq' : q' ∈ edgeSlopes (childPoly P q c)) (c' : ℂ) :
    (edgePoly (childPoly P q c) q').rootMultiplicity c' ≤ (edgePoly P q).rootMultiplicity c := by
  let Q := childPoly P q c
  have hp : 0 < q'.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr (edgeSlopes_pos Q hq')).ne'
  calc
    (edgePoly Q q').rootMultiplicity c' ≤ (edgePoly Q q').natDegree := by
      rw [← Polynomial.count_roots]
      exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
    _ ≤ (edgePoly Q q').natDegree * q'.num.natAbs := Nat.le_mul_of_pos_right _ hp
    _ ≤ ∑ a ∈ edgeSlopes Q, (edgePoly Q a).natDegree * a.num.natAbs :=
      Finset.single_le_sum (f := fun a => (edgePoly Q a).natDegree * a.num.natAbs)
        (fun _ _ => Nat.zero_le _) hq'
    _ ≤ _ := lemma_4_2_c_edges P hq hc

end NewtonTree.Section4
