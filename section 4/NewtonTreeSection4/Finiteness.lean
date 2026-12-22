import NewtonTreeSection4.Multiplicity
import NewtonTreeSection4.PathLemma
import NewtonTreeSection4.Separable
import NewtonTreeSection4.Branch

/-! # Section 4: finiteness of the Newton tree (Proposition 4.5 (b))

**Proposition 4.5 (b)** (`proposition_4_5_b`): if the complex polynomial `P` in two variables has no
multiple factor (it is squarefree in `ℂ[G, F]`), its Newton tree is finite. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section4

open Classical
open NewtonTree.Section3

/-- The edge level of the step that created the node, taken to be zero at the root. -/
private def creationLevel (P : MvPolynomial (Fin 2) ℂ) : List (ℚ × ℂ) → ℕ
  | [] => 0
  | s :: w => edgeLevel (nodePoly P w) s.1

/-- Every infinite Newton tree has an infinite path from the root. -/
private theorem exists_newton_path {P : MvPolynomial (Fin 2) ℂ}
    (hP : (newtonTree P).Infinite) :
    ∃ (v : ℕ → List (ℚ × ℂ)) (s : ℕ → ℚ × ℂ),
      v 0 = [] ∧ (∀ k, v (k + 1) = s k :: v k) ∧ ∀ k, v k ∈ newtonTree P := by
  obtain ⟨v, hzero, hstep, hv⟩ := exists_path_of_infinite hP
    (fun _ _ h => (cons_mem_newtonTree.mp h).1)
    (fun v _ => (childIndex (nodePoly P v)).finite_toSet.subset
      (fun _ h => (cons_mem_newtonTree.mp h).2))
  choose s hs using hstep
  exact ⟨v, s, hzero, hs, hv⟩

/-- A nonincreasing natural-number sequence stabilizes at its least value. -/
private theorem eventually_constant (f : ℕ → ℕ) (hf : Antitone f) :
    ∃ n, ∀ k, n ≤ k → f k = f n := by
  have hex : ∃ a : ℕ, ∃ n : ℕ, f n = a := ⟨f 0, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec hex
  refine ⟨n, fun k hk => le_antisymm (hf hk) ?_⟩
  rw [hn]
  exact Nat.find_min' hex ⟨k, rfl⟩

/-- The creation multiplicities stabilize at a value at least two. -/
private theorem eventually_constant_creationMult {P : MvPolynomial (Fin 2) ℂ}
    {v : ℕ → List (ℚ × ℂ)} {s : ℕ → ℚ × ℂ}
    (hstep : ∀ k, v (k + 1) = s k :: v k) (hv : ∀ k, v k ∈ newtonTree P) :
    ∃ n₀, 1 ≤ n₀ ∧ 2 ≤ creationMult P (v n₀) ∧
      ∀ k, n₀ ≤ k → creationMult P (v k) = creationMult P (v n₀) := by
  let f : ℕ → ℕ := fun k => creationMult P (v (k + 1))
  have hf : Antitone f := antitone_nat_of_succ_le fun k => by
    have h := hv (k + 1 + 1)
    change creationMult P (v (k + 1 + 1)) ≤ creationMult P (v (k + 1))
    rw [hstep (k + 1), hstep k] at h ⊢
    exact proposition_4_5_a h
  obtain ⟨n, hn⟩ := eventually_constant f hf
  refine ⟨n + 1, by omega, ?_, ?_⟩
  · have h := hv (n + 1)
    rw [hstep n] at h ⊢
    exact two_le_of_mem_multipleRoots (mem_childIndex.mp (cons_mem_newtonTree.mp h).2).2
  · intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    exact hn j (by omega)

private theorem creationLevel_le {P : MvPolynomial (Fin 2) ℂ} {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree P) {m : Fin 2 →₀ ℕ} (hm : m ∈ (nodePoly P v).support) :
    creationLevel P v ≤ m 1 := by
  cases v with
  | nil => exact Nat.zero_le _
  | cons s w =>
    have hs := (mem_childIndex.mp (cons_mem_newtonTree.mp hv).2).1
    exact (lemma_4_2_c_lowest (nodePoly P w) hs s.2).1 m hm

/-- At constant multiplicity the current polygon has a single edge with numerator one.
Its level increases by the common multiplicity times the slope denominator. -/
private theorem constant_step {P : MvPolynomial (Fin 2) ℂ} {s₁ s₂ : ℚ × ℂ}
    {w : List (ℚ × ℂ)} (hnode : s₂ :: s₁ :: w ∈ newtonTree P)
    (hconst : creationMult P (s₂ :: s₁ :: w) = creationMult P (s₁ :: w)) :
    s₂.1.num.natAbs = 1 ∧ creationLevel P (s₂ :: s₁ :: w) =
      s₂.1.den * creationMult P (s₁ :: w) + creationLevel P (s₁ :: w) := by
  obtain ⟨⟨_, hs₁⟩, hs₂⟩ := hnode
  obtain ⟨hq₁, hc₁⟩ := mem_childIndex.mp hs₁
  let Q := nodePoly P (s₁ :: w)
  let μ := creationMult P (s₁ :: w)
  let weight (q : ℚ) := (edgePoly Q q).natDegree * q.num.natAbs
  have hq₂ : s₂.1 ∈ edgeSlopes Q := (mem_childIndex.mp hs₂).1
  have hroot := isRoot_of_mem_multipleRoots hc₁
  have hsum : (∑ q ∈ edgeSlopes Q, weight q) ≤ μ :=
    lemma_4_2_c_edges (nodePoly P w) hq₁ hroot
  have hnum (q : ℚ) (hq : q ∈ edgeSlopes Q) : 0 < q.num.natAbs :=
    Int.natAbs_pos.mpr (Rat.num_pos.mpr (edgeSlopes_pos Q hq)).ne'
  have hdegree : μ ≤ (edgePoly Q s₂.1).natDegree := by
    change (edgePoly Q s₂.1).rootMultiplicity s₂.2 = μ at hconst
    rw [← hconst, ← Polynomial.count_roots]
    exact (Multiset.count_le_card _ _).trans (Polynomial.card_roots' _)
  have hterm : weight s₂.1 ≤ μ :=
    (Finset.single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) hq₂).trans hsum
  have hmul : (edgePoly Q s₂.1).natDegree * s₂.1.num.natAbs ≤
      (edgePoly Q s₂.1).natDegree * 1 := by
    rw [Nat.mul_one]
    exact hterm.trans hdegree
  have hp : s₂.1.num.natAbs = 1 := le_antisymm
    (Nat.le_of_mul_le_mul_left hmul (edgePoly_natDegree_pos Q hq₂)) (hnum s₂.1 hq₂)
  have hslopes : edgeSlopes Q = {s₂.1} := by
    ext q
    simp only [Finset.mem_singleton]
    constructor
    · intro hq
      by_contra hne
      have hpos : 0 < weight q := Nat.mul_pos (edgePoly_natDegree_pos Q hq) (hnum q hq)
      have herase : q ∈ (edgeSlopes Q).erase s₂.1 := Finset.mem_erase.mpr ⟨hne, hq⟩
      have hle := Finset.single_le_sum (f := weight) (fun _ _ => Nat.zero_le _) herase
      have hmin : μ ≤ weight s₂.1 := by simpa only [weight, hp, Nat.mul_one] using hdegree
      rw [← Finset.sum_erase_add (edgeSlopes Q) weight hq₂] at hsum
      omega
    · rintro rfl
      exact hq₂
  have hslope : edgeSlope Q 1 = s₂.1 := by simp [edgeSlope, edgeList, hslopes]
  have hface : faceBase Q s₂.1 = expPt μ (edgeLevel (nodePoly P w) s₁.1) := by
    rw [← hslope]
    exact lemma_4_2_c_vertex (nodePoly P w) hq₁ hroot
  refine ⟨hp, ?_⟩
  change slopeWeight s₂.1 (faceBase Q s₂.1) =
    s₂.1.den * μ + edgeLevel (nodePoly P w) s₁.1
  simp only [hface, slopeWeight, expPt_zero, expPt_one, hp, Nat.one_mul]

/-- On a segment of constant multiplicity, level increases add along the path. -/
private theorem exists_constant_segment {P : MvPolynomial (Fin 2) ℂ}
    {v : ℕ → List (ℚ × ℂ)} {s : ℕ → ℚ × ℂ}
    (hstep : ∀ k, v (k + 1) = s k :: v k) {n₀ μ : ℕ}
    (hconst : ∀ k, n₀ ≤ k → (s k).1.num.natAbs = 1 ∧
      creationLevel P (v (k + 1)) = (s k).1.den * μ + creationLevel P (v k)) (N : ℕ) :
    ∃ con : List (ℚ × ℂ), v (n₀ + N) = con ++ v n₀ ∧ con.length = N ∧
      (∀ t ∈ con, t.1.num.natAbs = 1) ∧
      creationLevel P (v (n₀ + N)) = creationLevel P (v n₀) + μ * (con.map fun t => t.1.den).sum := by
  induction N with
  | zero => exact ⟨[], rfl, rfl, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨con, hcon, hlen, hone, hlevel⟩ := ih
    have h := hconst (n₀ + N) (by omega)
    refine ⟨s (n₀ + N) :: con, ?_, ?_, ?_, ?_⟩
    · change v (n₀ + N + 1) = s (n₀ + N) :: (con ++ v n₀)
      rw [hstep, hcon]
    · simp only [List.length_cons, hlen]
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact h.1
      · exact hone t ht
    · change creationLevel P (v (n₀ + N + 1)) = creationLevel P (v n₀) +
        μ * ((s (n₀ + N) :: con).map fun t => t.1.den).sum
      rw [h.2, hlevel]
      simp only [List.map_cons, List.sum_cons]
      ring

private theorem polyChain_eq_nodePoly (P : MvPolynomial (Fin 2) ℂ) (v : List (ℚ × ℂ)) :
    polyChain P v = nodePoly P v := by
  induction v with
  | nil => rfl
  | cons s w ih => rw [polyChain, nodePoly, ih]

/-- Every step contributes at least one to the sum of the slope denominators. -/
private theorem length_le_den_sum (con : List (ℚ × ℂ)) :
    con.length ≤ (con.map fun t => t.1.den).sum := by
  induction con with
  | nil => exact le_rfl
  | cons s con ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hd := s.1.den_pos
    omega

private theorem laurent_algebraMap (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply' (Γ := ℤ), PowerSeries.algebraMap_eq,
    HahnSeries.ofPowerSeries_C]

private theorem laurent_order_constant {c : ℂ} (hc : c ≠ 0) :
    (algebraMap ℂ (LaurentSeries ℂ) c).orderTop = 0 := by
  rw [laurent_algebraMap]
  exact HahnSeries.orderTop_single hc

private theorem laurent_order_pow {Y : LaurentSeries ℂ} {e : ℤ}
    (hY : Y.orderTop = (e : WithTop ℤ)) (i : ℕ) :
    (Y ^ i).orderTop = (((i : ℤ) * e : ℤ) : WithTop ℤ) := by
  induction i with
  | zero => simp [HahnSeries.orderTop_one]
  | succ i ih =>
    rw [pow_succ, HahnSeries.orderTop_mul, ih, hY, ← WithTop.coe_add, Nat.cast_succ,
      add_mul, one_mul]

private theorem laurent_aeval_order_nonneg (Q : MvPolynomial (Fin 2) ℂ)
    {X Y : LaurentSeries ℂ} (hX : 0 ≤ X.orderTop) (hY : 0 ≤ Y.orderTop) :
    0 ≤ (MvPolynomial.aeval ![X, Y] Q).orderTop := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    by_cases hc : c = 0
    · simp [hc]
    · exact (laurent_order_constant hc).ge
  | add Q R hQ hR =>
    rw [map_add]
    exact (le_min hQ hR).trans HahnSeries.min_orderTop_le_orderTop_add
  | mul_X Q i hQ =>
    rw [map_mul, MvPolynomial.aeval_X, HahnSeries.orderTop_mul]
    have hi : 0 ≤ (![X, Y] i).orderTop := by
      fin_cases i
      · exact hX
      · exact hY
    simpa only [zero_add] using add_le_add hQ hi

/-- At positive order, the first nonzero term of a polynomial has strictly least order. -/
private theorem laurent_aeval_order (Δ : Polynomial ℂ) (hΔ : Δ ≠ 0)
    {Y : LaurentSeries ℂ} {e : ℕ} (he : 0 < e)
    (hY : Y.orderTop = ((e : ℤ) : WithTop ℤ)) :
    (Polynomial.aeval Y Δ).orderTop = (((Δ.natTrailingDegree : ℤ) * e : ℤ) : WithTop ℤ) := by
  let i := Δ.natTrailingDegree
  let f := fun j : ℕ => algebraMap ℂ (LaurentSeries ℂ) (Δ.coeff j) * Y ^ j
  have hi : i ∈ Δ.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hΔ
  have hterm (j : ℕ) (hj : j ∈ Δ.support) :
      (f j).orderTop = (((j : ℤ) * e : ℤ) : WithTop ℤ) := by
    dsimp only [f]
    rw [HahnSeries.orderTop_mul, laurent_order_constant (Polynomial.mem_support_iff.mp hj),
      laurent_order_pow hY, zero_add]
  have hrest : (f i).orderTop < (∑ j ∈ Δ.support.erase i, f j).orderTop := by
    rw [hterm i hi]
    change _ < HahnSeries.addVal ℤ ℂ _
    apply (HahnSeries.addVal ℤ ℂ).map_lt_sum WithTop.coe_ne_top
    intro j hj
    rw [HahnSeries.addVal_apply, hterm j (Finset.mem_of_mem_erase hj), WithTop.coe_lt_coe]
    have hij : i < j := lt_of_le_of_ne
      (Polynomial.natTrailingDegree_le_of_mem_supp j (Finset.mem_of_mem_erase hj))
      (Ne.symm (Finset.ne_of_mem_erase hj))
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hij) (by exact_mod_cast he)
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
  change (∑ j ∈ Δ.support, f j).orderTop = _
  rw [← Finset.add_sum_erase Δ.support f hi, HahnSeries.orderTop_add_eq_left hrest, hterm i hi]

private theorem orderTop_bezout_bound {P A B : MvPolynomial (Fin 2) ℂ} {Δ : Polynomial ℂ}
    (hbezout : A * P + B * MvPolynomial.pderiv 0 P = Polynomial.aeval (MvPolynomial.X 1) Δ)
    {X Y : LaurentSeries ℂ} (hX : 0 ≤ X.orderTop) (hY : 0 ≤ Y.orderTop)
    {d : WithTop ℤ} (hP : d ≤ (MvPolynomial.aeval ![X, Y] P).orderTop)
    (hD : d ≤ (MvPolynomial.aeval ![X, Y] (MvPolynomial.pderiv 0 P)).orderTop) :
    d ≤ (Polynomial.aeval Y Δ).orderTop := by
  let ev : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] LaurentSeries ℂ := MvPolynomial.aeval ![X, Y]
  have hEval := congrArg ev hbezout
  have hF : ev (MvPolynomial.X 1) = Y := by
    simp only [ev, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [map_add, map_mul, map_mul, ← Polynomial.aeval_algHom_apply ev, hF] at hEval
  rw [← hEval]
  have hAP : d ≤ (ev A * ev P).orderTop := by
    rw [HahnSeries.orderTop_mul]
    simpa only [zero_add] using add_le_add (laurent_aeval_order_nonneg A hX hY) hP
  have hBD : d ≤ (ev B * ev (MvPolynomial.pderiv 0 P)).orderTop := by
    rw [HahnSeries.orderTop_mul]
    simpa only [zero_add] using add_le_add (laurent_aeval_order_nonneg B hX hY) hD
  exact (le_min hAP hBD).trans HahnSeries.min_orderTop_le_orderTop_add

/-- The Bézout identity rules out a common order bound above the order of its right-hand side. -/
private theorem orderTop_bezout_contradiction {P A B : MvPolynomial (Fin 2) ℂ} {Δ : Polynomial ℂ}
    (hΔ : Δ ≠ 0)
    (hbezout : A * P + B * MvPolynomial.pderiv 0 P = Polynomial.aeval (MvPolynomial.X 1) Δ)
    {X Y : LaurentSeries ℂ} (hX : 0 ≤ X.orderTop) {e : ℕ} (he : 0 < e)
    (hY : Y.orderTop = ((e : ℤ) : WithTop ℤ)) {d : ℤ}
    (hd : (Δ.natTrailingDegree : ℤ) * e < d)
    (hP : (d : WithTop ℤ) ≤ (MvPolynomial.aeval ![X, Y] P).orderTop)
    (hD : (d : WithTop ℤ) ≤ (MvPolynomial.aeval ![X, Y] (MvPolynomial.pderiv 0 P)).orderTop) :
    False := by
  have hY_nonneg : 0 ≤ Y.orderTop := by rw [hY]; exact_mod_cast (Nat.zero_le e)
  have h := orderTop_bezout_bound hbezout hX hY_nonneg hP hD
  rw [laurent_aeval_order Δ hΔ he hY, WithTop.coe_le_coe] at h
  exact (not_le_of_gt hd) h

/-- **Proposition 4.5 (b) (finiteness of the tree).** If `P` has no multiple factor in `ℂ[G, F]`, the
Newton tree of `P` is finite. -/
theorem proposition_4_5_b {P : MvPolynomial (Fin 2) ℂ} (hP : Squarefree P) :
    (newtonTree P).Finite := by
  by_contra hinf
  obtain ⟨v, s, _, hstep, hv⟩ := exists_newton_path hinf
  obtain ⟨n₀, hn₀, hμ, hstable⟩ := eventually_constant_creationMult hstep hv
  let μ := creationMult P (v n₀)
  have hconst (k : ℕ) (hk : n₀ ≤ k) : (s k).1.num.natAbs = 1 ∧
      creationLevel P (v (k + 1)) = (s k).1.den * μ + creationLevel P (v k) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    have h := hv (j + 1 + 1)
    have hmult : creationMult P (v (j + 1 + 1)) = creationMult P (v (j + 1)) :=
      (hstable _ (by omega)).trans (hstable _ hk).symm
    rw [show μ = creationMult P (v (j + 1)) from (hstable _ hk).symm]
    rw [hstep (j + 1), hstep j] at h hmult ⊢
    exact constant_step h hmult
  obtain ⟨C, e, he, hbranch⟩ := branch_estimate P (v n₀) (step_pos_of_mem_newtonTree (hv n₀))
  obtain ⟨A, B, Δ, hΔ, hbezout⟩ := exists_bezout_of_squarefree hP
  let d := Δ.natTrailingDegree * e
  let N := d + C.toNat + 2
  have hN_pos : 0 < N := by dsimp [N]; omega
  obtain ⟨con, hsplit, hlen, hone, hlevel⟩ := exists_constant_segment hstep hconst N
  have hcon_ne : con ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  have hend : con ++ v n₀ ∈ newtonTree P := hsplit ▸ hv (n₀ + N)
  have hcon (t : ℚ × ℂ) (ht : t ∈ con) : 0 < t.1 ∧ t.2 ≠ 0 ∧ t.1.num.natAbs = 1 := by
    obtain ⟨hq, hc⟩ := step_pos_of_mem_newtonTree hend t (List.mem_append.mpr (Or.inl ht))
    exact ⟨hq, hc, hone t ht⟩
  let M := creationLevel P (v (n₀ + N))
  have hM : ∀ m ∈ (polyChain P (con ++ v n₀)).support, M ≤ m 1 := by
    rw [← hsplit, polyChain_eq_nodePoly]
    exact fun _ hm => creationLevel_le (hv (n₀ + N)) hm
  let z := liftPt (con ++ v n₀) (0, sVar)
  obtain ⟨hX, hY, horders⟩ := hbranch con hcon_ne hcon z.1 z.2 rfl
  obtain ⟨horderP, horderD⟩ := horders M hM
  let ρ := (con.map fun t => t.1.den).sum
  have hρ : N ≤ ρ := hlen ▸ length_le_den_sum con
  have hM_sum : N + ρ ≤ M := by
    change M = creationLevel P (v n₀) + μ * ρ at hlevel
    have hmul := Nat.mul_le_mul_right ρ (show 2 ≤ μ from hμ)
    omega
  have hρ_cast : (ρ : ℤ) = (con.map (fun t => (t.1.den : ℤ))).sum := by
    simp only [ρ, Nat.cast_list_sum, List.map_map, Function.comp_def]
  rw [← hρ_cast] at horderD
  have hM_sum_int : (N : ℤ) + ρ ≤ M := by exact_mod_cast hM_sum
  have hC := Int.self_le_toNat C
  have hN : (d : ℤ) + 1 ≤ (N : ℤ) - (C.toNat : ℤ) - 1 := by
    dsimp only [N]
    push_cast
    omega
  have hd : (Δ.natTrailingDegree : ℤ) * e < (d : ℤ) + 1 := by
    exact_mod_cast Nat.lt_succ_self d
  exact orderTop_bezout_contradiction hΔ hbezout hX.le he hY hd
    ((WithTop.coe_le_coe.mpr (by omega)).trans horderP)
    ((WithTop.coe_le_coe.mpr (by omega)).trans horderD)

end NewtonTree.Section4
