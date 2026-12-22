import NewtonTreeSection4.ChildPoly

/-! # Section 4: truncated branches along a path (for Proposition 4.5 (b))

Work in the field `ℂ((s))` of Laurent series (`LaurentSeries ℂ`), with the order `orderTop` at
`s = 0` (`⊤` for `0`). A path is a list of steps `(q, c)` (a positive slope and a nonzero complex
number), the last step first, and `polyChain P v` is the polynomial obtained from `P` by the
substitutions of Lemma 4.2 along the path (`childPoly`), as for the nodes of the Newton tree.

* `stepUp (q, c) (X₁, Y₁) = (Y₁^r (c + X₁)^{−b_0}, Y₁^p (c + X₁)^{a_0})`: the coordinates `(G, F)` of
  the point whose child coordinates are `(G_1, F_1) = (X₁, Y₁)` (the inverse of the substitution);
* `liftPt v z`: the coordinates at the start of the path `v` of the point with coordinates `z` at
  its end.

`branch_estimate`: for a path `con ++ ram` whose last part `con` (nonempty) consists of steps with
`p = 1`, and the point `(X, Y)` at the root of the path lying over `(0, s)` at its end: `X` and `Y`
have positive order, the order `e` of `Y` depends only on `ram`, and if every term of the polynomial
at the end of the path has degree at least `M` in `F`, then `P(X, Y)` has order at least `M` and
`∂P/∂G (X, Y)` has order at least `M − C − ∑_{(q, c) ∈ con} den q − 1`, with `C` depending only on
`ram`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section4

/-- The variable `s` of `ℂ((s))`. -/
def sVar : LaurentSeries ℂ := HahnSeries.single 1 1

/-- One step up along a path: from the coordinates `(X₁, Y₁)` of a point in the child coordinates
`(G_1, F_1)` of the step `(q, c)` to its coordinates `(G, F) = (Y₁^r (c + X₁)^{−b_0},
Y₁^p (c + X₁)^{a_0})`, `q = p/r`. -/
def stepUp (s : ℚ × ℂ) (z : LaurentSeries ℂ × LaurentSeries ℂ) :
    LaurentSeries ℂ × LaurentSeries ℂ :=
  (z.2 ^ s.1.den * (HahnSeries.C s.2 + z.1) ^ (-slopeB s.1),
    z.2 ^ s.1.num.natAbs * (HahnSeries.C s.2 + z.1) ^ (slopeA s.1 : ℤ))

/-- The coordinates at the start of the path `v` (a list of steps, the last step first) of the point
with coordinates `z` at its end. -/
def liftPt : List (ℚ × ℂ) → LaurentSeries ℂ × LaurentSeries ℂ → LaurentSeries ℂ × LaurentSeries ℂ
  | [], z => z
  | s :: v, z => liftPt v (stepUp s z)

private theorem orderTop_sVar : sVar.orderTop = 1 :=
  HahnSeries.orderTop_single one_ne_zero

private theorem orderTop_C {c : ℂ} (hc : c ≠ 0) :
    (HahnSeries.C c : LaurentSeries ℂ).orderTop = 0 :=
  HahnSeries.orderTop_single hc

private theorem orderTop_C_add {c : ℂ} (hc : c ≠ 0) {x : LaurentSeries ℂ}
    (hx : 0 < x.orderTop) : (HahnSeries.C c + x).orderTop = 0 := by
  have h : (HahnSeries.C c : LaurentSeries ℂ).orderTop < x.orderTop := by
    rwa [orderTop_C hc]
  rw [HahnSeries.orderTop_add_eq_left h, orderTop_C hc]

private theorem orderTop_mul_bound (a b : ℤ) {x y : LaurentSeries ℂ}
    (hx : (a : WithTop ℤ) ≤ x.orderTop) (hy : (b : WithTop ℤ) ≤ y.orderTop) :
    ((a + b : ℤ) : WithTop ℤ) ≤ (x * y).orderTop := by
  rw [WithTop.coe_add, HahnSeries.orderTop_mul]
  exact add_le_add hx hy

private theorem orderTop_pow_of_order {x : LaurentSeries ℂ} {d : ℤ}
    (h : x.orderTop = (d : WithTop ℤ)) (n : ℕ) :
    (x ^ n).orderTop = (((n : ℤ) * d : ℤ) : WithTop ℤ) := by
  induction n with
  | zero => simp [HahnSeries.orderTop_one]
  | succ n ih =>
    rw [pow_succ, HahnSeries.orderTop_mul, ih, h, ← WithTop.coe_add, Nat.cast_succ, add_mul,
      one_mul]

private theorem orderTop_inv_of_order {x : LaurentSeries ℂ} {d : ℤ}
    (h : x.orderTop = (d : WithTop ℤ)) : (x⁻¹).orderTop = ((-d : ℤ) : WithTop ℤ) := by
  have hx : x ≠ 0 := HahnSeries.orderTop_ne_top.mp (by rw [h]; exact WithTop.coe_ne_top)
  apply WithTop.add_left_cancel (x := (d : WithTop ℤ)) WithTop.coe_ne_top
  calc
    (d : WithTop ℤ) + (x⁻¹).orderTop = (x * x⁻¹).orderTop := by
      rw [HahnSeries.orderTop_mul, h]
    _ = 0 := by rw [mul_inv_cancel₀ hx, HahnSeries.orderTop_one]
    _ = _ := by rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

private theorem orderTop_zpow_of_order {x : LaurentSeries ℂ} {d : ℤ}
    (h : x.orderTop = (d : WithTop ℤ)) (n : ℤ) :
    (x ^ n).orderTop = ((n * d : ℤ) : WithTop ℤ) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact orderTop_pow_of_order h n
  | negSucc n =>
    rw [zpow_negSucc, orderTop_inv_of_order (orderTop_pow_of_order h (n + 1))]
    congr 1
    simp only [Int.negSucc_eq, Nat.cast_add, Nat.cast_one]
    ring

private theorem stepUp_snd_one (s : ℚ × ℂ) (z : LaurentSeries ℂ × LaurentSeries ℂ)
    (hp : s.1.num.natAbs = 1) : (stepUp s z).2 = z.2 := by
  have ha : slopeA s.1 = 0 := by
    simpa only [slopeA, hp] using (convention_4_1_one s.1.den).1
  simp [stepUp, hp, ha]

private theorem stepUp_orders (s : ℚ × ℂ) (z : LaurentSeries ℂ × LaurentSeries ℂ) (d : ℕ)
    (hs : 0 < s.1 ∧ s.2 ≠ 0) (hx : 0 < z.1.orderTop)
    (hy : z.2.orderTop = ((d : ℤ) : WithTop ℤ)) :
    (stepUp s z).1.orderTop = (((s.1.den * d : ℕ) : ℤ) : WithTop ℤ) ∧
      (stepUp s z).2.orderTop = (((s.1.num.natAbs * d : ℕ) : ℤ) : WithTop ℤ) := by
  have hu : (HahnSeries.C s.2 + z.1).orderTop = ((0 : ℤ) : WithTop ℤ) :=
    orderTop_C_add hs.2 hx
  constructor
  · simp only [stepUp, HahnSeries.orderTop_mul, orderTop_pow_of_order hy,
      orderTop_zpow_of_order hu, mul_zero, WithTop.coe_zero, add_zero, Nat.cast_mul]
  · by_cases hp : s.1.num.natAbs = 1
    · simpa only [stepUp_snd_one s z hp, hp, one_mul] using hy
    · simp only [stepUp, HahnSeries.orderTop_mul, orderTop_pow_of_order hy,
        orderTop_zpow_of_order hu, mul_zero, WithTop.coe_zero, add_zero, Nat.cast_mul]

/-- The order of the second coordinate after lifting a point along the path. -/
private def branchDegree : List (ℚ × ℂ) → ℕ → ℕ
  | [], d => d
  | s :: v, d => branchDegree v (s.1.num.natAbs * d)

/-- The sum of the larger coordinate order at the parent of each step. -/
private def branchLoss : List (ℚ × ℂ) → ℕ → ℤ
  | [], _ => 0
  | s :: v, d => (↑(max (s.1.den * d) (s.1.num.natAbs * d)) : ℤ) +
    branchLoss v (s.1.num.natAbs * d)

private theorem branchDegree_pos (v : List (ℚ × ℂ)) (d : ℕ)
    (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) (hd : 0 < d) : 0 < branchDegree v d := by
  induction v generalizing d with
  | nil => exact hd
  | cons s v ih =>
    exact ih _ (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr (hv s List.mem_cons_self).1).ne') hd)

private theorem branchLoss_nonneg (v : List (ℚ × ℂ)) (d : ℕ) : 0 ≤ branchLoss v d := by
  induction v generalizing d with
  | nil => exact le_rfl
  | cons s v ih =>
    exact add_nonneg (Int.natCast_nonneg _) (ih (s.1.num.natAbs * d))

private theorem liftPt_orders (v : List (ℚ × ℂ)) (z : LaurentSeries ℂ × LaurentSeries ℂ) (d : ℕ)
    (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0) (hd : 0 < d) (hx : 0 < z.1.orderTop)
    (hy : z.2.orderTop = ((d : ℤ) : WithTop ℤ)) :
    0 < (liftPt v z).1.orderTop ∧ (liftPt v z).2.orderTop = ((branchDegree v d : ℤ) : WithTop ℤ) := by
  induction v generalizing z d with
  | nil => exact ⟨hx, hy⟩
  | cons s v ih =>
    have hs := hv s List.mem_cons_self
    obtain ⟨hX, hY⟩ := stepUp_orders s z d hs hx hy
    have hXpos : 0 < (stepUp s z).1.orderTop := by
      rw [hX]
      exact_mod_cast Nat.mul_pos s.1.den_pos hd
    exact ih _ _ (fun t ht => hv t (List.mem_cons_of_mem _ ht))
      (Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hs.1).ne') hd) hXpos hY

private theorem branchDegree_append (l v : List (ℚ × ℂ)) (d : ℕ) :
    branchDegree (l ++ v) d = branchDegree v (branchDegree l d) := by
  induction l generalizing d with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, branchDegree, ih]

private theorem branchLoss_append (l v : List (ℚ × ℂ)) (d : ℕ) :
    branchLoss (l ++ v) d = branchLoss l d + branchLoss v (branchDegree l d) := by
  induction l generalizing d with
  | nil => simp [branchLoss, branchDegree]
  | cons s l ih => simp only [List.cons_append, branchLoss, branchDegree, ih, add_assoc]

private theorem branchDegree_one (con : List (ℚ × ℂ))
    (hcon : ∀ s ∈ con, s.1.num.natAbs = 1) : branchDegree con 1 = 1 := by
  induction con with
  | nil => rfl
  | cons s con ih =>
    simpa only [branchDegree, hcon s List.mem_cons_self, one_mul] using
      ih (fun t ht => hcon t (List.mem_cons_of_mem _ ht))

private theorem branchLoss_one (con : List (ℚ × ℂ))
    (hcon : ∀ s ∈ con, s.1.num.natAbs = 1) :
    branchLoss con 1 = (con.map (fun s => (s.1.den : ℤ))).sum := by
  induction con with
  | nil => rfl
  | cons s con ih =>
    simp only [branchLoss, hcon s List.mem_cons_self, mul_one,
      max_eq_left (Nat.succ_le_of_lt s.1.den_pos),
      ih (fun t ht => hcon t (List.mem_cons_of_mem _ ht)),
      List.map_cons, List.sum_cons]

private abbrev BranchK := LaurentSeries ℂ

private abbrev BranchD := DualNumber BranchK

private def branchC : ℂ →+* BranchD :=
  (TrivSqZeroExt.inlHom BranchK BranchK).comp HahnSeries.C

private def branchEval (P : MvPolynomial (Fin 2) ℂ) (z : BranchD × BranchD) : BranchD :=
  MvPolynomial.eval₂ branchC ![z.1, z.2] P

private theorem orderTop_add_bound (k : ℤ) {x y : BranchK}
    (hx : (k : WithTop ℤ) ≤ x.orderTop) (hy : (k : WithTop ℤ) ≤ y.orderTop) :
    (k : WithTop ℤ) ≤ (x + y).orderTop :=
  (le_min hx hy).trans HahnSeries.min_orderTop_le_orderTop_add

private local instance branchCentralScalar : IsCentralScalar BranchK BranchK :=
  CommSemigroup.isCentralScalar

private theorem branchMonomial_comp {G : Type*} [CommGroup G] (x y : G)
    (a b c d i j : ℤ) :
    (x ^ a * y ^ b) ^ i * (x ^ c * y ^ d) ^ j =
      x ^ (a * i + c * j) * y ^ (b * i + d * j) := by
  simp only [mul_zpow, ← zpow_mul]
  rw [mul_mul_mul_comm, ← zpow_add, ← zpow_add]

private def branchUpUnits {G : Type*} [CommGroup G] (q : ℚ) (u w : G) : G × G :=
  (w ^ q.den * u ^ (-slopeB q), w ^ q.num.natAbs * u ^ (slopeA q : ℤ))

private def branchDownUnits {G : Type*} [CommGroup G] (q : ℚ) (x y : G) : G × G :=
  (x ^ (-(q.num.natAbs : ℤ)) * y ^ q.den, x ^ (slopeA q : ℤ) * y ^ slopeB q)

private theorem branchUp_down {G : Type*} [CommGroup G] {q : ℚ} (hq : 0 < q) (x y : G) :
    branchUpUnits q (branchDownUnits q x y).1 (branchDownUnits q x y).2 = (x, y) := by
  have h := (slope_bezout hq).1
  apply Prod.ext
  · simp only [branchUpUnits, branchDownUnits, ← zpow_natCast, branchMonomial_comp]
    rw [show (slopeA q : ℤ) * q.den + -(q.num.natAbs : ℤ) * -slopeB q = 1 by
          linear_combination h,
      show slopeB q * q.den + (q.den : ℤ) * -slopeB q = 0 by ring]
    simp
  · simp only [branchUpUnits, branchDownUnits, ← zpow_natCast, branchMonomial_comp]
    rw [show (slopeA q : ℤ) * q.num.natAbs + -(q.num.natAbs : ℤ) * slopeA q = 0 by ring,
      show slopeB q * q.num.natAbs + (q.den : ℤ) * slopeA q = 1 by linear_combination h]
    simp

private theorem branchDown_up {G : Type*} [CommGroup G] {q : ℚ} (hq : 0 < q) (u w : G) :
    branchDownUnits q (branchUpUnits q u w).1 (branchUpUnits q u w).2 = (u, w) := by
  have h := (slope_bezout hq).1
  apply Prod.ext
  · simp only [branchUpUnits, branchDownUnits, ← zpow_natCast, branchMonomial_comp]
    rw [show (q.den : ℤ) * -(q.num.natAbs : ℤ) + (q.num.natAbs : ℤ) * q.den = 0 by ring,
      show -slopeB q * -(q.num.natAbs : ℤ) + (slopeA q : ℤ) * q.den = 1 by
        linear_combination h]
    simp
  · simp only [branchUpUnits, branchDownUnits, ← zpow_natCast, branchMonomial_comp]
    rw [show (q.den : ℤ) * slopeA q + (q.num.natAbs : ℤ) * slopeB q = 1 by
          linear_combination h,
      show -slopeB q * (slopeA q : ℤ) + (slopeA q : ℤ) * slopeB q = 0 by ring]
    simp

private def branchFstUnits : BranchDˣ →* BranchKˣ :=
  Units.map (TrivSqZeroExt.fstHom BranchK BranchK BranchK).toMonoidHom'

private theorem branchFstUnits_val (t : BranchDˣ) :
    (branchFstUnits t : BranchK) = (t : BranchD).fst := rfl

private theorem branchFst_ne_zero (t : BranchDˣ) : (t : BranchD).fst ≠ 0 :=
  (branchFstUnits t).ne_zero

/-- The ratio of the dual part to the real part adds under multiplication of units. -/
private def branchLog : BranchDˣ →* Multiplicative BranchK where
  toFun t := Multiplicative.ofAdd ((t : BranchD).snd / (t : BranchD).fst)
  map_one' := by
    apply Multiplicative.toAdd.injective
    change (0 : BranchK) / 1 = 0
    exact zero_div _
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change ((x * y : BranchDˣ) : BranchD).snd / ((x * y : BranchDˣ) : BranchD).fst =
      (x : BranchD).snd / (x : BranchD).fst + (y : BranchD).snd / (y : BranchD).fst
    rw [Units.val_mul, DualNumber.snd_mul, TrivSqZeroExt.fst_mul, add_div,
      mul_div_mul_left _ _ (branchFst_ne_zero x), mul_div_mul_right _ _ (branchFst_ne_zero y),
      add_comm]

private theorem branchSnd_eq (t : BranchDˣ) :
    (t : BranchD).snd = (t : BranchD).fst * (branchLog t).toAdd := by
  change (t : BranchD).snd = (t : BranchD).fst * ((t : BranchD).snd / (t : BranchD).fst)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (branchFst_ne_zero t)]

private theorem branchLog_bound (t : BranchDˣ) (a k : ℤ)
    (ha : (t : BranchD).fst.orderTop = (a : WithTop ℤ))
    (hk : (k : WithTop ℤ) ≤ (t : BranchD).snd.orderTop) :
    ((k - a : ℤ) : WithTop ℤ) ≤ (branchLog t).toAdd.orderTop := by
  change ((k - a : ℤ) : WithTop ℤ) ≤ ((t : BranchD).snd / (t : BranchD).fst).orderTop
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact orderTop_mul_bound k (-a) hk (orderTop_inv_of_order ha).ge

private theorem branchLog_zsmul_bound (t : BranchDˣ) (i k : ℤ)
    (ht : (k : WithTop ℤ) ≤ (branchLog t).toAdd.orderTop) :
    (k : WithTop ℤ) ≤ (branchLog (t ^ i)).toAdd.orderTop := by
  have hi : (0 : WithTop ℤ) ≤ (i : BranchK).orderTop := by
    rw [← map_intCast (HahnSeries.C : ℂ →+* BranchK)]
    exact HahnSeries.orderTop_single_le
  rw [map_zpow]
  change _ ≤ (i • (branchLog t).toAdd).orderTop
  rw [zsmul_eq_mul]
  simpa only [zero_add] using orderTop_mul_bound 0 k hi ht

private theorem branchLog_monomial_bound (x y : BranchDˣ) (i j k : ℤ)
    (hx : (k : WithTop ℤ) ≤ (branchLog x).toAdd.orderTop)
    (hy : (k : WithTop ℤ) ≤ (branchLog y).toAdd.orderTop) :
    (k : WithTop ℤ) ≤ (branchLog (x ^ i * y ^ j)).toAdd.orderTop := by
  rw [map_mul]
  exact orderTop_add_bound k (branchLog_zsmul_bound x i k hx) (branchLog_zsmul_bound y j k hy)

private theorem branchSnd_bound (t : BranchDˣ) (k : ℤ)
    (hf : 0 ≤ (t : BranchD).fst.orderTop)
    (ht : (k : WithTop ℤ) ≤ (branchLog t).toAdd.orderTop) :
    (k : WithTop ℤ) ≤ (t : BranchD).snd.orderTop := by
  rw [branchSnd_eq]
  simpa only [zero_add] using orderTop_mul_bound 0 k hf ht

private theorem branchStep (P : MvPolynomial (Fin 2) ℂ) (s : ℚ × ℂ)
    (z : BranchK × BranchK) (d : ℕ) (hs : 0 < s.1 ∧ s.2 ≠ 0)
    (hx : 0 < z.1.orderTop) (hy : z.2.orderTop = ((d : ℤ) : WithTop ℤ))
    (v : BranchD × BranchD) (hv₁ : v.1.fst = (stepUp s z).1)
    (hv₂ : v.2.fst = (stepUp s z).2) (k : ℤ)
    (hk₁ : (k : WithTop ℤ) ≤ v.1.snd.orderTop)
    (hk₂ : (k : WithTop ℤ) ≤ v.2.snd.orderTop) :
    let L : ℤ := (max (s.1.den * d) (s.1.num.natAbs * d) : ℕ)
    ∃ (w : BranchD × BranchD) (E : BranchD),
      w.1.fst = z.1 ∧ w.2.fst = z.2 ∧
      ((k - L : ℤ) : WithTop ℤ) ≤ w.1.snd.orderTop ∧
      ((k - L : ℤ) : WithTop ℤ) ≤ w.2.snd.orderTop ∧ E.fst.orderTop = 0 ∧
      ((k - L : ℤ) : WithTop ℤ) ≤ E.snd.orderTop ∧
      branchEval P v = E * branchEval (childPoly P s.1 s.2) w := by
  let L : ℤ := (max (s.1.den * d) (s.1.num.natAbs * d) : ℕ)
  change ∃ (w : BranchD × BranchD) (E : BranchD), w.1.fst = z.1 ∧ w.2.fst = z.2 ∧
    ((k - L : ℤ) : WithTop ℤ) ≤ w.1.snd.orderTop ∧
    ((k - L : ℤ) : WithTop ℤ) ≤ w.2.snd.orderTop ∧ E.fst.orderTop = 0 ∧
    ((k - L : ℤ) : WithTop ℤ) ≤ E.snd.orderTop ∧
    branchEval P v = E * branchEval (childPoly P s.1 s.2) w
  obtain ⟨h₁, h₂⟩ := stepUp_orders s z d hs hx hy
  rw [← hv₁] at h₁
  rw [← hv₂] at h₂
  have hu₀ := orderTop_C_add hs.2 hx
  have hv₁' : IsUnit v.1 := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, ← HahnSeries.orderTop_ne_top, h₁]
    exact WithTop.coe_ne_top
  have hv₂' : IsUnit v.2 := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, isUnit_iff_ne_zero, ← HahnSeries.orderTop_ne_top, h₂]
    exact WithTop.coe_ne_top
  obtain ⟨x, hxv⟩ := hv₁'
  obtain ⟨y, hyv⟩ := hv₂'
  let u := (branchDownUnits s.1 x y).1
  let w := (branchDownUnits s.1 x y).2
  let γ := Units.map branchC.toMonoidHom (Units.mk0 s.2 hs.2)
  let u₀ : BranchKˣ := Units.mk0 (HahnSeries.C s.2 + z.1)
    (HahnSeries.orderTop_ne_top.mp (hu₀ ▸ WithTop.coe_ne_top (a := (0 : ℤ))))
  let w₀ : BranchKˣ := Units.mk0 z.2
    (HahnSeries.orderTop_ne_top.mp (hy ▸ WithTop.coe_ne_top (a := (d : ℤ))))
  have hUp : branchUpUnits s.1 u₀ w₀ = (branchFstUnits x, branchFstUnits y) := by
    apply Prod.ext <;> apply Units.ext
    · simpa only [branchUpUnits, stepUp, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_zpow_eq_zpow_val, Units.val_mk0, branchFstUnits_val, u₀, w₀, hxv] using hv₁.symm
    · simpa only [branchUpUnits, stepUp, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_zpow_eq_zpow_val, Units.val_mk0, branchFstUnits_val, u₀, w₀, hyv] using hv₂.symm
  have hDown : (branchFstUnits u, branchFstUnits w) = (u₀, w₀) := by
    have h := branchDown_up hs.1 u₀ w₀
    rw [hUp] at h
    simpa only [u, w, branchDownUnits, map_mul, map_pow, map_zpow] using h
  have huf : (u : BranchD).fst = HahnSeries.C s.2 + z.1 :=
    congrArg (fun t : BranchKˣ × BranchKˣ => (t.1 : BranchK)) hDown
  have hwf : (w : BranchD).fst = z.2 :=
    congrArg (fun t : BranchKˣ × BranchKˣ => (t.2 : BranchK)) hDown
  have hxLog : ((k - L : ℤ) : WithTop ℤ) ≤ (branchLog x).toAdd.orderTop := by
    rw [← hxv] at h₁ hk₁
    refine (WithTop.coe_le_coe.mpr (sub_le_sub_left ?_ k)).trans (branchLog_bound x _ k h₁ hk₁)
    dsimp only [L]
    exact_mod_cast le_max_left (s.1.den * d) (s.1.num.natAbs * d)
  have hyLog : ((k - L : ℤ) : WithTop ℤ) ≤ (branchLog y).toAdd.orderTop := by
    rw [← hyv] at h₂ hk₂
    refine (WithTop.coe_le_coe.mpr (sub_le_sub_left ?_ k)).trans (branchLog_bound y _ k h₂ hk₂)
    dsimp only [L]
    exact_mod_cast le_max_right (s.1.den * d) (s.1.num.natAbs * d)
  have huLog : ((k - L : ℤ) : WithTop ℤ) ≤ (branchLog u).toAdd.orderTop := by
    simpa only [u, branchDownUnits, ← zpow_natCast] using
      branchLog_monomial_bound x y (-(s.1.num.natAbs : ℤ)) (s.1.den : ℤ) (k - L) hxLog hyLog
  have hwLog : ((k - L : ℤ) : WithTop ℤ) ≤ (branchLog w).toAdd.orderTop :=
    branchLog_monomial_bound x y (slopeA s.1 : ℤ) (slopeB s.1) (k - L) hxLog hyLog
  have hγ : (γ : BranchD) = branchC s.2 := rfl
  have hγf : (γ : BranchD).fst = HahnSeries.C s.2 := rfl
  have hγs : (γ : BranchD).snd = 0 := rfl
  have hELog : ((k - L : ℤ) : WithTop ℤ) ≤
      (branchLog ((u * γ⁻¹) ^ childShift P s.1)).toAdd.orderTop := by
    apply branchLog_zsmul_bound
    rw [map_mul, map_inv]
    change ((k - L : ℤ) : WithTop ℤ) ≤
      ((branchLog u).toAdd + -((γ : BranchD).snd / (γ : BranchD).fst)).orderTop
    simpa only [hγs, zero_div, neg_zero, add_zero] using huLog
  have hE : (((u * γ⁻¹) ^ childShift P s.1 : BranchDˣ) : BranchD).fst.orderTop = 0 := by
    rw [← branchFstUnits_val, map_zpow, map_mul, map_inv, Units.val_zpow_eq_zpow_val,
      Units.val_mul, Units.val_inv_eq_inv_val, branchFstUnits_val, branchFstUnits_val]
    have hγi : ((γ : BranchD).fst⁻¹).orderTop = 0 := by
      rw [hγf, orderTop_inv_of_order (orderTop_C hs.2), neg_zero, WithTop.coe_zero]
    have hprod : ((u : BranchD).fst * (γ : BranchD).fst⁻¹).orderTop = 0 := by
      rw [HahnSeries.orderTop_mul, huf, hu₀, hγi, add_zero]
    simpa only [mul_zero, WithTop.coe_zero] using orderTop_zpow_of_order hprod (childShift P s.1)
  refine ⟨((u : BranchD) - branchC s.2, (w : BranchD)), ↑((u * γ⁻¹) ^ childShift P s.1),
    ?_, hwf, ?_, ?_, hE, branchSnd_bound _ (k - L) hE.ge hELog, ?_⟩
  · change (u : BranchD).fst - (γ : BranchD).fst = z.1
    rw [huf, hγf, add_sub_cancel_left]
  · have huPos : 0 ≤ (u : BranchD).fst.orderTop := by rw [huf, hu₀]
    have huS := branchSnd_bound u (k - L) huPos huLog
    change ((k - L : ℤ) : WithTop ℤ) ≤ ((u : BranchD).snd - (γ : BranchD).snd).orderTop
    simpa only [hγs, sub_zero] using huS
  · apply branchSnd_bound w (k - L) _ hwLog
    rw [hwf, hy, ← WithTop.coe_zero, WithTop.coe_le_coe]
    exact Int.natCast_nonneg _
  · have h := childPoly_eval_units P branchC s.1 s.2 u w γ hγ
    have hinv : branchUpUnits s.1 u w = (x, y) := branchUp_down hs.1 x y
    have hinv₁ := congrArg (fun t : BranchDˣ × BranchDˣ => (t.1 : BranchD)) hinv
    have hinv₂ := congrArg (fun t : BranchDˣ × BranchDˣ => (t.2 : BranchD)) hinv
    change ((w ^ s.1.den * u ^ (-slopeB s.1) : BranchDˣ) : BranchD) = (x : BranchD) at hinv₁
    change ((w ^ s.1.num.natAbs * u ^ (slopeA s.1 : ℤ) : BranchDˣ) : BranchD) = (y : BranchD) at hinv₂
    simpa only [hinv₁, hinv₂, hxv, hyv, branchEval] using h

/-- The polynomial at the end of the path `v` (the last step first), obtained from `P` by the
substitutions of Lemma 4.2. -/
def polyChain (P : MvPolynomial (Fin 2) ℂ) : List (ℚ × ℂ) → MvPolynomial (Fin 2) ℂ
  | [] => P
  | s :: v => childPoly (polyChain P v) s.1 s.2

/-- Along a path, transport the polynomial value to the child point, paying the sum of the
coordinate order bounds in both dual coordinates and in the accumulated factor. -/
private theorem branchTransport (P : MvPolynomial (Fin 2) ℂ) (v : List (ℚ × ℂ))
    (hv : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0)
    (z : BranchK × BranchK) (d : ℕ) (hd : 0 < d)
    (hx : 0 < z.1.orderTop) (hy : z.2.orderTop = ((d : ℤ) : WithTop ℤ))
    (t : BranchD × BranchD) (htx : t.1.fst = (liftPt v z).1)
    (hty : t.2.fst = (liftPt v z).2) (k : ℤ)
    (hg : (k : WithTop ℤ) ≤ t.1.snd.orderTop) (hf : (k : WithTop ℤ) ≤ t.2.snd.orderTop) :
    ∃ (w : BranchD × BranchD) (E : BranchD), w.1.fst = z.1 ∧ w.2.fst = z.2 ∧
      ((k - branchLoss v d : ℤ) : WithTop ℤ) ≤ w.1.snd.orderTop ∧
      ((k - branchLoss v d : ℤ) : WithTop ℤ) ≤ w.2.snd.orderTop ∧ E.fst.orderTop = 0 ∧
      ((k - branchLoss v d : ℤ) : WithTop ℤ) ≤ E.snd.orderTop ∧
      branchEval P t = E * branchEval (polyChain P v) w := by
  induction v generalizing z d k with
  | nil =>
    refine ⟨t, 1, htx, hty, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [branchLoss] using hg
    · simpa [branchLoss] using hf
    · exact HahnSeries.orderTop_one
    · simp [branchLoss]
    · simp [polyChain]
  | cons s v ih =>
    have hs := hv s List.mem_cons_self
    have hv' : ∀ a ∈ v, 0 < a.1 ∧ a.2 ≠ 0 := fun a ha => hv a (List.mem_cons_of_mem s ha)
    let d' := s.1.num.natAbs * d
    let L : ℤ := ↑(max (s.1.den * d) (s.1.num.natAbs * d))
    let k' := k - branchLoss v d'
    have hd' : 0 < d' := Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hs.1).ne') hd
    obtain ⟨hx', hy'⟩ := stepUp_orders s z d hs hx hy
    have hx'pos : 0 < (stepUp s z).1.orderTop := by
      rw [hx']
      exact_mod_cast Nat.mul_pos s.1.den_pos hd
    obtain ⟨u, E, hux, huy, hug, huf, hE, hEdu, hPE⟩ :=
      ih hv' (stepUp s z) d' hd' hx'pos hy' htx hty k hg hf
    obtain ⟨w, F, hwx, hwy, hwg, hwf, hF, hFdu, hPF⟩ :=
      branchStep (polyChain P v) s z d hs hx hy u hux huy k' hug huf
    have hL : 0 ≤ L := Int.natCast_nonneg _
    have hle : ((k' - L : ℤ) : WithTop ℤ) ≤ (k' : WithTop ℤ) := by
      exact_mod_cast sub_le_self k' hL
    have hEdu' : ((k' - L : ℤ) : WithTop ℤ) ≤ E.snd.orderTop := hle.trans hEdu
    have hL' : k - branchLoss (s :: v) d = k' - L := by
      change k - (L + branchLoss v d') = k - branchLoss v d' - L
      ring
    refine ⟨w, E * F, hwx, hwy, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hL'] using hwg
    · simpa only [hL'] using hwf
    · rw [TrivSqZeroExt.fst_mul, HahnSeries.orderTop_mul, hE, hF, add_zero]
    · rw [hL', DualNumber.snd_mul]
      apply orderTop_add_bound
      · simpa only [zero_add] using orderTop_mul_bound 0 (k' - L) (hE.ge) hFdu
      · simpa only [add_zero] using orderTop_mul_bound (k' - L) 0 hEdu' (hF.ge)
    · rw [hPE, hPF, mul_assoc, polyChain]

private theorem branchAlgebraMap_apply (c : ℂ) :
    algebraMap ℂ BranchK c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply' (Γ := ℤ), PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

private theorem branchEval_fst (P : MvPolynomial (Fin 2) ℂ) (z : BranchD × BranchD) :
    (branchEval P z).fst = MvPolynomial.aeval ![z.1.fst, z.2.fst] P := by
  let π := (TrivSqZeroExt.fstHom BranchK BranchK BranchK).toRingHom
  have hz : (fun i : Fin 2 => π (![z.1, z.2] i)) = ![z.1.fst, z.2.fst] := by
    funext i
    fin_cases i <;> rfl
  have hC : π.comp branchC = algebraMap ℂ BranchK := by
    apply RingHom.ext
    intro c
    change HahnSeries.C c = algebraMap ℂ BranchK c
    exact (branchAlgebraMap_apply c).symm
  change π (P.eval₂ branchC ![z.1, z.2]) = _
  rw [MvPolynomial.hom_eval₂ P branchC π ![z.1, z.2], hC, hz, MvPolynomial.aeval_def]

-- Evaluation in dual numbers records both coordinate derivatives.
private theorem branchEval_snd (P : MvPolynomial (Fin 2) ℂ) (z : BranchD × BranchD) :
    (branchEval P z).snd =
      MvPolynomial.aeval ![z.1.fst, z.2.fst] (MvPolynomial.pderiv 0 P) * z.1.snd +
        MvPolynomial.aeval ![z.1.fst, z.2.fst] (MvPolynomial.pderiv 1 P) * z.2.snd := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [branchEval, branchC]
  | add p q hp hq =>
    simp only [branchEval, MvPolynomial.eval₂_add, TrivSqZeroExt.snd_add, map_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p i hp =>
    have h := branchEval_fst p z
    simp only [branchEval, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, DualNumber.snd_mul,
      MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X] at hp h ⊢
    rw [hp, h]
    fin_cases i <;> simp <;> ring

private theorem branchEval_root_snd (P : MvPolynomial (Fin 2) ℂ) (X Y : BranchK) :
    (branchEval P (⟨X, 1⟩, ⟨Y, 0⟩)).snd = MvPolynomial.aeval ![X, Y] (MvPolynomial.pderiv 0 P) := by
  rw [branchEval_snd]
  simp

private theorem eval_bottom_order (P : MvPolynomial (Fin 2) ℂ) (B : ℤ)
    (hB : ∀ m ∈ P.support, B ≤ (m 1 : ℤ)) :
    (B : WithTop ℤ) ≤ (MvPolynomial.aeval ![(0 : BranchK), sVar] P).orderTop := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  change (B : WithTop ℤ) ≤ HahnSeries.addVal ℤ ℂ _
  apply (HahnSeries.addVal ℤ ℂ).map_le_sum
  intro m hm
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, branchAlgebraMap_apply, HahnSeries.addVal_apply]
  have hc := orderTop_C (MvPolynomial.mem_support_iff.mp hm)
  have hs := orderTop_pow_of_order (x := sVar) (d := 1) (by simpa using orderTop_sVar) (m 1)
  have hz : (0 : WithTop ℤ) ≤ ((0 : BranchK) ^ m 0).orderTop := by
    by_cases h : m 0 = 0
    · simp [h]
    · simp [h]
  have hs' : ((m 1 : ℤ) : WithTop ℤ) ≤ (sVar ^ m 1).orderTop := by simp [hs]
  have hp := orderTop_mul_bound 0 (m 1 : ℤ) hz hs'
  have hcoeff : (0 : WithTop ℤ) ≤ (HahnSeries.C (P.coeff m) : BranchK).orderTop := hc.ge
  refine (WithTop.coe_le_coe.mpr (hB m hm)).trans ?_
  simpa only [zero_add] using orderTop_mul_bound 0 (0 + (m 1 : ℤ)) hcoeff hp

private theorem eval_bottom_pderiv_order (P : MvPolynomial (Fin 2) ℂ) (M : ℕ) (i : Fin 2)
    (hM : ∀ m ∈ P.support, M ≤ m 1) :
    (((M : ℤ) - 1 : ℤ) : WithTop ℤ) ≤
      (MvPolynomial.aeval ![(0 : BranchK), sVar] (MvPolynomial.pderiv i P)).orderTop := by
  apply eval_bottom_order
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have h := hM (m + Finsupp.single i 1)
    (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
  fin_cases i <;> simp at h <;> omega

private theorem branchEval_bottom (P : MvPolynomial (Fin 2) ℂ) (M : ℕ) (L : ℤ) (g f : BranchK)
    (hg : ((-L : ℤ) : WithTop ℤ) ≤ g.orderTop) (hf : ((-L : ℤ) : WithTop ℤ) ≤ f.orderTop)
    (hM : ∀ m ∈ P.support, M ≤ m 1) :
    ((M : ℤ) : WithTop ℤ) ≤ (branchEval P (⟨0, g⟩, ⟨sVar, f⟩)).fst.orderTop ∧
      (((M : ℤ) - L - 1 : ℤ) : WithTop ℤ) ≤ (branchEval P (⟨0, g⟩, ⟨sVar, f⟩)).snd.orderTop := by
  constructor
  · rw [branchEval_fst]
    exact eval_bottom_order P M (fun m hm => by exact_mod_cast hM m hm)
  · rw [branchEval_snd]
    have hG := orderTop_mul_bound ((M : ℤ) - 1) (-L) (eval_bottom_pderiv_order P M 0 hM) hg
    have hF := orderTop_mul_bound ((M : ℤ) - 1) (-L) (eval_bottom_pderiv_order P M 1 hM) hf
    have h : (M : ℤ) - L - 1 = (M : ℤ) - 1 + -L := by omega
    rw [h]
    exact orderTop_add_bound _ hG hF

/-- **The order estimate along a truncated branch.** For a path `ram` of steps with positive slopes
and nonzero roots there are `C` and `e ≥ 1` such that: for every nonempty path `con` of such steps
with `p = 1`, the point `(X, Y)` at the start of `con ++ ram` lying over `(0, s)` at its end has
`ord X > 0` and `ord Y = e`; and if every exponent of the polynomial at the end of the path has
second coordinate at least `M`, then `ord P(X, Y) ≥ M` and
`ord ∂P/∂G (X, Y) ≥ M − C − ∑_{(q, c) ∈ con} den q − 1`. -/
theorem branch_estimate (P : MvPolynomial (Fin 2) ℂ) (ram : List (ℚ × ℂ))
    (hram : ∀ s ∈ ram, 0 < s.1 ∧ s.2 ≠ 0) :
    ∃ (C : ℤ) (e : ℕ), 0 < e ∧
      ∀ (con : List (ℚ × ℂ)), con ≠ [] →
        (∀ s ∈ con, 0 < s.1 ∧ s.2 ≠ 0 ∧ s.1.num.natAbs = 1) →
        ∀ (X Y : LaurentSeries ℂ), liftPt (con ++ ram) (0, sVar) = (X, Y) →
          0 < X.orderTop ∧ Y.orderTop = ((e : ℤ) : WithTop ℤ) ∧
          ∀ M : ℕ, (∀ m ∈ (polyChain P (con ++ ram)).support, M ≤ m 1) →
            ((M : ℤ) : WithTop ℤ) ≤ (MvPolynomial.aeval ![X, Y] P).orderTop ∧
            (((M : ℤ) - C - (con.map (fun s => (s.1.den : ℤ))).sum - 1 : ℤ) : WithTop ℤ) ≤
              (MvPolynomial.aeval ![X, Y] (MvPolynomial.pderiv 0 P)).orderTop := by
  refine ⟨branchLoss ram 1, branchDegree ram 1, branchDegree_pos ram 1 hram (by decide), ?_⟩
  intro con _ hcon X Y hXY
  let path := con ++ ram
  have hpath : ∀ s ∈ path, 0 < s.1 ∧ s.2 ≠ 0 := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact ⟨(hcon s hs).1, (hcon s hs).2.1⟩
    · exact hram s hs
  have hp : ∀ s ∈ con, s.1.num.natAbs = 1 := fun s hs => (hcon s hs).2.2
  have hx₀ : 0 < (0 : BranchK).orderTop := by simp [HahnSeries.orderTop_zero]
  have hy₀ : sVar.orderTop = ((1 : ℤ) : WithTop ℤ) := by simpa using orderTop_sVar
  have hdegree : branchDegree path 1 = branchDegree ram 1 := by
    change branchDegree (con ++ ram) 1 = _
    rw [branchDegree_append, branchDegree_one con hp]
  have hloss : branchLoss path 1 = branchLoss ram 1 + (con.map (fun s => (s.1.den : ℤ))).sum := by
    change branchLoss (con ++ ram) 1 = _
    rw [branchLoss_append, branchDegree_one con hp, branchLoss_one con hp, add_comm]
  have horders := liftPt_orders path (0, sVar) 1 hpath (by decide) hx₀ hy₀
  change liftPt path (0, sVar) = (X, Y) at hXY
  rw [hXY, hdegree] at horders
  refine ⟨horders.1, horders.2, ?_⟩
  intro M hM
  let t : BranchD × BranchD := (⟨X, 1⟩, ⟨Y, 0⟩)
  have htx : t.1.fst = (liftPt path (0, sVar)).1 := (congrArg Prod.fst hXY).symm
  have hty : t.2.fst = (liftPt path (0, sVar)).2 := (congrArg Prod.snd hXY).symm
  have htg : (0 : WithTop ℤ) ≤ t.1.snd.orderTop := HahnSeries.orderTop_one.ge
  have htf : (0 : WithTop ℤ) ≤ t.2.snd.orderTop := by simp [t, HahnSeries.orderTop_zero]
  obtain ⟨w, E, hwx, hwy, hwg, hwf, hE, hEdu, hPE⟩ :=
    branchTransport P path hpath (0, sVar) 1 (by decide) hx₀ hy₀ t htx hty 0 htg htf
  have hw : w = (⟨0, w.1.snd⟩, ⟨sVar, w.2.snd⟩) :=
    Prod.ext (TrivSqZeroExt.ext hwx rfl) (TrivSqZeroExt.ext hwy rfl)
  obtain ⟨hbot, hbotdu⟩ := branchEval_bottom (polyChain P path) M (branchLoss path 1)
    w.1.snd w.2.snd (by simpa only [zero_sub] using hwg) (by simpa only [zero_sub] using hwf) hM
  rw [← hw] at hbot hbotdu
  constructor
  · have heval : MvPolynomial.aeval ![X, Y] P = (E * branchEval (polyChain P path) w).fst :=
      (branchEval_fst P t).symm.trans (congrArg TrivSqZeroExt.fst hPE)
    rwa [heval, TrivSqZeroExt.fst_mul, HahnSeries.orderTop_mul, hE, zero_add]
  · have heval : MvPolynomial.aeval ![X, Y] (MvPolynomial.pderiv 0 P) =
        (E * branchEval (polyChain P path) w).snd :=
      (branchEval_root_snd P X Y).symm.trans (congrArg TrivSqZeroExt.snd hPE)
    rw [heval, DualNumber.snd_mul]
    have hb : (M : ℤ) - branchLoss ram 1 - (con.map (fun s => (s.1.den : ℤ))).sum - 1 =
        (M : ℤ) - branchLoss path 1 - 1 := by
      rw [hloss]
      ring
    rw [hb]
    apply orderTop_add_bound
    · simpa only [zero_add] using
        orderTop_mul_bound 0 ((M : ℤ) - branchLoss path 1 - 1) hE.ge hbotdu
    · have hle : (((M : ℤ) - branchLoss path 1 - 1 : ℤ) : WithTop ℤ) ≤
          ((-branchLoss path 1 + (M : ℤ) : ℤ) : WithTop ℤ) := by
        exact WithTop.coe_le_coe.mpr (by omega)
      exact hle.trans (orderTop_mul_bound (-branchLoss path 1) (M : ℤ)
        (by simpa only [zero_sub] using hEdu) hbot)

end NewtonTree.Section4
