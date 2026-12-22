import NewtonTreeSection2.Basic

/-! # Section 2: mixed monomials on a band of slopes (Lemma 2.4)

For a pair `(A, G, F)`, positive exponents `i, j`, and slopes `0 ≤ q' < q'' ≤ ∞`, the part of the
Milnor fiber of `G^i F^j` on the band `q' v(G) < v(F) < q'' v(G)` (with `GF ≠ 0`) is the sum of the
values of `𝒜^{(i, j)}` at the walls inside `(q', q'')` minus its values on the open cells into which
these walls cut `(q', q'')`.

* `slopeBand q' q''`: the band `q' v(G) < v(F) < q'' v(G)` in `Γ²`, with no upper condition for
  `q'' = ∞` (`q'' : WithTop ℚ`), written multiplicatively as
  `t 0 ^ |num q'| < t 1 ^ den q'` and `t 1 ^ den q'' < t 0 ^ |num q''|`; a rational polyhedral set
  (`isRationalPolyhedralSet_slopeBand`).
* `bandWalls W q' q''`: the points of `W` in the open interval `(q', q'')`.
* `upperEnd q''`: `{q''}` for finite `q''`, and `∅` for `q'' = ∞`.
* `bandCellRep W q' q'' w`: for `w = q'` or `w` a point of `bandWalls W q' q''`, a rational point of
  the open cell of `(q', q'')` that starts at `w` (the midpoint of `w` and the next point of
  `bandWalls W q' q'' ∪ upperEnd q''`, or `w + 1` if there is none). Since `𝒜^{(i, j)}` is constant
  on the cell, its value there is the value on the cell.
* **Lemma 2.4** (`lemma_2_4`), stated for every finite `W ⊆ ℚ⁺` off which `𝒜^{(i, j)}` is constant,
  in particular for the set `W_sl` of Lemma 2.3. -/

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
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section4 hiding pairMap pairMap_graph_definable

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-! ## The band of slopes and its cells -/

/-- The band `q' v(G) < v(F) < q'' v(G)` in `Γ²` (for `q' ≥ 0`), with no upper condition when
`q'' = ∞`. In the multiplicative notation of `Γ`: `t₀^{|num q'|} < t₁^{den q'}`, and
`t₁^{den r} < t₀^{|num r|}` when `q'' = r` is finite. -/
def slopeBand (q' : ℚ) (q'' : WithTop ℚ) : Set (Fin 2 → GammaU) :=
  {t | t 0 ^ q'.num.natAbs < t 1 ^ q'.den ∧
    ∀ r : ℚ, q'' = (r : WithTop ℚ) → t 1 ^ r.den < t 0 ^ r.num.natAbs}

/-- The band `slopeBand q' q''` is a rational polyhedral set. -/
theorem isRationalPolyhedralSet_slopeBand (q' : ℚ) (q'' : WithTop ℚ) :
    IsRationalPolyhedralSet (slopeBand q' q'') := by
  have hzero : ratVal 0 = 1 := DiamondIntegral.Section8.Hm.qpow_zero' ambient
  cases q'' with
  | top =>
    refine ⟨1, ![![-(q'.num.natAbs : ℤ), (q'.den : ℤ)] ], ![0], fun b => !(b 0), ?_⟩
    ext t
    simp only [slopeBand, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.not_eq_true', decide_eq_false_iff_not,
      hzero, zpow_neg, zpow_natCast, inv_mul_le_iff_le_mul, mul_one, not_le,
      WithTop.top_ne_coe, IsEmpty.forall_iff, forall_const, and_true]
  | coe r =>
    refine ⟨2, ![![-(q'.num.natAbs : ℤ), (q'.den : ℤ)], ![(r.num.natAbs : ℤ), -(r.den : ℤ)] ],
      ![0, 0], fun b => !(b 0) && !(b 1), ?_⟩
    ext t
    simp only [slopeBand, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, hzero, zpow_neg, zpow_natCast, inv_mul_le_iff_le_mul,
      mul_inv_le_iff_le_mul, mul_one, one_mul, not_le, WithTop.coe_eq_coe, forall_eq']

/-- The points of `W` in the open interval `(q', q'')`. -/
def bandWalls (W : Finset ℚ) (q' : ℚ) (q'' : WithTop ℚ) : Finset ℚ :=
  W.filter (fun w => q' < w ∧ (w : WithTop ℚ) < q'')

/-- The upper end of the interval as a finite set: `{r}` if `q'' = r` is finite, `∅` if
`q'' = ∞`. -/
def upperEnd (q'' : WithTop ℚ) : Finset ℚ :=
  WithTop.recTopCoe ∅ (fun r => {r}) q''

/-- For `w = q'` or `w` a point of `W` in `(q', q'')`: a rational point of the open cell of
`(q', q'')` that starts at `w`, namely the midpoint of `w` and the next point of
`bandWalls W q' q'' ∪ upperEnd q''`, or `w + 1` if there is no such point. -/
def bandCellRep (W : Finset ℚ) (q' : ℚ) (q'' : WithTop ℚ) (w : ℚ) : ℚ :=
  cellMid (bandWalls W q' q'' ∪ upperEnd q'') w

/-! ## Open rational intervals and step integrals -/

private theorem ratVal_zero : ratVal 0 = 1 :=
  DiamondIntegral.Section8.Hm.qpow_zero' ambient

private theorem ratVal_le_iff {a b : ℚ} : ratVal a ≤ ratVal b ↔ a ≤ b :=
  DiamondIntegral.Section8.Hm.qpow_le_iff ambient

private theorem ratVal_lt_iff {a b : ℚ} : ratVal a < ratVal b ↔ a < b :=
  DiamondIntegral.Section8.Hm.qpow_lt_iff ambient

private theorem ratVal_inj {a b : ℚ} : ratVal a = ratVal b ↔ a = b :=
  ⟨fun h => le_antisymm (ratVal_le_iff.mp h.le) (ratVal_le_iff.mp h.ge), fun h => by rw [h]⟩

private theorem one_lt_ratVal_iff {q : ℚ} : 1 < ratVal q ↔ 0 < q := by
  rw [← ratVal_zero, ratVal_lt_iff]

private theorem ratVal_neg (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  have h := DiamondIntegral.Section8.Truncation.qpow_add' ambient q (-q)
  rw [add_neg_cancel, DiamondIntegral.Section8.Hm.qpow_zero' ambient] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- The bounded open rational interval `(a, b) ⊆ Γ`. -/
private def ratIoo (a b : ℚ) : Set (Fin 1 → GammaU) :=
  {s | ratVal a < s 0 ∧ s 0 < ratVal b}

private theorem isRationalPolyhedralSet_ratIoo (a b : ℚ) :
    IsRationalPolyhedralSet (ratIoo a b) := by
  refine ⟨2, ![![1], ![-1] ], ![a, -b], fun c => !(c 0) && !(c 1), ?_⟩
  ext s
  simp only [ratIoo, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, zpow_one, zpow_neg, ratVal_neg, inv_le_inv_iff, not_le]

private theorem ratIoo_pos {a b : ℚ} (ha : 0 ≤ a) : ∀ s ∈ ratIoo a b, 1 < s 0 := by
  intro s hs
  have h0a : (1 : GammaU) ≤ ratVal a := by
    rw [← ratVal_zero]
    exact ratVal_le_iff.mpr ha
  exact lt_of_le_of_lt h0a hs.1

private theorem ratVal_closure_S (q : ℚ) :
    GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

open DiamondIntegral.Section4 in
private theorem ratVal_lt_definable (a : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | ratVal a < s 0} :=
  GammaMapOrder.lt_maps_definable S_base (fun _ => ratVal a) (fun s => s 0)
    (GammaDefinableMaps.constant_definable S_base (ratVal a) (ratVal_closure_S a))
    (GammaDefinableMaps.projection_definable S_base 0)

open DiamondIntegral.Section4 in
private theorem lt_ratVal_definable (b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | s 0 < ratVal b} :=
  GammaMapOrder.lt_maps_definable S_base (fun s => s 0) (fun _ => ratVal b)
    (GammaDefinableMaps.projection_definable S_base 0)
    (GammaDefinableMaps.constant_definable S_base (ratVal b) (ratVal_closure_S b))

open DiamondIntegral.Section4 in
private theorem le_ratVal_definable (b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | s 0 ≤ ratVal b} := by
  have hset : {s : Fin 1 → GammaU | s 0 ≤ ratVal b} =
      ({s : Fin 1 → GammaU | ratVal b < s 0})ᶜ := by
    ext s
    simp
  rw [hset]
  exact GammaRelationLogic.complement_definable_base S_base _ (ratVal_lt_definable b)

open DiamondIntegral.Section4 in
private theorem ratPoint_definable (a : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (ratPoint a) := by
  have hset : ratPoint a =
      ({s : Fin 1 → GammaU | s 0 < ratVal a})ᶜ ∩ ({s : Fin 1 → GammaU | ratVal a < s 0})ᶜ := by
    ext s
    simp only [ratPoint, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h => ⟨h.ge, h.le⟩, fun ⟨h1, h2⟩ => le_antisymm h2 h1⟩
  rw [hset]
  exact GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.complement_definable_base S_base _ (lt_ratVal_definable a))
    (GammaRelationLogic.complement_definable_base S_base _ (ratVal_lt_definable a))

open DiamondIntegral.Section4 in
private theorem ratIoo_definable (a b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (ratIoo a b) :=
  GammaRelationLogic.inter_definable_base S_base _ _
    (ratVal_lt_definable a) (lt_ratVal_definable b)

open DiamondIntegral.Section4 in
private theorem ratIoc_definable (a b : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (ratIoc a b) :=
  GammaRelationLogic.inter_definable_base S_base _ _
    (ratVal_lt_definable a) (le_ratVal_definable b)

open DiamondIntegral.Section4 in
private theorem posCell_definable (W : Finset ℚ) (r : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (posCell W r) := by
  let Wp := W.filter (fun x => 0 < x)
  have hpos : GammaOrderLogic.GammaDefinable S_base {s : Fin 1 → GammaU | 1 < s 0} := by
    have hset : {s : Fin 1 → GammaU | 1 < s 0} = {s : Fin 1 → GammaU | ratVal 0 < s 0} := by
      simp [ratVal_zero]
    rw [hset]
    exact ratVal_lt_definable 0
  have hcond : ∀ w : Wp, GammaOrderLogic.GammaDefinable S_base
      {s : Fin 1 → GammaU | (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} := by
    intro w
    rcases lt_trichotomy r w.val with hlt | heq | hgt
    · have hset : {s : Fin 1 → GammaU |
          (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} =
          {s : Fin 1 → GammaU | s 0 < ratVal w.val} := by
        ext s
        simp only [Set.mem_ofPred_eq, hlt, ne_of_lt hlt, iff_true, iff_false]
        exact ⟨fun h => h.1, fun h => ⟨h, ne_of_lt h⟩⟩
      rw [hset]
      exact lt_ratVal_definable w.val
    · have hset : {s : Fin 1 → GammaU |
          (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} =
          ratPoint w.val := by
        ext s
        simp only [Set.mem_ofPred_eq, ratPoint, heq, lt_irrefl, iff_false, iff_true]
        exact ⟨fun h => h.2, fun h => ⟨by simp [h], h⟩⟩
      rw [hset]
      exact ratPoint_definable w.val
    · have hset : {s : Fin 1 → GammaU |
          (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} =
          {s : Fin 1 → GammaU | ratVal w.val < s 0} := by
        ext s
        simp only [Set.mem_ofPred_eq, not_lt.mpr hgt.le, ne_of_gt hgt, iff_false]
        exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h.1) (Ne.symm h.2),
          fun h => ⟨not_lt.mpr h.le, ne_of_gt h⟩⟩
      rw [hset]
      exact ratVal_lt_definable w.val
  have hall : posCell W r = {s : Fin 1 → GammaU | 1 < s 0} ∩
      ⋂ w : Wp, {s : Fin 1 → GammaU |
        (s 0 < ratVal w.val ↔ r < w.val) ∧ (s 0 = ratVal w.val ↔ r = w.val)} := by
    ext s
    simp only [posCell, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Wp,
      Finset.mem_filter, and_imp]
  rw [hall]
  exact GammaRelationLogic.inter_definable_base S_base _ _ hpos
    (GammaQuantifierLogic.finite_iInter_definable_base S_base _ hcond)

open DiamondIntegral.Section4 in
private theorem union_definable_S {m : ℕ} {P₁ P₂ : Set (Fin m → GammaU)}
    (h₁ : GammaOrderLogic.GammaDefinable S_base P₁)
    (h₂ : GammaOrderLogic.GammaDefinable S_base P₂) :
    GammaOrderLogic.GammaDefinable S_base (P₁ ∪ P₂) := by
  have hset : P₁ ∪ P₂ = (P₁ᶜ ∩ P₂ᶜ)ᶜ := by
    ext x
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    tauto
  rw [hset]
  exact GammaRelationLogic.complement_definable_base S_base _
    (GammaRelationLogic.inter_definable_base S_base _ _
      (GammaRelationLogic.complement_definable_base S_base _ h₁)
      (GammaRelationLogic.complement_definable_base S_base _ h₂))

open DiamondIntegral.Section4 in
private theorem chiOf_empty_one :
    chiOf S_base (∅ : Set (Fin 1 → GammaU)) = 0 := by
  unfold chiOf
  split
  next h =>
    have he : GammaIndicators.indicatorFamily S_base ∅ h.1 = 0 := by
      apply Subtype.ext
      funext x
      simp [GammaIndicators.indicatorFamily]
    rw [he, map_zero]
  next => rfl

open DiamondIntegral.Section4 in
private theorem chiOf_ratPoint (a : ℚ) :
    chiOf S_base (ratPoint a) = 1 := by
  have hsing : ratPoint a = ({fun _ : Fin 1 => ratVal a} : Set (Fin 1 → GammaU)) := by
    ext s
    constructor
    · intro hs
      funext i
      rw [Subsingleton.elim i 0]
      exact hs
    · intro hs
      exact congrFun hs 0
  have hdef : GammaOrderLogic.GammaDefinable S_base
      ({fun _ : Fin 1 => ratVal a} : Set (Fin 1 → GammaU)) :=
    hsing ▸ ratPoint_definable a
  rw [hsing, chiOf_S _ hdef]
  exact eq_2_2_point S_context (fun _ : Fin 1 => ratVal a) hdef

open DiamondIntegral.Section4 in
private theorem chiOf_union_disjoint {m : ℕ} {P₁ P₂ : Set (Fin m → GammaU)}
    (h₁ : GammaOrderLogic.GammaDefinable S_base P₁)
    (h₂ : GammaOrderLogic.GammaDefinable S_base P₂)
    (hdisj : Disjoint P₁ P₂) :
    chiOf S_base (P₁ ∪ P₂) = chiOf S_base P₁ + chiOf S_base P₂ := by
  have hU : GammaOrderLogic.GammaDefinable S_base (P₁ ∪ P₂) := union_definable_S h₁ h₂
  unfold chiOf
  rw [dite_eq_left ⟨hU, S_context.small_real, S_context.small_gamma⟩,
    dite_eq_left ⟨h₁, S_context.small_real, S_context.small_gamma⟩,
    dite_eq_left ⟨h₂, S_context.small_real, S_context.small_gamma⟩,
    ← map_add]
  congr 1
  apply Subtype.ext
  funext x
  simp only [AddSubgroup.coe_add, Pi.add_apply, GammaIndicators.indicatorFamily]
  by_cases hx₁ : x ∈ P₁
  · have hx₂ : x ∉ P₂ := Set.disjoint_left.mp hdisj hx₁
    simp [hx₁, hx₂]
  · by_cases hx₂ : x ∈ P₂
    · simp [hx₁, hx₂]
    · simp [hx₁, hx₂]

open DiamondIntegral.Section4 in
private theorem stepIntegral_union_disjoint (W : Finset ℚ) (F : ℚ → KMuHatVar)
    {I₁ I₂ : Set (Fin 1 → GammaU)}
    (h₁ : GammaOrderLogic.GammaDefinable S_base I₁)
    (h₂ : GammaOrderLogic.GammaDefinable S_base I₂)
    (hdisj : Disjoint I₁ I₂) :
    stepIntegral W F (I₁ ∪ I₂) = stepIntegral W F I₁ + stepIntegral W F I₂ := by
  unfold stepIntegral
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Set.union_inter_distrib_right,
    chiOf_union_disjoint
      (GammaRelationLogic.inter_definable_base S_base _ _ h₁ (posCell_definable W r))
      (GammaRelationLogic.inter_definable_base S_base _ _ h₂ (posCell_definable W r))
      (hdisj.mono Set.inter_subset_left Set.inter_subset_left),
    add_zsmul]

private theorem stepIntegral_ratPoint {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (F : ℚ → KMuHatVar) {b : ℚ} (hb : b ∈ W) :
    stepIntegral W F (ratPoint b) = F b := by
  unfold stepIntegral
  have hb_pos : 0 < b := hW b hb
  have hb_rep : b ∈ cellReps W :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hb_pos⟩)
  rw [Finset.sum_eq_single b]
  · have hinter : ratPoint b ∩ posCell W b = ratPoint b := by
      ext s
      simp only [Set.mem_inter_iff, and_iff_left_iff_imp]
      intro hs
      have hs0 : s 0 = ratVal b := hs
      refine ⟨hs0 ▸ one_lt_ratVal_iff.mpr hb_pos, fun w _ _ => ?_⟩
      rw [hs0]
      exact ⟨ratVal_lt_iff, ratVal_inj⟩
    rw [hinter, chiOf_ratPoint, one_zsmul]
  · intro r _ hne
    have hinter : ratPoint b ∩ posCell W r = ∅ := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hs hcell
      have heq : r = b := (hcell.2 b hb hb_pos).2.mp hs
      exact hne heq
    rw [hinter, chiOf_empty_one, zero_zsmul]
  · intro hnot
    exact absurd hb_rep hnot

/-- The integral of a step function over a bounded open interval `(a, b)`, `0 ≤ a < b`, with
`b ∈ W`, is the sum of its jumps at the walls in `(a, b)` minus the left limit at `b`. -/
private theorem stepIntegral_ratIoo {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) {a b : ℚ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ∈ W) :
    stepIntegral W F (ratIoo a b) =
      (∑ w ∈ W.filter (fun w => a < w ∧ w < b), (F w - leftLimit F w)) - leftLimit F b := by
  have hb_pos : 0 < b := lt_of_le_of_lt ha hab
  have hIoc_b : stepIntegral W F (ratIoc 0 b) =
      ∑ w ∈ W.filter (fun w => w ≤ b), (F w - leftLimit F w) :=
    stepIntegral_ratIoc hW hF hb_pos
  have hpt_b : stepIntegral W F (ratPoint b) = F b := stepIntegral_ratPoint hW F hb
  have hdisj_pt : Disjoint (ratIoo a b) (ratPoint b) := by
    rw [Set.disjoint_left]
    intro s hs hpt
    exact ne_of_lt hs.2 hpt
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hunion : ratIoc 0 b = ratIoo 0 b ∪ ratPoint b := by
      ext s
      simp only [ratIoc, ratIoo, ratPoint, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨h0, hlt⟩
        · exact Or.inr heq
      · rintro (⟨h0, hlt⟩ | heq)
        · exact ⟨h0, hlt.le⟩
        · exact ⟨heq ▸ one_lt_ratVal_iff.mpr hb_pos |> fun h => by rwa [← ratVal_zero] at h, heq.le⟩
    have hsplit : stepIntegral W F (ratIoc 0 b) =
        stepIntegral W F (ratIoo 0 b) + stepIntegral W F (ratPoint b) := by
      rw [hunion]
      exact stepIntegral_union_disjoint W F (ratIoo_definable 0 b) (ratPoint_definable b) hdisj_pt
    have hfilt : W.filter (fun w => w ≤ b) =
        insert b (W.filter (fun w => 0 < w ∧ w < b)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hw, hwle⟩
        rcases eq_or_lt_of_le hwle with rfl | hwlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hw, hW w hw, hwlt⟩
      · rintro (rfl | ⟨hw, _, hwlt⟩)
        · exact ⟨hb, le_rfl⟩
        · exact ⟨hw, hwlt.le⟩
    have hb_not : b ∉ W.filter (fun w => 0 < w ∧ w < b) := by
      simp
    rw [hIoc_b, hfilt, Finset.sum_insert hb_not, hpt_b] at hsplit
    have hgoal : stepIntegral W F (ratIoo 0 b) =
        stepIntegral W F (ratIoo 0 b) + F b - F b := by abel
    rw [hgoal, ← hsplit]
    abel
  · have hIoc_a : stepIntegral W F (ratIoc 0 a) =
        ∑ w ∈ W.filter (fun w => w ≤ a), (F w - leftLimit F w) :=
      stepIntegral_ratIoc hW hF ha_pos
    have hdisj_a : Disjoint (ratIoc 0 a) (ratIoo a b ∪ ratPoint b) := by
      rw [Set.disjoint_left]
      rintro s ⟨_, hsa⟩ (⟨has, _⟩ | hsb)
      · exact not_lt_of_ge hsa has
      · exact not_lt_of_ge hsa (hsb ▸ ratVal_lt_iff.mpr hab)
    have hunion : ratIoc 0 b = ratIoc 0 a ∪ (ratIoo a b ∪ ratPoint b) := by
      ext s
      simp only [ratIoc, ratIoo, ratPoint, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h0, hsb⟩
        rcases le_or_gt (s 0) (ratVal a) with hsa | has
        · exact Or.inl ⟨h0, hsa⟩
        · rcases lt_or_eq_of_le hsb with hlt | heq
          · exact Or.inr (Or.inl ⟨has, hlt⟩)
          · exact Or.inr (Or.inr heq)
      · rintro (⟨h0, hsa⟩ | ⟨has, hlt⟩ | heq)
        · exact ⟨h0, hsa.trans (ratVal_le_iff.mpr hab.le)⟩
        · exact ⟨(ratVal_lt_iff.mpr ha_pos).trans has, hlt.le⟩
        · exact ⟨heq ▸ ratVal_lt_iff.mpr hb_pos, heq.le⟩
    have hsplit : stepIntegral W F (ratIoc 0 b) =
        stepIntegral W F (ratIoc 0 a) +
          (stepIntegral W F (ratIoo a b) + stepIntegral W F (ratPoint b)) := by
      rw [hunion,
        stepIntegral_union_disjoint W F (ratIoc_definable 0 a)
          (union_definable_S (ratIoo_definable a b) (ratPoint_definable b)) hdisj_a,
        stepIntegral_union_disjoint W F (ratIoo_definable a b) (ratPoint_definable b) hdisj_pt]
    have hsub : W.filter (fun w => w ≤ a) ⊆ W.filter (fun w => w ≤ b) := by
      intro w hw
      obtain ⟨hwW, hwa⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwW, hwa.trans hab.le⟩
    have hsdiff : W.filter (fun w => w ≤ b) \ W.filter (fun w => w ≤ a) =
        insert b (W.filter (fun w => a < w ∧ w < b)) := by
      ext w
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, not_and, not_le]
      constructor
      · rintro ⟨⟨hwW, hwb⟩, hnot⟩
        have hwa : a < w := hnot hwW
        rcases eq_or_lt_of_le hwb with rfl | hwlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hwW, hwa, hwlt⟩
      · rintro (rfl | ⟨hwW, hwa, hwlt⟩)
        · exact ⟨⟨hb, le_rfl⟩, fun _ => hab⟩
        · exact ⟨⟨hwW, hwlt.le⟩, fun _ => hwa⟩
    have hb_not : b ∉ W.filter (fun w => a < w ∧ w < b) := by
      simp
    have hsum_split :
        ∑ w ∈ W.filter (fun w => w ≤ b), (F w - leftLimit F w) =
          (F b - leftLimit F b) +
            (∑ w ∈ W.filter (fun w => a < w ∧ w < b), (F w - leftLimit F w)) +
            ∑ w ∈ W.filter (fun w => w ≤ a), (F w - leftLimit F w) := by
      rw [← Finset.sum_sdiff hsub, hsdiff, Finset.sum_insert hb_not]
    rw [hIoc_b, hIoc_a, hpt_b, hsum_split] at hsplit
    have hgoal : stepIntegral W F (ratIoo a b) =
        (∑ w ∈ W.filter (fun w => w ≤ a), (F w - leftLimit F w) +
          (stepIntegral W F (ratIoo a b) + F b)) -
          ∑ w ∈ W.filter (fun w => w ≤ a), (F w - leftLimit F w) - F b := by abel
    rw [hgoal, ← hsplit]
    abel

private theorem constantOffWalls_mono {X : Type*} {W W' : Finset ℚ} (hsub : W ⊆ W')
    {F : ℚ → X} (hF : ConstantOffWalls W F) : ConstantOffWalls W' F :=
  fun s s' hs hs' hsW' hs'W' hside =>
    hF s s' hs hs' (fun h => hsW' (hsub h)) (fun h => hs'W' (hsub h))
      (fun w hw => hside w (hsub hw))

private theorem cellMid_gt (W : Finset ℚ) (w : ℚ) : w < cellMid W w := by
  unfold cellMid
  split_ifs with h
  · have hm : w < (W.filter (fun x => w < x)).min' h :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    linarith
  · linarith

private theorem cellMid_lt_iff {W : Finset ℚ} {w v : ℚ} (hv : v ∈ W) :
    cellMid W w < v ↔ w < v := by
  constructor
  · intro hlt
    exact (cellMid_gt W w).trans hlt
  · intro hwv
    have hmem : v ∈ W.filter (fun x => w < x) := Finset.mem_filter.mpr ⟨hv, hwv⟩
    have hne : (W.filter (fun x => w < x)).Nonempty := ⟨v, hmem⟩
    unfold cellMid
    rw [dite_eq_left hne]
    have hle : (W.filter (fun x => w < x)).min' hne ≤ v := Finset.min'_le _ v hmem
    have hgt : w < (W.filter (fun x => w < x)).min' hne :=
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
    linarith

/-! ## Value correspondence between slope and `v(G)` on the Milnor fiber of `G^i F^j` -/

private theorem milnorOp_eq_of_milnorSlice_carrier_eq {m : ℕ}
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0)}
    {h₁ : GammaGroundMap D₁ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₂ : GammaGroundMap D₂ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    (hslice : (milnorSlice D₁ h₁).carrier = (milnorSlice D₂ h₂).carrier) :
    milnorOp D₁ h₁ = milnorOp D₂ h₂ := by
  unfold milnorOp VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq hslice)

private theorem cEval_monomial (i j : ℕ) (ab : Fin 2 → VFU) :
    cEval (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) ab = ab 0 ^ i * ab 1 ^ j := by
  simp only [cEval, DiamondIntegral.Section8.Milnor.fN, map_mul, map_pow, MvPolynomial.map_X,
    MvPolynomial.eval_X]

/-- The rational value `α = 1 / (i + j s)` of `v(G)` on the Milnor fiber `i v(G) + j v(F) = 1`
corresponding to a slope `s = v(F) / v(G) ≥ 0`. -/
private def alphaOfSlope (i j : ℕ) (s : ℚ) : ℚ :=
  ((i : ℚ) + (j : ℚ) * s)⁻¹

/-- The slope `s = (1 − i α) / (j α)` corresponding to a value `α = v(G)`. -/
private def slopeOfAlpha (i j : ℕ) (α : ℚ) : ℚ :=
  (1 - (i : ℚ) * α) / ((j : ℚ) * α)

/-- The lower endpoint `α_lo` of the value interval `J = (α_lo, α_hi)` for `v(G)`: `0` when
`q'' = ∞` and `1 / (i + j r)` when `q'' = r` is finite. -/
private def bandLowerAlpha (i j : ℕ) (q'' : WithTop ℚ) : ℚ :=
  WithTop.recTopCoe 0 (alphaOfSlope i j) q''

private theorem i_add_j_mul_pos {i j : ℕ} (hi : 0 < i) {s : ℚ} (hs : 0 ≤ s) :
    0 < (i : ℚ) + (j : ℚ) * s := by
  have hi' : (0 : ℚ) < (i : ℚ) := Nat.cast_pos.mpr hi
  have hj' : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  nlinarith

private theorem alphaOfSlope_pos {i j : ℕ} (hi : 0 < i) {s : ℚ} (hs : 0 ≤ s) :
    0 < alphaOfSlope i j s :=
  inv_pos.mpr (i_add_j_mul_pos hi hs)

private theorem alphaOfSlope_lt_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {s₁ s₂ : ℚ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    alphaOfSlope i j s₂ < alphaOfSlope i j s₁ ↔ s₁ < s₂ := by
  have h1 : 0 < (i : ℚ) + (j : ℚ) * s₁ := i_add_j_mul_pos hi hs₁
  have h2 : 0 < (i : ℚ) + (j : ℚ) * s₂ := i_add_j_mul_pos hi hs₂
  have hj' : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
  unfold alphaOfSlope
  rw [inv_lt_inv₀ h2 h1]
  constructor <;> intro h <;> nlinarith

private theorem alphaOfSlope_injOn {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (S : Set ℚ)
    (hS : ∀ s ∈ S, 0 ≤ s) : Set.InjOn (alphaOfSlope i j) S := by
  intro s₁ hs₁ s₂ hs₂ heq
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · exact absurd ((alphaOfSlope_lt_iff hi hj (hS s₁ hs₁) (hS s₂ hs₂)).mpr hlt) (by rw [heq]; exact lt_irrefl _)
  · rfl
  · exact absurd ((alphaOfSlope_lt_iff hi hj (hS s₂ hs₂) (hS s₁ hs₁)).mpr hgt) (by rw [heq]; exact lt_irrefl _)

private theorem alphaOfSlope_slopeOfAlpha {i j : ℕ} (hj : 0 < j)
    {α : ℚ} (hα : 0 < α) :
    alphaOfSlope i j (slopeOfAlpha i j α) = α := by
  have hjne : (j : ℚ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hαne : α ≠ 0 := hα.ne'
  unfold alphaOfSlope slopeOfAlpha
  field_simp [hjne, hαne]
  ring

private theorem lt_slopeOfAlpha_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {w α : ℚ} (hw : 0 ≤ w) (hα : 0 < α) :
    w < slopeOfAlpha i j α ↔ α < alphaOfSlope i j w := by
  have hj' : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
  have hden : 0 < (i : ℚ) + (j : ℚ) * w := i_add_j_mul_pos hi hw
  have hjα : 0 < (j : ℚ) * α := mul_pos hj' hα
  unfold slopeOfAlpha alphaOfSlope
  rw [lt_div_iff₀ hjα, inv_eq_one_div, lt_div_iff₀ hden]
  constructor <;> intro h <;> linarith

private theorem slopeOfAlpha_lt_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {v α : ℚ} (hv : 0 ≤ v) (hα : 0 < α) :
    slopeOfAlpha i j α < v ↔ alphaOfSlope i j v < α := by
  have hj' : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
  have hden : 0 < (i : ℚ) + (j : ℚ) * v := i_add_j_mul_pos hi hv
  have hjα : 0 < (j : ℚ) * α := mul_pos hj' hα
  unfold slopeOfAlpha alphaOfSlope
  rw [div_lt_iff₀ hjα, inv_eq_one_div, div_lt_iff₀ hden]
  constructor <;> intro h <;> linarith

private theorem bandLowerAlpha_nonneg {i j : ℕ} (hi : 0 < i)
    {q' : ℚ} {q'' : WithTop ℚ} (hq' : 0 ≤ q') (hq : (q' : WithTop ℚ) < q'') :
    0 ≤ bandLowerAlpha i j q'' := by
  cases q'' with
  | top => exact le_rfl
  | coe r =>
    have hr : 0 ≤ r := hq'.trans (WithTop.coe_lt_coe.mp hq).le
    exact (alphaOfSlope_pos hi hr).le

private theorem bandLowerAlpha_lt_alphaOfSlope {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q : ℚ} {q'' : WithTop ℚ} (hq0 : 0 ≤ q) (hq : (q : WithTop ℚ) < q'') :
    bandLowerAlpha i j q'' < alphaOfSlope i j q := by
  cases q'' with
  | top => exact alphaOfSlope_pos hi hq0
  | coe r =>
    have hqr : q < r := WithTop.coe_lt_coe.mp hq
    exact (alphaOfSlope_lt_iff hi hj hq0 (hq0.trans hqr.le)).mpr hqr

private theorem rat_natAbs_eq_mul_den {q : ℚ} (hq : 0 ≤ q) :
    ((q.num.natAbs : ℕ) : ℚ) = q * (q.den : ℚ) := by
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  have hcast : ((q.num.natAbs : ℕ) : ℚ) = (q.num : ℚ) := by
    rw [← Int.cast_natCast, hnum]
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc ((q.num.natAbs : ℕ) : ℚ)
      = (q.num : ℚ) := hcast
    _ = ((q.num : ℚ) / (q.den : ℚ)) * (q.den : ℚ) := (div_mul_cancel₀ _ hden).symm
    _ = q * (q.den : ℚ) := by rw [Rat.num_div_den]

private theorem gamma_slope_lower_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q : ℚ} (hq : 0 ≤ q) {γG γF : GammaU} (hM : γG ^ i * γF ^ j = tVal) :
    γG ^ q.num.natAbs < γF ^ q.den ↔ γG < ratVal (alphaOfSlope i j q) := by
  open DiamondIntegral.Section8.GammaCells in
  have hιM : (i : ℚ) • ι γG + (j : ℚ) • ι γF = ι tVal := by
    have h := congrArg ι hM
    rwa [ι_mul, ι_npow, ι_npow, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have hden : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.pos
  have hj' : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
  have hsum : (0 : ℚ) < (i : ℚ) + (j : ℚ) * q := i_add_j_mul_pos hi hq
  rw [← ι_lt_iff (γ := γG ^ q.num.natAbs), ← ι_lt_iff (γ := γG), ι_npow, ι_npow, ι_qpow,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    rat_natAbs_eq_mul_den hq, mul_comm q (q.den : ℚ), mul_smul,
    smul_lt_smul_iff_of_pos_left hden]
  calc
    q • ι γG < ι γF
        ↔ (j : ℚ) • (q • ι γG) < (j : ℚ) • ι γF := (smul_lt_smul_iff_of_pos_left hj').symm
    _ ↔ (i : ℚ) • ι γG + (j : ℚ) • (q • ι γG) < (i : ℚ) • ι γG + (j : ℚ) • ι γF :=
        (add_lt_add_iff_left _).symm
    _ ↔ ((i : ℚ) + (j : ℚ) * q) • ι γG < ι tVal := by
        rw [smul_smul, ← add_smul, hιM]
    _ ↔ ((i : ℚ) + (j : ℚ) * q)⁻¹ • (((i : ℚ) + (j : ℚ) * q) • ι γG) <
          ((i : ℚ) + (j : ℚ) * q)⁻¹ • ι tVal :=
        (smul_lt_smul_iff_of_pos_left (inv_pos.mpr hsum)).symm
    _ ↔ ι γG < alphaOfSlope i j q • ι tVal := by
        rw [inv_smul_smul₀ hsum.ne', alphaOfSlope]

private theorem gamma_slope_upper_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {r : ℚ} (hr : 0 ≤ r) {γG γF : GammaU} (hM : γG ^ i * γF ^ j = tVal) :
    γF ^ r.den < γG ^ r.num.natAbs ↔ ratVal (alphaOfSlope i j r) < γG := by
  open DiamondIntegral.Section8.GammaCells in
  have hιM : (i : ℚ) • ι γG + (j : ℚ) • ι γF = ι tVal := by
    have h := congrArg ι hM
    rwa [ι_mul, ι_npow, ι_npow, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have hden : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.pos
  have hj' : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
  have hsum : (0 : ℚ) < (i : ℚ) + (j : ℚ) * r := i_add_j_mul_pos hi hr
  rw [← ι_lt_iff (γ := γF ^ r.den), ← ι_lt_iff (γ := ratVal (alphaOfSlope i j r)), ι_npow, ι_npow,
    ι_qpow, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    rat_natAbs_eq_mul_den hr, mul_comm r (r.den : ℚ), mul_smul,
    smul_lt_smul_iff_of_pos_left hden]
  calc
    ι γF < r • ι γG
        ↔ (j : ℚ) • ι γF < (j : ℚ) • (r • ι γG) := (smul_lt_smul_iff_of_pos_left hj').symm
    _ ↔ (i : ℚ) • ι γG + (j : ℚ) • ι γF < (i : ℚ) • ι γG + (j : ℚ) • (r • ι γG) :=
        (add_lt_add_iff_left _).symm
    _ ↔ ι tVal < ((i : ℚ) + (j : ℚ) * r) • ι γG := by
        rw [smul_smul, ← add_smul, hιM]
    _ ↔ ((i : ℚ) + (j : ℚ) * r)⁻¹ • ι tVal <
          ((i : ℚ) + (j : ℚ) * r)⁻¹ • (((i : ℚ) + (j : ℚ) * r) • ι γG) :=
        (smul_lt_smul_iff_of_pos_left (inv_pos.mpr hsum)).symm
    _ ↔ alphaOfSlope i j r • ι tVal < ι γG := by
        rw [inv_smul_smul₀ hsum.ne', alphaOfSlope]

private theorem gamma_slope_eq_iff {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {s : ℚ} (hs : 0 ≤ s) {γG γF : GammaU} (hM : γG ^ i * γF ^ j = tVal) :
    γF ^ s.den = γG ^ s.num.natAbs ↔ γG = ratVal (alphaOfSlope i j s) := by
  open DiamondIntegral.Section8.GammaCells in
  have hιM : (i : ℚ) • ι γG + (j : ℚ) • ι γF = ι tVal := by
    have h := congrArg ι hM
    rwa [ι_mul, ι_npow, ι_npow, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  have hden : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hj' : (j : ℚ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
  have hsum : (i : ℚ) + (j : ℚ) * s ≠ 0 := (i_add_j_mul_pos hi hs).ne'
  rw [← ι_inj (γ := γF ^ s.den), ← ι_inj (γ := γG), ι_npow, ι_npow, ι_qpow,
    ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ,
    rat_natAbs_eq_mul_den hs, mul_comm s (s.den : ℚ), mul_smul,
    smul_right_inj hden]
  calc
    ι γF = s • ι γG
        ↔ (j : ℚ) • ι γF = (j : ℚ) • (s • ι γG) := (smul_right_inj hj').symm
    _ ↔ (i : ℚ) • ι γG + (j : ℚ) • ι γF = (i : ℚ) • ι γG + (j : ℚ) • (s • ι γG) :=
        (add_right_inj _).symm
    _ ↔ ι tVal = ((i : ℚ) + (j : ℚ) * s) • ι γG := by
        rw [smul_smul, ← add_smul, hιM]
    _ ↔ ((i : ℚ) + (j : ℚ) * s)⁻¹ • ι tVal =
          ((i : ℚ) + (j : ℚ) * s)⁻¹ • (((i : ℚ) + (j : ℚ) * s) • ι γG) :=
        (smul_right_inj (inv_ne_zero hsum)).symm
    _ ↔ ι γG = alphaOfSlope i j s • ι tVal := by
        rw [inv_smul_smul₀ hsum, alphaOfSlope, eq_comm]

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private theorem milnor_monomial_values {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {g f : VFU}
    (hrv : Section2.rv 𝕌 (g ^ i * f ^ j) = Section2.rv 𝕌 tElem) :
    ∃ γG γF : GammaU,
      γG.val = Values.vfValueHom g ∧ γF.val = Values.vfValueHom f ∧ γG ^ i * γF ^ j = tVal := by
  have hv : Values.vfValueHom (g ^ i * f ^ j) = tVal.val := by
    have h := congrArg Values.vrv hrv
    change Values.vfValueHom (g ^ i * f ^ j) = Values.vfValueHom tElem at h
    rwa [DiamondIntegral.Section8.Milnor.value_tN ambient] at h
  have hg : g ≠ 0 := by
    intro h0
    rw [h0, zero_pow hi.ne', zero_mul, map_zero, ← Values.infinity_eq_zero] at hv
    exact tVal.property hv.symm
  have hf : f ≠ 0 := by
    intro h0
    rw [h0, zero_pow hj.ne', mul_zero, map_zero, ← Values.infinity_eq_zero] at hv
    exact tVal.property hv.symm
  let γG : GammaU := ⟨Values.vfValueHom g, vfValueHom_ne_infinity hg⟩
  let γF : GammaU := ⟨Values.vfValueHom f, vfValueHom_ne_infinity hf⟩
  refine ⟨γG, γF, rfl, rfl, Subtype.ext ?_⟩
  change Values.gammaValHom (γG ^ i * γF ^ j) = tVal.val
  rw [map_mul, map_pow, map_pow]
  change γG.val ^ i * γF.val ^ j = tVal.val
  rw [← map_pow Values.vfValueHom g i, ← map_pow Values.vfValueHom f j,
    ← map_mul Values.vfValueHom, hv]

/-! ## Step 1: identifying the band slice with `v(G) ∈ J` -/

private theorem milnorOnValuesTuple_slopeBand_eq_ratIoo
    (hP : IsPair A G F) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q' : ℚ} {q'' : WithTop ℚ} (hq' : 0 ≤ q') (hq : (q' : WithTop ℚ) < q'') :
    milnorOnValuesTuple (setCToS0 A)
        (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 (pairMap G F)) (slopeBand q' q'') (isRationalPolyhedralSet_slopeBand q' q'') =
      milnorOnValues (setCToS0 A)
        (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 G) (ratIoo (bandLowerAlpha i j q'') (alphaOfSlope i j q'))
        (isRationalPolyhedralSet_ratIoo _ _) := by
  unfold milnorOnValuesTuple milnorOnValues
  apply milnorOp_eq_of_milnorSlice_carrier_eq
  ext x
  constructor
  · rintro ⟨⟨y, ⟨a, rfl, t, ht, htval⟩⟩, rfl, hrv⟩
    have hrv' : Section2.rv 𝕌 ((G ⟨a.val, a.property⟩).val 0 ^ i *
        (F ⟨a.val, a.property⟩).val 0 ^ j) = Section2.rv 𝕌 tElem := by
      have hce : cEval (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)
          ![(G ⟨a.val, a.property⟩).val 0, (F ⟨a.val, a.property⟩).val 0] =
          (G ⟨a.val, a.property⟩).val 0 ^ i * (F ⟨a.val, a.property⟩).val 0 ^ j :=
        cEval_monomial i j _
      rw [← hce]
      exact hrv
    obtain ⟨γG, γF, hγG, hγF, hM⟩ := milnor_monomial_values hi hj hrv'
    have ht0 : t 0 = γG := Subtype.ext ((htval 0).trans hγG.symm)
    have ht1 : t 1 = γF := Subtype.ext ((htval 1).trans hγF.symm)
    have hlt_hi : γG < ratVal (alphaOfSlope i j q') :=
      (gamma_slope_lower_iff hi hj hq' hM).mp (ht0 ▸ ht1 ▸ ht.1)
    have hgt_lo : ratVal (bandLowerAlpha i j q'') < γG := by
      cases q'' with
      | top =>
        change ratVal 0 < γG
        rw [ratVal_zero]
        have hposG := hP.1 ⟨a.val, a.property⟩
        change 1 < γG.val
        rwa [hγG]
      | coe r =>
        have hr : 0 ≤ r := hq'.trans (WithTop.coe_lt_coe.mp hq).le
        exact (gamma_slope_upper_iff hi hj hr hM).mp (ht0 ▸ ht1 ▸ ht.2 r rfl)
    refine ⟨⟨a.val, ⟨a, rfl, fun _ => γG, ⟨hgt_lo, hlt_hi⟩, hγG⟩⟩, rfl, ?_⟩
    exact hrv
  · rintro ⟨⟨y, ⟨a, rfl, s, hs, hsval⟩⟩, rfl, hrv⟩
    have hrv' : Section2.rv 𝕌 ((G ⟨a.val, a.property⟩).val 0 ^ i *
        (F ⟨a.val, a.property⟩).val 0 ^ j) = Section2.rv 𝕌 tElem := by
      have hce : cEval (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)
          ![(G ⟨a.val, a.property⟩).val 0, (F ⟨a.val, a.property⟩).val 0] =
          (G ⟨a.val, a.property⟩).val 0 ^ i * (F ⟨a.val, a.property⟩).val 0 ^ j :=
        cEval_monomial i j _
      rw [← hce]
      exact hrv
    obtain ⟨γG, γF, hγG, hγF, hM⟩ := milnor_monomial_values hi hj hrv'
    have hs0 : s 0 = γG := Subtype.ext (hsval.trans hγG.symm)
    have hlower : γG ^ q'.num.natAbs < γF ^ q'.den :=
      (gamma_slope_lower_iff hi hj hq' hM).mpr (hs0 ▸ hs.2)
    have hupper : ∀ r : ℚ, q'' = (r : WithTop ℚ) → γF ^ r.den < γG ^ r.num.natAbs := by
      intro r hr_eq
      subst hr_eq
      have hr : 0 ≤ r := hq'.trans (WithTop.coe_lt_coe.mp hq).le
      exact (gamma_slope_upper_iff hi hj hr hM).mpr (hs0 ▸ hs.1)
    refine ⟨⟨a.val, ⟨a, rfl, ![γG, γF], ⟨hlower, hupper⟩, fun k => ?_⟩⟩, rfl, hrv⟩
    fin_cases k
    · exact hγG
    · exact hγF

/-! ## Step 2: identifying the `v(G)`-slice function with `sliceMono` -/

private theorem sliceG_alphaOfSlope_eq_sliceMono
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {s : ℚ} (hs : 0 ≤ s) :
    sliceG (setCToS0 A)
        (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 G) (alphaOfSlope i j s) =
      sliceMono A G F i j s := by
  unfold sliceG sliceMono milnorOnValues milnorOnValuesTuple
  apply milnorOp_eq_of_milnorSlice_carrier_eq
  ext x
  constructor
  · rintro ⟨⟨y, ⟨a, rfl, u, hu, huval⟩⟩, rfl, hrv⟩
    have hrv' : Section2.rv 𝕌 ((G ⟨a.val, a.property⟩).val 0 ^ i *
        (F ⟨a.val, a.property⟩).val 0 ^ j) = Section2.rv 𝕌 tElem := by
      have hce : cEval (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)
          ![(G ⟨a.val, a.property⟩).val 0, (F ⟨a.val, a.property⟩).val 0] =
          (G ⟨a.val, a.property⟩).val 0 ^ i * (F ⟨a.val, a.property⟩).val 0 ^ j :=
        cEval_monomial i j _
      rw [← hce]
      exact hrv
    obtain ⟨γG, γF, hγG, hγF, hM⟩ := milnor_monomial_values hi hj hrv'
    have hu0 : u 0 = γG := Subtype.ext (huval.trans hγG.symm)
    have hray : γF ^ s.den = γG ^ s.num.natAbs :=
      (gamma_slope_eq_iff hi hj hs hM).mpr (hu0 ▸ hu)
    refine ⟨⟨a.val, ⟨a, rfl, ![γG, γF], hray, fun k => ?_⟩⟩, rfl, hrv⟩
    fin_cases k
    · exact hγG
    · exact hγF
  · rintro ⟨⟨y, ⟨a, rfl, t, ht, htval⟩⟩, rfl, hrv⟩
    have hrv' : Section2.rv 𝕌 ((G ⟨a.val, a.property⟩).val 0 ^ i *
        (F ⟨a.val, a.property⟩).val 0 ^ j) = Section2.rv 𝕌 tElem := by
      have hce : cEval (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j)
          ![(G ⟨a.val, a.property⟩).val 0, (F ⟨a.val, a.property⟩).val 0] =
          (G ⟨a.val, a.property⟩).val 0 ^ i * (F ⟨a.val, a.property⟩).val 0 ^ j :=
        cEval_monomial i j _
      rw [← hce]
      exact hrv
    obtain ⟨γG, γF, hγG, hγF, hM⟩ := milnor_monomial_values hi hj hrv'
    have ht0 : t 0 = γG := Subtype.ext ((htval 0).trans hγG.symm)
    have ht1 : t 1 = γF := Subtype.ext ((htval 1).trans hγF.symm)
    have hpt : γG = ratVal (alphaOfSlope i j s) :=
      (gamma_slope_eq_iff hi hj hs hM).mp (ht0 ▸ ht1 ▸ ht)
    exact ⟨⟨a.val, ⟨a, rfl, fun _ => γG, hpt, hγG⟩⟩, rfl, hrv⟩

private theorem sliceG_eq_sliceMono_slopeOfAlpha
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {α : ℚ} (hα : 0 < α)
    (hα_le : α ≤ alphaOfSlope i j 0) :
    sliceG (setCToS0 A)
        (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 G) α =
      sliceMono A G F i j (slopeOfAlpha i j α) := by
  have hs0 : 0 ≤ slopeOfAlpha i j α := by
    have hj' : (0 : ℚ) < (j : ℚ) := Nat.cast_pos.mpr hj
    have hi' : (0 : ℚ) < (i : ℚ) := Nat.cast_pos.mpr hi
    have hα' : (i : ℚ) * α ≤ 1 := by
      unfold alphaOfSlope at hα_le
      rw [mul_zero, add_zero, inv_eq_one_div, le_div_iff₀ hi'] at hα_le
      linarith
    exact div_nonneg (sub_nonneg.mpr hα') (mul_pos hj' hα).le
  have hback : alphaOfSlope i j (slopeOfAlpha i j α) = α :=
    alphaOfSlope_slopeOfAlpha hj hα
  conv_lhs => rw [← hback]
  exact sliceG_alphaOfSlope_eq_sliceMono A G F hi hj hs0

/-! ## Step 3: cell representatives, left limits, and reindexing -/

private theorem bandCellRep_gt (W : Finset ℚ) (q' : ℚ) (q'' : WithTop ℚ) (w : ℚ) :
    w < bandCellRep W q' q'' w :=
  cellMid_gt _ w

private theorem bandCellRep_lt_upper {W : Finset ℚ} {q' : ℚ} {q'' : WithTop ℚ} {w : ℚ}
    (hw : (w : WithTop ℚ) < q'') :
    (bandCellRep W q' q'' w : WithTop ℚ) < q'' := by
  cases q'' with
  | top => exact WithTop.coe_lt_top _
  | coe r =>
    rw [WithTop.coe_lt_coe] at hw ⊢
    have hr_mem : r ∈ bandWalls W q' (r : WithTop ℚ) ∪ upperEnd (r : WithTop ℚ) :=
      Finset.mem_union_right _ (Finset.mem_singleton_self r)
    exact (cellMid_lt_iff hr_mem).mpr hw

private theorem bandCellRep_lt_iff_of_mem_W {W : Finset ℚ} {q' : ℚ} {q'' : WithTop ℚ}
    {w : ℚ} (hq'w : q' ≤ w) (hwq'' : (w : WithTop ℚ) < q'') {v : ℚ} (hv : v ∈ W) :
    bandCellRep W q' q'' w < v ↔ w < v := by
  constructor
  · intro hlt
    exact (bandCellRep_gt W q' q'' w).trans hlt
  · intro hwv
    by_cases hvq'' : (v : WithTop ℚ) < q''
    · have hv_mem : v ∈ bandWalls W q' q'' ∪ upperEnd q'' :=
        Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hq'w.trans_lt hwv, hvq''⟩)
      exact (cellMid_lt_iff hv_mem).mpr hwv
    · have hlt_top : (bandCellRep W q' q'' w : WithTop ℚ) < (v : WithTop ℚ) :=
        lt_of_lt_of_le (bandCellRep_lt_upper hwq'') (le_of_not_gt hvq'')
      exact WithTop.coe_lt_coe.mp hlt_top

/-- For any `α ∈ (α_lo, α_hi]` (with `w = slopeOfAlpha i j α ∈ [q', q'')`), picking a rational
point `β` just left of `α` evaluates `leftLimit φ α` via `sliceMono` at a slope `t > w` lying in
the same `W`-cell as the right side of `w`. -/
private theorem exists_left_sample {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q' : ℚ} {q'' : WithTop ℚ} (hq' : 0 ≤ q') (hq : (q' : WithTop ℚ) < q'')
    {W W' : Finset ℚ} (hW : ∀ v ∈ W, 0 < v)
    {w : ℚ} (hq'w : q' ≤ w) (hwq'' : (w : WithTop ℚ) < q'') :
    ∃ β : ℚ,
      bandLowerAlpha i j q'' < β ∧ β < alphaOfSlope i j w ∧
      (∀ u ∈ W', ¬ (β ≤ u ∧ u < alphaOfSlope i j w)) ∧
      (∀ v ∈ W, slopeOfAlpha i j β < v ↔ w < v) := by
  set α := alphaOfSlope i j w
  have hw0 : 0 ≤ w := hq'.trans hq'w
  have hlo_lt : bandLowerAlpha i j q'' < α := bandLowerAlpha_lt_alphaOfSlope hi hj hw0 hwq''
  let S : Finset ℚ :=
    (insert (bandLowerAlpha i j q'') (W' ∪ W.image (alphaOfSlope i j))).filter (fun u => u < α)
  have hlo_mem : bandLowerAlpha i j q'' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hlo_lt⟩
  have hSne : S.Nonempty := ⟨bandLowerAlpha i j q'', hlo_mem⟩
  let m := S.max' hSne
  have hm_lt : m < α := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hlo_le : bandLowerAlpha i j q'' ≤ m := Finset.le_max' S _ hlo_mem
  let β := (m + α) / 2
  have hlo_β : bandLowerAlpha i j q'' < β := by dsimp [β]; linarith
  have hβ_lt : β < α := by dsimp [β]; linarith
  have hβ_pos : 0 < β := lt_of_le_of_lt (bandLowerAlpha_nonneg hi hq' hq) hlo_β
  refine ⟨β, hlo_β, hβ_lt, ?_, ?_⟩
  · rintro u hu ⟨hβu, huα⟩
    have huS : u ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_union_left _ hu), huα⟩
    have hum : u ≤ m := Finset.le_max' S u huS
    dsimp [β] at hβu
    linarith
  · intro v hv
    have hv0 : 0 ≤ v := (hW v hv).le
    rw [slopeOfAlpha_lt_iff hi hj hv0 hβ_pos]
    constructor
    · intro hvβ
      exact (alphaOfSlope_lt_iff hi hj hw0 hv0).mp (hvβ.trans hβ_lt)
    · intro hwv
      have hαv_lt : alphaOfSlope i j v < α := (alphaOfSlope_lt_iff hi hj hw0 hv0).mpr hwv
      have hαv_S : alphaOfSlope i j v ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hv)), hαv_lt⟩
      have hαv_le : alphaOfSlope i j v ≤ m := Finset.le_max' S _ hαv_S
      dsimp [β]
      linarith

/-- At a wall `α ∈ (α_lo, α_hi)` whose slope `s(α)` is not in `W`, the left jump of `φ` vanishes. -/
private theorem leftLimit_phi_of_not_mem_W {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q' : ℚ} {q'' : WithTop ℚ} (hq' : 0 ≤ q') (hq : (q' : WithTop ℚ) < q'')
    {W W' : Finset ℚ} (hW : ∀ v ∈ W, 0 < v)
    (hconst : ConstantOffWalls W (sliceMono A G F i j))
    (hconst' : ConstantOffWalls W'
      (sliceG (setCToS0 A) (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 G)))
    {α : ℚ} (hlo : bandLowerAlpha i j q'' < α) (hhi : α < alphaOfSlope i j q')
    (hnotW : slopeOfAlpha i j α ∉ W) :
    leftLimit
        (sliceG (setCToS0 A)
          (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
          (mapCToS0 G)) α =
      sliceG (setCToS0 A)
        (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 G) α := by
  set φ := sliceG (setCToS0 A)
    (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F)) (mapCToS0 G)
  have hα_pos : 0 < α := lt_of_le_of_lt (bandLowerAlpha_nonneg hi hq' hq) hlo
  set w := slopeOfAlpha i j α
  have hα_eq : alphaOfSlope i j w = α := alphaOfSlope_slopeOfAlpha hj hα_pos
  have hq'w : q' < w := (lt_slopeOfAlpha_iff hi hj hq' hα_pos).mpr hhi
  have hw_pos : 0 < w := lt_of_le_of_lt hq' hq'w
  have hwq'' : (w : WithTop ℚ) < q'' := by
    cases q'' with
    | top => exact WithTop.coe_lt_top w
    | coe r =>
      have hr : 0 ≤ r := hq'.trans (WithTop.coe_lt_coe.mp hq).le
      exact WithTop.coe_lt_coe.mpr ((slopeOfAlpha_lt_iff hi hj hr hα_pos).mpr hlo)
  obtain ⟨β, hlo_β, hβ_lt, hgap, hside⟩ :=
    exists_left_sample hi hj hq' hq hW hq'w.le hwq''
  rw [hα_eq] at hβ_lt hgap
  have hβ_pos : 0 < β := lt_of_le_of_lt (bandLowerAlpha_nonneg hi hq' hq) hlo_β
  have hlim : leftLimit φ α = φ β := leftLimit_eq hconst' hβ_pos hβ_lt hgap
  have hα_le0 : α ≤ alphaOfSlope i j 0 := by
    rcases eq_or_lt_of_le hq' with rfl | hq'_pos
    · exact hhi.le
    · exact hhi.le.trans ((alphaOfSlope_lt_iff hi hj le_rfl hq').mpr hq'_pos).le
  have hβ_le0 : β ≤ alphaOfSlope i j 0 := hβ_lt.le.trans hα_le0
  have ht_pos : 0 < slopeOfAlpha i j β :=
    hw_pos.trans ((lt_slopeOfAlpha_iff hi hj hw_pos.le hβ_pos).mpr (hα_eq.symm ▸ hβ_lt))
  have ht_notW : slopeOfAlpha i j β ∉ W := by
    intro hmem
    have hlt := (hside _ hmem).mpr ((lt_slopeOfAlpha_iff hi hj hw_pos.le hβ_pos).mpr
      (hα_eq.symm ▸ hβ_lt))
    exact lt_irrefl _ hlt
  rw [hlim]
  dsimp only [φ]
  rw [sliceG_eq_sliceMono_slopeOfAlpha A G F hi hj hβ_pos hβ_le0,
    sliceG_eq_sliceMono_slopeOfAlpha A G F hi hj hα_pos hα_le0]
  exact hconst _ w ht_pos hw_pos ht_notW hnotW hside

/-- At `α = alphaOfSlope i j w` for `w = q'` or `w ∈ bandWalls W q' q''`, the left limit
`φ(α⁻)` equals `sliceMono A G F i j (bandCellRep W q' q'' w)`. -/
private theorem leftLimit_phi_alphaOfSlope {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q' : ℚ} {q'' : WithTop ℚ} (hq' : 0 ≤ q') (hq : (q' : WithTop ℚ) < q'')
    {W W' : Finset ℚ} (hW : ∀ v ∈ W, 0 < v)
    (hconst : ConstantOffWalls W (sliceMono A G F i j))
    (hconst' : ConstantOffWalls W'
      (sliceG (setCToS0 A) (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 G)))
    {w : ℚ} (hq'w : q' ≤ w) (hwq'' : (w : WithTop ℚ) < q'') :
    leftLimit
        (sliceG (setCToS0 A)
          (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
          (mapCToS0 G)) (alphaOfSlope i j w) =
      sliceMono A G F i j (bandCellRep W q' q'' w) := by
  set φ := sliceG (setCToS0 A)
    (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F)) (mapCToS0 G)
  have hw0 : 0 ≤ w := hq'.trans hq'w
  obtain ⟨β, hlo_β, hβ_lt, hgap, hside⟩ :=
    exists_left_sample hi hj hq' hq hW hq'w hwq''
  have hβ_pos : 0 < β := lt_of_le_of_lt (bandLowerAlpha_nonneg hi hq' hq) hlo_β
  have hlim : leftLimit φ (alphaOfSlope i j w) = φ β :=
    leftLimit_eq hconst' hβ_pos hβ_lt hgap
  have hαw_le0 : alphaOfSlope i j w ≤ alphaOfSlope i j 0 := by
    rcases eq_or_lt_of_le hw0 with rfl | hw_pos
    · exact le_rfl
    · exact ((alphaOfSlope_lt_iff hi hj le_rfl hw0).mpr hw_pos).le
  have hβ_le0 : β ≤ alphaOfSlope i j 0 := hβ_lt.le.trans hαw_le0
  have ht_gt : w < slopeOfAlpha i j β := (lt_slopeOfAlpha_iff hi hj hw0 hβ_pos).mpr hβ_lt
  have ht_pos : 0 < slopeOfAlpha i j β := lt_of_le_of_lt hw0 ht_gt
  have hr_gt : w < bandCellRep W q' q'' w := bandCellRep_gt W q' q'' w
  have hr_pos : 0 < bandCellRep W q' q'' w := lt_of_le_of_lt hw0 hr_gt
  have ht_notW : slopeOfAlpha i j β ∉ W := by
    intro hmem
    exact lt_irrefl _ ((hside _ hmem).mpr ht_gt)
  have hr_notW : bandCellRep W q' q'' w ∉ W := by
    intro hmem
    exact lt_irrefl _ ((bandCellRep_lt_iff_of_mem_W hq'w hwq'' hmem).mpr hr_gt)
  rw [hlim]
  dsimp only [φ]
  rw [sliceG_eq_sliceMono_slopeOfAlpha A G F hi hj hβ_pos hβ_le0]
  refine hconst _ _ ht_pos hr_pos ht_notW hr_notW fun v hv => ?_
  rw [hside v hv, bandCellRep_lt_iff_of_mem_W hq'w hwq'' hv]

/-! ## Lemma 2.4 -/

/-- **Lemma 2.4 (mixed monomials).** Suppose that

* (i) `(A, G, F)` is a pair and `i, j` are positive integers,
* (ii) `q' < q''` are elements of `ℚ_{≥ 0} ∪ {∞}` (here `q'` is finite),
* (iii) `W ⊆ ℚ⁺` is a finite set off which `𝒜^{(i, j)}` is constant (for instance `W_sl` of
  Lemma 2.3), with points `w_1 < ⋯ < w_n` in `(q', q'')`, which cut `(q', q'')` into the open cells
  `C_0, …, C_n`.

Then `𝒮_{G^i F^j}([A ∩ {GF ≠ 0, q' v(G) < v(F) < q'' v(G)}])` equals
`∑_{l=1}^n 𝒜^{(i, j)}(w_l) − ∑_{l=0}^n 𝒜^{(i, j)}(C_l)`, the upper condition being void for
`q'' = ∞`. The cell `C_l` starts at `w_l` (with `w_0 = q'`), and `𝒜^{(i, j)}(C_l)` is the value at
the point `bandCellRep W q' q'' w_l` of `C_l`. -/
theorem lemma_2_4 (hP : IsPair A G F) {i j : ℕ} (hi : 0 < i) (hj : 0 < j)
    {q' : ℚ} {q'' : WithTop ℚ} (hq' : 0 ≤ q') (hq : (q' : WithTop ℚ) < q'')
    {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) (hconst : ConstantOffWalls W (sliceMono A G F i j)) :
    milnorOnValuesTuple (setCToS0 A)
        (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))
        (mapCToS0 (pairMap G F)) (slopeBand q' q'') (isRationalPolyhedralSet_slopeBand q' q'') =
      ∑ w ∈ bandWalls W q' q'', sliceMono A G F i j w -
        ∑ w ∈ insert q' (bandWalls W q' q''), sliceMono A G F i j (bandCellRep W q' q'' w) := by
  set H := compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F
  set φ := sliceG (setCToS0 A) (mapCToS0 H) (mapCToS0 G)
  set α_lo := bandLowerAlpha i j q''
  set α_hi := alphaOfSlope i j q'
  have hlo_nonneg : 0 ≤ α_lo := bandLowerAlpha_nonneg hi hq' hq
  have hlo_lt_hi : α_lo < α_hi := bandLowerAlpha_lt_alphaOfSlope hi hj hq' hq
  -- Step 1: rewrite the band slice as `v(G) ∈ (α_lo, α_hi)`.
  rw [milnorOnValuesTuple_slopeBand_eq_ratIoo A G F hP hi hj hq' hq]
  -- Step 2 & 3: integrate `φ` over `(α_lo, α_hi)` with a wall set containing `α_hi` and the
  -- transformed band walls.
  obtain ⟨Wφ, hWφ⟩ := proposition_5_1_a (setCToS0 A) (mapCToS0 H) (mapCToS0 G)
  let W_band : Finset ℚ := (bandWalls W q' q'').image (alphaOfSlope i j)
  let W' : Finset ℚ := insert α_hi (Wφ ∪ W_band)
  have hW'_pos : ∀ u ∈ W', 0 < u := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact alphaOfSlope_pos hi hq'
    · rcases Finset.mem_union.mp hu' with huφ | hub
      · exact hWφ.1 u huφ
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hub
        exact alphaOfSlope_pos hi (hW w (Finset.mem_filter.mp hw).1).le
  have hW'_const : ConstantOffWalls W' φ :=
    constantOffWalls_mono
      (Finset.subset_union_left.trans (Finset.subset_insert α_hi _))
      hWφ.2.1
  have hstep := (proposition_5_1_b (setCToS0 A) (mapCToS0 H) (mapCToS0 G) W' hW'_pos).1
    hW'_const (ratIoo α_lo α_hi) (isRationalPolyhedralSet_ratIoo α_lo α_hi)
    (ratIoo_pos hlo_nonneg)
  rw [hstep, stepIntegral_ratIoo hW'_pos hW'_const hlo_nonneg hlo_lt_hi
    (Finset.mem_insert_self α_hi _)]
  -- Restrict the sum over `W' ∩ (α_lo, α_hi)` to `W_band`.
  have hW_band_sub : W_band ⊆ W'.filter (fun α => α_lo < α ∧ α < α_hi) := by
    intro α hα
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hα
    obtain ⟨hwW, hq'w, hwq''⟩ := Finset.mem_filter.mp hw
    have hw0 : 0 ≤ w := (hW w hwW).le
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_union_right _ hα),
        bandLowerAlpha_lt_alphaOfSlope hi hj hw0 hwq'',
        (alphaOfSlope_lt_iff hi hj hq' hw0).mpr hq'w⟩
  have hsum_restrict :
      ∑ α ∈ W'.filter (fun α => α_lo < α ∧ α < α_hi), (φ α - leftLimit φ α) =
        ∑ α ∈ W_band, (φ α - leftLimit φ α) := by
    refine (Finset.sum_subset hW_band_sub ?_).symm
    intro α hα hnot
    obtain ⟨_, hlo_α, hα_hi⟩ := Finset.mem_filter.mp hα
    have hα_pos : 0 < α := lt_of_le_of_lt hlo_nonneg hlo_α
    have hnotW : slopeOfAlpha i j α ∉ W := by
      intro hsW
      have hq's : q' < slopeOfAlpha i j α := (lt_slopeOfAlpha_iff hi hj hq' hα_pos).mpr hα_hi
      have hsq'' : (slopeOfAlpha i j α : WithTop ℚ) < q'' := by
        cases q'' with
        | top => exact WithTop.coe_lt_top _
        | coe r =>
          have hr : 0 ≤ r := hq'.trans (WithTop.coe_lt_coe.mp hq).le
          exact WithTop.coe_lt_coe.mpr ((slopeOfAlpha_lt_iff hi hj hr hα_pos).mpr hlo_α)
      have hmem : slopeOfAlpha i j α ∈ bandWalls W q' q'' :=
        Finset.mem_filter.mpr ⟨hsW, hq's, hsq''⟩
      have himg : α ∈ W_band := by
        rw [← alphaOfSlope_slopeOfAlpha (i := i) hj hα_pos]
        exact Finset.mem_image_of_mem _ hmem
      exact hnot himg
    rw [leftLimit_phi_of_not_mem_W A G F hi hj hq' hq hW hconst hW'_const hlo_α hα_hi hnotW,
      sub_self]
  rw [hsum_restrict]
  -- Reindex `W_band` along `w ↦ alphaOfSlope i j w`.
  have hinj : Set.InjOn (alphaOfSlope i j) (bandWalls W q' q'' : Set ℚ) :=
    alphaOfSlope_injOn hi hj _ fun w hw => (hW w (Finset.mem_filter.mp hw).1).le
  rw [Finset.sum_image hinj]
  have hsum_terms :
      ∑ w ∈ bandWalls W q' q'', (φ (alphaOfSlope i j w) - leftLimit φ (alphaOfSlope i j w)) =
        ∑ w ∈ bandWalls W q' q'',
          (sliceMono A G F i j w - sliceMono A G F i j (bandCellRep W q' q'' w)) := by
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨hwW, hq'w, hwq''⟩ := Finset.mem_filter.mp hw
    dsimp only [φ, H]
    rw [sliceG_alphaOfSlope_eq_sliceMono A G F hi hj (hW w hwW).le,
      leftLimit_phi_alphaOfSlope A G F hi hj hq' hq hW hconst hW'_const hq'w.le hwq'']
  have hhi_lim : leftLimit φ α_hi = sliceMono A G F i j (bandCellRep W q' q'' q') :=
    leftLimit_phi_alphaOfSlope A G F hi hj hq' hq hW hconst hW'_const le_rfl hq
  have hq'_not : q' ∉ bandWalls W q' q'' := by
    simp [bandWalls]
  rw [hsum_terms, hhi_lim, Finset.sum_sub_distrib, Finset.sum_insert hq'_not]
  abel

end NewtonTree.Section2
