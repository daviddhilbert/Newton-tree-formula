import NewtonTreeSection2.ConeDefs

/-! # Section 2: slices of rational cones (tools for Lemma 2.3 (a))

For a relatively open rational cone `D ⊆ Γ^k` and integral vectors `a, b ∈ ℤ^k` (the values of
`v(G)` and `v(F)` on a cone chart, in the proof of Lemma 2.3 (a)):

* `coneSlice D a b s = {γ ∈ D : a · γ = 1, b · γ = s}`;
* `coneRaySlice D a b e s = {γ ∈ D : b · γ = s (a · γ), e · γ = 1}`, written with integer powers
  `(b · γ) den s = (a · γ) |num s|`;
* `exists_walls_coneSlice`: `s ↦ χ_b(coneSlice D a b s)` is constant off a finite set of positive
  rationals;
* `chiOf_coneRaySlice`: for `(i, j) ≠ (0, 0)` and `s > 0`, the slice of the ray of slope `s` at
  `(i a + j b) · γ = 1` has the same `χ_b` as `coneSlice D a b s`, by the scaling of the cone by
  `i + j s`. So the coefficients of the chart formula of the monomial slice functions change only
  at walls that do not depend on `(i, j)`.

In the multiplicative notation of `Γ`, `a · γ` is `monomial γ a` and the value `q ∈ ℚ` is
`ratVal q`. -/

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

/-! ### Private value-group helpers -/

section ConeSliceHelpers

open DiamondIntegral.Section4
open DiamondIntegral.Section8

private theorem ratVal_zero : ratVal 0 = 1 :=
  Hm.qpow_zero' ambient

private theorem ratVal_le_iff {a b : ℚ} : ratVal a ≤ ratVal b ↔ a ≤ b :=
  Hm.qpow_le_iff ambient

private theorem ratVal_lt_iff {a b : ℚ} : ratVal a < ratVal b ↔ a < b :=
  Hm.qpow_lt_iff ambient

private theorem ratVal_inj {a b : ℚ} : ratVal a = ratVal b ↔ a = b :=
  ⟨fun h => le_antisymm (ratVal_le_iff.mp h.le) (ratVal_le_iff.mp h.ge), fun h => h ▸ rfl⟩

private theorem ratVal_closure_S (q : ℚ) :
    GammaDefinableClosureAtBase S_base (ratVal q) :=
  (ratVal_definable_S q).mono subset_rfl (Set.empty_subset _)

private theorem qpow_qpow (γ : GammaU) (a b : ℚ) :
    GammaCells.qpow (GammaCells.qpow γ a) b = GammaCells.qpow γ (b * a) := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_qpow, GammaCells.ι_qpow, GammaCells.ι_qpow, mul_smul]

private theorem qpow_one (γ : GammaU) : GammaCells.qpow γ 1 = γ := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_qpow, one_smul]

private theorem qpow_eq_one_iff (γ : GammaU) {r : ℚ} (hr : 0 < r) :
    GammaCells.qpow γ r = 1 ↔ γ = 1 := by
  rw [← GammaCells.ι_inj (γ := GammaCells.qpow γ r) (δ := 1),
    ← GammaCells.ι_inj (γ := γ) (δ := 1),
    GammaCells.ι_qpow, GammaCells.ι_one, smul_eq_zero]
  simp [hr.ne']

private theorem one_lt_qpow_iff (γ : GammaU) {r : ℚ} (hr : 0 < r) :
    1 < GammaCells.qpow γ r ↔ 1 < γ := by
  rw [← GammaCells.ι_lt_iff (γ := 1) (δ := GammaCells.qpow γ r),
    ← GammaCells.ι_lt_iff (γ := 1) (δ := γ),
    GammaCells.ι_qpow, GammaCells.ι_one]
  constructor
  · intro h
    have h' := smul_pos (inv_pos.mpr hr) h
    rwa [inv_smul_smul₀ hr.ne'] at h'
  · intro h
    exact smul_pos hr h

private theorem monomial_scaleQ {k : ℕ} (r : ℚ) (t : Fin k → GammaU) (a : Fin k → ℤ) :
    monomial (fun l => GammaCells.qpow (t l) r) a = GammaCells.qpow (monomial t a) r := by
  apply GammaCells.ι_injective
  simp only [monomial, GammaCells.ι_prod, GammaCells.ι_zpow_rat, GammaCells.ι_qpow, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_comm]

private theorem mem_relOpenRatCone_scaleQ {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) {r : ℚ} (hr : 0 < r) (t : Fin k → GammaU) :
    (fun l => GammaCells.qpow (t l) r) ∈ D ↔ t ∈ D := by
  obtain ⟨-, E, I, rfl⟩ := hD
  simp only [Set.mem_ofPred_eq, monomial_scaleQ, qpow_eq_one_iff _ hr, one_lt_qpow_iff _ hr]

private theorem ι_monomial_linear_comb {k : ℕ} (γ : Fin k → GammaU) (a b : Fin k → ℤ) (i j : ℕ) :
    GammaCells.ι (monomial γ (i • a + j • b)) =
      (i : ℚ) • GammaCells.ι (monomial γ a) + (j : ℚ) • GammaCells.ι (monomial γ b) := by
  simp only [monomial, GammaCells.ι_prod, GammaCells.ι_zpow_rat, Pi.add_apply, Pi.smul_apply]
  simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem gammaProd_map_definable (B : Base (M := 𝕌)) {m : ℕ} {α : Type*} (s : Finset α)
    (h : α → (Fin m → GammaU) → GammaU)
    (hh : ∀ a ∈ s, GammaDefinableMaps.MapDefinable B (h a)) :
    GammaDefinableMaps.MapDefinable B (fun y => ∏ a ∈ s, h a y) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using
      GammaDefinableMaps.constant_definable (n := m) B (1 : GammaU)
        (GammaGroupNames.one_definable_base B)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact GammaDefinableMaps.mul_definable B _ _ (hh a (Finset.mem_insert_self a s))
      (ih fun b hb => hh b (Finset.mem_insert_of_mem hb))

private theorem monomial_map_definable (B : Base (M := 𝕌)) {m : ℕ} (a : Fin m → ℤ) :
    GammaDefinableMaps.MapDefinable B (fun s : Fin m → GammaU => monomial s a) :=
  gammaProd_map_definable B Finset.univ _ fun l _ =>
    GammaDefinableMaps.int_power_definable B _ (GammaDefinableMaps.projection_definable B l) (a l)

private theorem relOpenRatCone_definable_S {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : GammaOrderLogic.GammaDefinable S_base D := by
  obtain ⟨-, E, I, rfl⟩ := hD
  have h1 : GammaOrderLogic.GammaDefinable S_base
      (⋂ a : E, {s : Fin k → GammaU | monomial s a.val = 1}) :=
    GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun a =>
      GammaDefinableMaps.equal_maps_definable S_base _ _ (monomial_map_definable S_base a.val)
        (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
          (GammaGroupNames.one_definable_base S_base))
  have h2 : GammaOrderLogic.GammaDefinable S_base
      (⋂ c : I, {s : Fin k → GammaU | 1 < monomial s c.val}) :=
    GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun c =>
      GammaMapOrder.lt_maps_definable S_base _ _
        (GammaDefinableMaps.constant_definable S_base (1 : GammaU)
          (GammaGroupNames.one_definable_base S_base))
        (monomial_map_definable S_base c.val)
  convert GammaRelationLogic.inter_definable_base S_base _ _ h1 h2 using 1
  ext s
  simp

/-- A slice `coneSlice D a b s` of a relatively open rational cone is definable over `S_base`. -/
private theorem coneSlice_definable_S {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (a b : Fin k → ℤ) (s : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (coneSlice D a b s) := by
  have h1 : GammaOrderLogic.GammaDefinable S_base
      {γ : Fin k → GammaU | monomial γ a = ratVal 1} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base a)
      (GammaDefinableMaps.constant_definable S_base (ratVal 1) (ratVal_closure_S 1))
  have h2 : GammaOrderLogic.GammaDefinable S_base
      {γ : Fin k → GammaU | monomial γ b = ratVal s} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base b)
      (GammaDefinableMaps.constant_definable S_base (ratVal s) (ratVal_closure_S s))
  exact GammaRelationLogic.inter_definable_base S_base _ _
    (relOpenRatCone_definable_S hD)
    (GammaRelationLogic.inter_definable_base S_base _ _ h1 h2)

/-- A ray slice `coneRaySlice D a b e s` of a relatively open rational cone is definable over
`S_base`. -/
private theorem coneRaySlice_definable_S {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (a b e : Fin k → ℤ) (s : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (coneRaySlice D a b e s) := by
  have hpow : ∀ (c : Fin k → ℤ) (n : ℕ),
      GammaDefinableMaps.MapDefinable S_base (fun γ : Fin k → GammaU => monomial γ c ^ n) :=
    fun c n => GammaDefinableMaps.int_power_definable S_base _ (monomial_map_definable S_base c) (n : ℤ)
  have h1 : GammaOrderLogic.GammaDefinable S_base
      {γ : Fin k → GammaU | monomial γ b ^ s.den = monomial γ a ^ s.num.natAbs} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _ (hpow b s.den) (hpow a s.num.natAbs)
  have h2 : GammaOrderLogic.GammaDefinable S_base
      {γ : Fin k → GammaU | monomial γ e = ratVal 1} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base e)
      (GammaDefinableMaps.constant_definable S_base (ratVal 1) (ratVal_closure_S 1))
  exact GammaRelationLogic.inter_definable_base S_base _ _
    (relOpenRatCone_definable_S hD)
    (GammaRelationLogic.inter_definable_base S_base _ _ h1 h2)

/-- The graph of coordinatewise rational scaling `t ↦ r · t` on a definable set `E` is definable
over `S_base`. -/
private theorem graphOn_scaleQ_definable {k : ℕ} (E : Set (Fin k → GammaU))
    (hE : GammaOrderLogic.GammaDefinable S_base E) (r : ℚ) :
    GammaOrderLogic.GammaDefinable S_base
      (GammaBijectiveRelations.graphOn E (fun t l => GammaCells.qpow (t l) r)) := by
  have hG : GammaBijectiveRelations.graphOn E (fun t l => GammaCells.qpow (t l) r) =
      {z : Fin (k + k) → GammaU | z ∘ FiniteTupleBlocks.headIndex k k ∈ E} ∩
      ⋂ l : Fin k, {z : Fin (k + k) → GammaU |
        GammaCells.qpow (z (FiniteTupleBlocks.headIndex k k l)) r =
          z (FiniteTupleBlocks.tailIndex k k l)} := by
    ext z
    simp only [GammaBijectiveRelations.graphOn, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_iInter, funext_iff, Function.comp_apply]
  rw [hG]
  refine GammaRelationLogic.inter_definable_base S_base _ _
    (GammaRelationLogic.preimage_definable_base S_base E hE (FiniteTupleBlocks.headIndex k k)) ?_
  refine GammaQuantifierLogic.finite_iInter_definable_base S_base _ fun l => ?_
  exact GammaDefinableMaps.equal_maps_definable S_base _ _
    (GammaCells.qpow_map_definable S_base _
      (GammaDefinableMaps.projection_definable S_base (FiniteTupleBlocks.headIndex k k l)) r)
    (GammaDefinableMaps.projection_definable S_base (FiniteTupleBlocks.tailIndex k k l))

/-- Adjoining finitely many value-group parameters to `S_base` does not change `chiOf` on a set
already definable over `S_base`. -/
private theorem chiOf_withGamma_eq {k m : ℕ} (s : Fin m → GammaU)
    (E : Set (Fin k → GammaU)) (hE : GammaOrderLogic.GammaDefinable S_base E) :
    chiOf (GammaBaseExtension.withGamma S_base (Set.range s)) E = chiOf S_base E := by
  let B' := GammaBaseExtension.withGamma S_base (Set.range s)
  have hE' : GammaOrderLogic.GammaDefinable B' E :=
    GammaBaseExtension.gammaRelation_extend S_base (Set.range s) hE
  have hγ' : Cardinal.mk B'.gamma < ambient.G.κ :=
    GammaParameterExtension.finite_gamma_extension_small S_context.uncountable.le S_base
      S_context.small_gamma s
  unfold chiOf
  rw [dite_eq_left ⟨hE', S_context.small_real, hγ'⟩,
    dite_eq_left ⟨hE, S_context.small_real, S_context.small_gamma⟩]
  exact GammaIntegralCongruence.integrateAll_congr S_context.model00 S_context.uncountable.le
    S_context.saturated B' S_base S_context.small_real hγ' S_context.small_real
    S_context.small_gamma EulerKind.bounded k
    (GammaIndicators.indicatorFamily B' E hE') (GammaIndicators.indicatorFamily S_base E hE)
    (fun _ => rfl)

open DiamondIntegral.Section2.GammaStable in
private theorem halfspaceBoolean_of_definable_S {k : ℕ} {X : Set (Fin k → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    HalfspaceBoolean (substructureValues (Substructure.closure LRV (ambient.G.real : Set 𝕌))) X := by
  have hX' : GammaOrderLogic.GammaDefinable (PuiseuxValues.base ambient) X :=
    hX.eliminate_definable_params (fun a ha => (subset_closureBase _).1 ha) ambient.hγ
  exact gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous (ambient.G.real : Set 𝕌) ambient.G.small_real X
    (GammaCells.codeSet_definable ambient.hc _ hX')

/-- Every subset of `Γ^k` definable over `S_base` is a rational polyhedral set. -/
private theorem rationalPolyhedral_of_definable_S {k : ℕ} {X : Set (Fin k → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) : IsRationalPolyhedralSet X := by
  have h := halfspaceBoolean_of_definable_S hX
  clear hX
  induction h with
  | halfspace a δ hδ =>
    obtain ⟨q, rfl⟩ := PuiseuxValues.substructureValues_rational ambient δ hδ
    refine ⟨1, fun _ => a, fun _ => q, fun b => b 0, ?_⟩
    ext s
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq]
    rfl
  | compl _ ih =>
    obtain ⟨N, a, q, β, rfl⟩ := ih
    refine ⟨N, a, q, fun b => !(β b), ?_⟩
    ext s
    simp
  | inter _ _ ih ih' =>
    obtain ⟨N, a, q, β, rfl⟩ := ih
    obtain ⟨M, a', q', β', rfl⟩ := ih'
    refine ⟨N + M, Fin.append a a', Fin.append q q',
      fun b => β (b ∘ Fin.castAdd M) && β' (b ∘ Fin.natAdd N), ?_⟩
    ext s
    simp [Function.comp_def]
  | univ => exact ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

open DiamondIntegral.Section2.GammaStable in
/-- Membership in a unary subset of `Γ` definable over `S_base` depends only on the order position
relative to finitely many rational cut points. -/
private theorem unary_definable_rational_cuts {X : Set (Fin 1 → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    ∃ pts : Finset ℚ, ∀ s s' : GammaU,
      (∀ q ∈ pts, (s < ratVal q ↔ s' < ratVal q) ∧ (s = ratVal q ↔ s' = ratVal q)) →
        ((fun _ : Fin 1 => s) ∈ X ↔ (fun _ : Fin 1 => s') ∈ X) := by
  have h := halfspaceBoolean_of_definable_S hX
  clear hX
  induction h with
  | halfspace a δ hδ =>
    obtain ⟨q, rfl⟩ := PuiseuxValues.substructureValues_rational ambient δ hδ
    let c : ℚ := a 0
    refine ⟨{q / c}, fun s s' hss => ?_⟩
    have hcut := hss (q / c) (Finset.mem_singleton_self _)
    have hcomp : ∀ x : GammaU, x ^ a 0 ≤ ratVal q ↔ c • GammaCells.ι x ≤ q • GammaCells.ι tVal :=
      fun x => by
        rw [← GammaCells.ι_le_iff, GammaCells.ι_zpow_rat, GammaCells.ι_qpow]
    simp only [Set.mem_ofPred_eq, Fin.prod_univ_one, hcomp]
    rcases lt_trichotomy c 0 with hc | hc | hc
    · have he : c • GammaCells.ι (ratVal (q / c)) = q • GammaCells.ι tVal := by
        rw [GammaCells.ι_qpow, smul_smul, show c * (q / c) = q by field_simp [ne_of_lt hc] ]
      have he' (x : GammaU) : c • GammaCells.ι x ≤ q • GammaCells.ι tVal ↔ ¬ x < ratVal (q / c) := by
        rw [← he]
        exact (smul_le_smul_iff_of_neg_left (b₁ := GammaCells.ι x)
          (b₂ := GammaCells.ι (ratVal (q / c))) hc).trans
          (GammaCells.ι_le_iff.trans (not_lt (a := x) (b := ratVal (q / c))).symm)
      simpa only [he'] using not_congr hcut.1
    · simp [hc]
    · have he : c • GammaCells.ι (ratVal (q / c)) = q • GammaCells.ι tVal := by
        rw [GammaCells.ι_qpow, smul_smul, show c * (q / c) = q by field_simp [ne_of_gt hc] ]
      have he' (x : GammaU) :
          c • GammaCells.ι x ≤ q • GammaCells.ι tVal ↔ x < ratVal (q / c) ∨ x = ratVal (q / c) := by
        rw [← he]
        exact (smul_le_smul_iff_of_pos_left (b₁ := GammaCells.ι x)
          (b₂ := GammaCells.ι (ratVal (q / c))) hc).trans
          (GammaCells.ι_le_iff.trans (le_iff_lt_or_eq (a := x) (b := ratVal (q / c))))
      simpa only [he'] using or_congr hcut.1 hcut.2
  | compl _ ih =>
    obtain ⟨pts, hp⟩ := ih
    exact ⟨pts, fun s s' hss => not_congr (hp s s' hss)⟩
  | inter _ _ ih ih' =>
    obtain ⟨pts, hp⟩ := ih
    obtain ⟨pts', hp'⟩ := ih'
    exact ⟨pts ∪ pts', fun s s' hss => and_congr
      (hp s s' fun q hq => hss q (Finset.mem_union_left _ hq))
      (hp' s s' fun q hq => hss q (Finset.mem_union_right _ hq))⟩
  | univ => exact ⟨∅, fun _ _ _ => Iff.rfl⟩

end ConeSliceHelpers

/-- For a relatively open rational cone `D ⊆ Γ^k` and `a, b ∈ ℤ^k`, the function
`s ↦ χ_b{γ ∈ D : a · γ = 1, b · γ = s}` is constant on the rational points of each open interval
between consecutive points of `{0} ∪ W ∪ {∞}`, for some finite `W ⊆ ℚ⁺`. -/
theorem exists_walls_coneSlice {k : ℕ} {D : Set (Fin k → GammaU)} (hD : IsRelOpenRatCone D)
    (a b : Fin k → ℤ) :
    ∃ W : Finset ℚ, (∀ w ∈ W, 0 < w) ∧
      ConstantOffWalls W (fun s => chiOf S_base (coneSlice D a b s)) := by
  let X : Set (Fin k → GammaU) := {γ | γ ∈ D ∧ monomial γ a = ratVal 1}
  have hXdef : DiamondIntegral.Section4.GammaOrderLogic.GammaDefinable S_base X :=
    DiamondIntegral.Section4.GammaRelationLogic.inter_definable_base S_base D _
      (relOpenRatCone_definable_S hD)
      (DiamondIntegral.Section4.GammaDefinableMaps.equal_maps_definable S_base _ _
        (monomial_map_definable S_base a)
        (DiamondIntegral.Section4.GammaDefinableMaps.constant_definable S_base (ratVal 1)
          (ratVal_closure_S 1)))
  have hXpoly : IsRationalPolyhedralSet X := rationalPolyhedral_of_definable_S hXdef
  let φ : (Fin k → GammaU) → (Fin 1 → GammaU) := fun γ _ => monomial γ b
  have hφ_aff : IsPiecewiseRationalAffine X φ := by
    refine ⟨1, fun _ => Set.univ, fun _ _ l => (b l : ℚ), fun _ _ => 0,
      fun _ => ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩,
      fun _ _ => Set.mem_iUnion.mpr ⟨0, Set.mem_univ _⟩, fun _ s _ _ => ?_⟩
    simp only [φ, monomial, ratVal_zero, DiamondIntegral.Section8.GammaCells.ι_one, add_zero,
      DiamondIntegral.Section8.GammaCells.ι_prod, DiamondIntegral.Section8.GammaCells.ι_zpow_rat]
  have hFam : DiamondIntegral.Section4.GammaFamilyIntegration.IntegerFamilyDefinable S_base
      (chiFibreFun X φ) :=
    lemma_4_1_a X hXpoly φ hφ_aff
  choose pts hpts using fun m : ℤ => unary_definable_rational_cuts (hFam.2 m)
  let J : Finset ℤ := hFam.1.toFinset
  let P : Finset ℚ := J.biUnion pts
  let W : Finset ℚ := P.filter fun w => 0 < w
  refine ⟨W, fun w hw => (Finset.mem_filter.mp hw).2, ?_⟩
  have hfib_chi (r : ℚ) :
      chiFibreFun X φ (fun _ : Fin 1 => ratVal r) = chiOf S_base (coneSlice D a b r) := by
    have hfib : fibreSet X φ (fun _ : Fin 1 => ratVal r) = coneSlice D a b r := by
      ext γ
      simp only [fibreSet, X, φ, coneSlice, Set.mem_ofPred_eq, funext_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3 0⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun _ => h3⟩⟩
    unfold chiFibreFun
    rw [hfib]
    exact chiOf_withGamma_eq (fun _ : Fin 1 => ratVal r) (coneSlice D a b r)
      (coneSlice_definable_S hD a b r)
  intro s s' hs hs' hsW hs'W hord
  dsimp only
  rw [← hfib_chi s, ← hfib_chi s']
  let u : Fin 1 → GammaU := fun _ => ratVal s
  let u' : Fin 1 → GammaU := fun _ => ratVal s'
  let m : ℤ := chiFibreFun X φ u
  have hm : m ∈ J := hFam.1.mem_toFinset.mpr ⟨u, rfl⟩
  have heq : chiFibreFun X φ u' = m := by
    refine (hpts m (ratVal s) (ratVal s') fun q hq => ?_).mp rfl
    have hqP : q ∈ P := Finset.mem_biUnion.mpr ⟨m, hm, hq⟩
    rw [ratVal_lt_iff, ratVal_lt_iff, ratVal_inj, ratVal_inj]
    by_cases hq0 : 0 < q
    · have hqW : q ∈ W := Finset.mem_filter.mpr ⟨hqP, hq0⟩
      have hsq : s ≠ q := fun h => hsW (h ▸ hqW)
      have hs'q : s' ≠ q := fun h => hs'W (h ▸ hqW)
      exact ⟨hord q hqW, by simp [hsq, hs'q]⟩
    · have hqle : q ≤ 0 := not_lt.mp hq0
      exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
        ⟨fun h => by linarith, fun h => by linarith⟩⟩
  exact heq.symm

/-- For a relatively open rational cone `D ⊆ Γ^k`, `a, b ∈ ℤ^k`, `(i, j) ∈ ℕ² ∖ {(0, 0)}` and
`s ∈ ℚ⁺`: `χ_b{γ ∈ D : b · γ = s (a · γ), (i a + j b) · γ = 1} = χ_b{γ ∈ D : a · γ = 1, b · γ = s}`.
On the first set `(i a + j b) · γ = (i + j s)(a · γ)`, and scaling by `i + j s > 0` maps it onto the
second. -/
theorem chiOf_coneRaySlice {k : ℕ} {D : Set (Fin k → GammaU)} (hD : IsRelOpenRatCone D)
    (a b : Fin k → ℤ) {i j : ℕ} (hij : (i, j) ≠ (0, 0)) {s : ℚ} (hs : 0 < s) :
    chiOf S_base (coneRaySlice D a b (i • a + j • b) s) = chiOf S_base (coneSlice D a b s) := by
  let r : ℚ := (i : ℚ) + (j : ℚ) * s
  have hr : 0 < r := by
    have hij' : 0 < i ∨ 0 < j := by
      by_contra h
      push Not at h
      exact hij (Prod.ext (Nat.le_zero.mp h.1) (Nat.le_zero.mp h.2))
    rcases hij' with hi | hj
    · have hi' : (0 : ℚ) < (i : ℚ) := Nat.cast_pos.mpr hi
      have hj' : (0 : ℚ) ≤ (j : ℚ) * s := mul_nonneg (Nat.cast_nonneg j) hs.le
      dsimp only [r]; linarith
    · have hi' : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
      have hj' : (0 : ℚ) < (j : ℚ) * s := mul_pos (Nat.cast_pos.mpr hj) hs
      dsimp only [r]; linarith
  have hden0 : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  have hnum_eq : (s.num.natAbs : ℚ) = (s.den : ℚ) * s := by
    have hnum_pos : (0 : ℤ) < s.num := Rat.num_pos.mpr hs
    have habs : (s.num.natAbs : ℤ) = s.num := Int.natAbs_of_nonneg hnum_pos.le
    calc
      (s.num.natAbs : ℚ) = (s.num : ℚ) := by rw [← Int.cast_natCast, habs]
      _ = (s.den : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) := (mul_div_cancel₀ _ hden0).symm
      _ = (s.den : ℚ) * s := by rw [Rat.num_div_den]
  have hray_iff (γ : Fin k → GammaU) :
      monomial γ b ^ s.den = monomial γ a ^ s.num.natAbs ↔
        DiamondIntegral.Section8.GammaCells.ι (monomial γ b) =
          s • DiamondIntegral.Section8.GammaCells.ι (monomial γ a) := by
    rw [← DiamondIntegral.Section8.GammaCells.ι_inj,
      DiamondIntegral.Section8.GammaCells.ι_npow, DiamondIntegral.Section8.GammaCells.ι_npow,
      ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, hnum_eq, mul_smul]
    constructor
    · intro h
      have h' := congrArg (fun v => (s.den : ℚ)⁻¹ • v) h
      simpa only [inv_smul_smul₀ hden0] using h'
    · intro h
      rw [h]
  let T : (Fin k → GammaU) → (Fin k → GammaU) :=
    fun γ l => DiamondIntegral.Section8.GammaCells.qpow (γ l) r
  have hmem : ∀ γ : Fin k → GammaU,
      T γ ∈ coneSlice D a b s ↔ γ ∈ coneRaySlice D a b (i • a + j • b) s := by
    intro γ
    simp only [coneSlice, coneRaySlice, Set.mem_ofPred_eq, T, mem_relOpenRatCone_scaleQ hD hr γ,
      monomial_scaleQ, hray_iff]
    refine and_congr Iff.rfl ?_
    rw [← DiamondIntegral.Section8.GammaCells.ι_inj (γ := DiamondIntegral.Section8.GammaCells.qpow (monomial γ a) r),
      ← DiamondIntegral.Section8.GammaCells.ι_inj (γ := DiamondIntegral.Section8.GammaCells.qpow (monomial γ b) r),
      ← DiamondIntegral.Section8.GammaCells.ι_inj (γ := monomial γ (i • a + j • b)),
      DiamondIntegral.Section8.GammaCells.ι_qpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
      DiamondIntegral.Section8.GammaCells.ι_qpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
      ι_monomial_linear_comb]
    constructor
    · rintro ⟨ha, hb⟩
      have hray : DiamondIntegral.Section8.GammaCells.ι (monomial γ b) =
          s • DiamondIntegral.Section8.GammaCells.ι (monomial γ a) := by
        have hmul : r • DiamondIntegral.Section8.GammaCells.ι (monomial γ b) =
            r • (s • DiamondIntegral.Section8.GammaCells.ι (monomial γ a)) := by
          rw [hb, smul_comm r s, ha, smul_smul, mul_one]
        have h' := congrArg (fun v => r⁻¹ • v) hmul
        simpa only [inv_smul_smul₀ hr.ne'] using h'
      refine ⟨hray, ?_⟩
      rw [hray, smul_smul, ← add_smul]
      exact ha
    · rintro ⟨hray, he⟩
      rw [hray, smul_smul, ← add_smul] at he
      refine ⟨he, ?_⟩
      rw [hray, smul_comm r s, he, smul_smul, mul_one]
  have hbij : Set.BijOn T (coneRaySlice D a b (i • a + j • b) s) (coneSlice D a b s) := by
    refine ⟨fun γ hγ => (hmem γ).mpr hγ, fun γ₁ _ γ₂ _ h => ?_, fun γ hγ => ?_⟩
    · funext l
      have hl := congrArg (fun z => DiamondIntegral.Section8.GammaCells.qpow z r⁻¹) (congrFun h l)
      simpa only [T, qpow_qpow, inv_mul_cancel₀ hr.ne', qpow_one] using hl
    · refine ⟨fun l => DiamondIntegral.Section8.GammaCells.qpow (γ l) r⁻¹, ?_, ?_⟩
      · apply (hmem _).mp
        convert hγ using 1
        funext l
        dsimp only [T]
        rw [qpow_qpow, mul_inv_cancel₀ hr.ne', qpow_one]
      · funext l
        dsimp only [T]
        rw [qpow_qpow, mul_inv_cancel₀ hr.ne', qpow_one]
  have hRayDef := coneRaySlice_definable_S hD a b (i • a + j • b) s
  have hSliceDef := coneSlice_definable_S hD a b s
  have hGraph := graphOn_scaleQ_definable (coneRaySlice D a b (i • a + j • b) s) hRayDef r
  rw [chiOf_S _ hRayDef, chiOf_S _ hSliceDef]
  exact chi_b_definable_bijection S_context _ hRayDef _ hSliceDef T hGraph hbij

end NewtonTree.Section2
