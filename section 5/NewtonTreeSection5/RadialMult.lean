import NewtonTreeSection5.Multiplicity
import NewtonTreeSection5.LeadingTerms

/-! # Section 5: Theorem 5.2 (a), the values

For a pair `(A, G, F)`, a slope `q = p/r ∈ ℚ⁺`, `c ∈ ℂ^×`, `μ ≥ 1` and a nonzero `P''` with
`Q_{P''}(c) ≠ 0`, with `Â`, `H` and `D^{A,μ}_q(c; P'')` as in `Multiplicity`:

* `theorem_5_2_a_values`: `𝒮_H([Â ∩ {p v(G) ∈ I}]) = χ_b(I) D^{A,μ}_q(c; P'')` for every rational
  polyhedral `I ⊆ Γ_{>0}` (the identity of Steps 1-2 of the proof);
* **Theorem 5.2 (a)**, first assertion: `theorem_5_2_a` (`𝒮_H([Â^γ]) = D^{A,μ}_q(c; P'')` for every
  `γ ∈ ℚ⁺`). The second assertion, `D^{A,1}_q(c; P'') = D^A_q(c)`, is in `RadialOne`. -/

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

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

section LeadingTermLabels

private def radialLabels {m : ℕ}
    {B : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0)}
    (f h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) :=
  (GammaGroundMap.ofGlobal _ _ (universalTupleRVMap C_base.real 2) (fun _ => Set.mem_univ _)).comp
    (pairMap f h)

private theorem radialLabels_apply {m : ℕ}
    {B : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0)}
    (f h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (x : B) :
    (radialLabels f h x).val = ![rvU ((f x).val 0), rvU ((h x).val 0)] := by
  funext l
  fin_cases l <;> rfl

private theorem hatBase_data (q : ℚ) (c : ℂ) (v : hatDomain A G F q c) :
    (G (hatBase A G F q c v)).val 0 ≠ 0 ∧ (F (hatBase A G F q c v)).val 0 ≠ 0 ∧
      rvU ((ratioMap A G F q (hatBase A G F q c v)).val 0) = rvU (cVF c) := by
  obtain ⟨a, ha, hg, hf, hr⟩ := v.property.1
  have he : a = hatBase A G F q c v := Subtype.ext ha
  exact he ▸ ⟨hg, hf, hr⟩

private theorem hatLabels_ne_zero (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q)
    {c : ℂ} (hc : c ≠ 0) (μ : ℕ) {R : MvPolynomial (Fin 2) ℂ}
    (hR : R ≠ 0) (hQ : (edgePoly R q).eval c ≠ 0)
    (v : hatDomain A G F q c) (l : Fin 2) :
    (radialLabels (powMap (hatG A G F q c) q.num.natAbs) (hatMap A G F q c μ R) v).val l ≠ 0 := by
  obtain ⟨hg, hf, hr⟩ := hatBase_data A G F q c v
  rw [radialLabels_apply]
  fin_cases l
  · exact (RVOperations.rv_ne_zero _).mpr (pow_ne_zero _ hg)
  · let x := hatBase A G F q c v
    let a := (G x).val 0
    let b := (F x).val 0
    have hω : ![rvU a, rvU b] ∈ omegaSet q c := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i
        · exact ⟨(RVOperations.rv_ne_zero _).mpr hg, hpair.1 x⟩
        · exact ⟨(RVOperations.rv_ne_zero _).mpr hf, hpair.2 x⟩
      · let rv := RVOperations.rvHom (M := 𝕌)
        change rv (b ^ q.den * (a ^ q.num.natAbs)⁻¹) = rv (cVF c) at hr
        change rv b ^ q.den = rv (cVF c) * rv a ^ q.num.natAbs
        rw [← div_eq_mul_inv, map_div₀, map_pow, map_pow] at hr
        apply (div_eq_iff (pow_ne_zero _ (show rv a ≠ 0 from
          (RVOperations.rv_ne_zero a).mpr hg))).mp at hr
        exact hr
    have heval : cEval R ![a, b] ≠ 0 := by
      apply (RVOperations.rv_ne_zero _).mp
      change rvU (cEval R ![a, b]) ≠ 0
      rw [edge_rv_nonroot hR hq hc hQ hω]
      exact mul_ne_zero
        ((RVOperations.rv_ne_zero _).mpr ((map_ne_zero (ambientComplexFieldHom ambient.e)).mpr hQ))
        ((RVOperations.rv_ne_zero _).mpr (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hf)))
    change rvU ((hatMap A G F q c μ R v).val 0) ≠ 0
    rw [hatMap_apply]
    exact (RVOperations.rv_ne_zero _).mpr (mul_ne_zero (pow_ne_zero _ v.property.2) heval)

end LeadingTermLabels

section ChartSlices

open DiamondIntegral.Section4 DiamondIntegral.Section8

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

/-- Raising each value coordinate to a fixed rational power has a definable graph on `E`. -/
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

open DiamondIntegral.Section2.GammaStable in
private theorem halfspaceBoolean_of_definable_S {k : ℕ} {X : Set (Fin k → GammaU)}
    (hX : GammaOrderLogic.GammaDefinable S_base X) :
    HalfspaceBoolean (substructureValues (Substructure.closure LRV (ambient.G.real : Set 𝕌))) X := by
  have hX' : GammaOrderLogic.GammaDefinable (PuiseuxValues.base ambient) X :=
    hX.eliminate_definable_params (fun a ha => (subset_closureBase _).1 ha) ambient.hγ
  exact gamma_stably_embedded ambient.hc ambient.G.uncountable ambient.G.saturated
    ambient.G.homogeneous (ambient.G.real : Set 𝕌) ambient.G.small_real X
    (GammaCells.codeSet_definable ambient.hc _ hX')

/-- A value set over `S_base` can be written as a Boolean combination of rational halfspaces. -/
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

private theorem monomial_add {G : Type*} [CommGroup G] {k : ℕ} (x : Fin k → G)
    (a b : Fin k → ℤ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, zpow_add, Finset.prod_mul_distrib]

private theorem monomial_smul {G : Type*} [CommGroup G] {k : ℕ} (x : Fin k → G)
    (c : ℤ) (a : Fin k → ℤ) : monomial x (c • a) = monomial x a ^ c := by
  rw [monomial, monomial, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private theorem monomial_nat_smul {G : Type*} [CommGroup G] {k : ℕ} (x : Fin k → G)
    (i : ℕ) (a : Fin k → ℤ) : monomial x (i • a) = monomial x a ^ i := by
  rw [← Nat.cast_smul_eq_nsmul ℤ, monomial_smul, zpow_natCast]

private theorem monomial_value {k : ℕ} (x : Fin k → RVU) (a : Fin k → ℤ) :
    vrv (monomial x a) = monomial (fun i => vrv (x i)) a := by
  simp [monomial, map_prod, map_zpow]

private theorem monomial_residue_value (P : ConeChart 2) {z : Fin P.m → RVU}
    (hz : z ∈ P.Z.carrier) (a : Fin P.m → ℤ) : vrv (monomial z a) = 1 := by
  rw [monomial_value]
  have hv : ∀ l, vrv (z l) = 1 := P.Z_subset hz
  simp [monomial, hv]

private theorem coneChart_coord_value (P : ConeChart 2) (l : Fin 2)
    (x : Fin (P.m + P.k) → RVU) (hz : P.zPart x ∈ P.Z.carrier) :
    vrv (P.coord l x) = monomial (fun r => vrv (P.uPart x r)) (P.a l) := by
  rw [ConeChart.coord, map_mul, monomial_residue_value P hz, one_mul, monomial_value]

private theorem vrv_eq_ratVal_one {r : RVU} (hr : (r : RV0U) = rvScalarT 1) :
    vrv r = ratVal 1 := by
  apply Subtype.ext
  change Values.vrv (r : RV0U) = (ratVal 1).val
  rw [hr]
  change Values.vfValueHom (cVF 1 * tElem) = (ratVal 1).val
  rw [show cVF (1 : ℂ) = 1 from map_one _, one_mul,
    DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]

private theorem monomial_zero {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) :
    monomial x 0 = 1 := by
  simp [monomial]

private theorem monomial_neg {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a : Fin N → ℤ) : monomial x (-a) = (monomial x a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

open DiamondIntegral.Section4 in
private theorem chiOf_empty {k : ℕ} :
    chiOf S_base (∅ : Set (Fin k → GammaU)) = 0 := by
  unfold chiOf
  split
  next h =>
    have he : GammaIndicators.indicatorFamily S_base ∅ h.1 = 0 := by
      apply Subtype.ext
      funext x
      simp [GammaIndicators.indicatorFamily]
    rw [he, map_zero]
  next => rfl

private theorem ratVal_one_ne_one : ratVal 1 ≠ 1 := by
  rw [ratVal_one]
  exact ne_of_gt (DiamondIntegral.Section8.PuiseuxValues.one_lt_uniformizerValue ambient)

private theorem exists_primitive_factor {k : ℕ} (a : Fin k → ℤ) (ha : a ≠ 0) :
    ∃ (e : ℕ+) (a₀ : Fin k → ℤ), a = (e : ℤ) • a₀ ∧ IsPrimitiveVector a₀ := by
  let d : ℕ := Finset.univ.gcd (fun i : Fin k => (a i).natAbs)
  have hd_ne : d ≠ 0 := by
    intro hd0
    apply ha
    funext i
    have hdiv : (a i).natAbs = 0 := by
      have h : d ∣ (a i).natAbs :=
        Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs)
      rw [hd0] at h
      exact zero_dvd_iff.mp h
    exact Int.natAbs_eq_zero.mp hdiv
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  let e : ℕ+ := ⟨d, hd_pos⟩
  let a₀ : Fin k → ℤ := fun i => a i / (d : ℤ)
  refine ⟨e, a₀, ?_, ?_⟩
  · funext i
    change a i = (d : ℤ) * (a i / (d : ℤ))
    have hdvd : (d : ℤ) ∣ a i :=
      Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs))
    exact (Int.mul_ediv_cancel' hdvd).symm
  · intro N b hb
    have hdvd : d * N.natAbs ∣ d := by
      apply Finset.dvd_gcd
      intro i _
      have hai : a i = (d : ℤ) * (N * b i) := by
        have h1 : (d : ℤ) ∣ a i :=
          Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i) (f := fun j : Fin k => (a j).natAbs))
        have h2 : a₀ i = N * b i := congrFun hb i
        calc a i = (d : ℤ) * a₀ i := (Int.mul_ediv_cancel' h1).symm
          _ = (d : ℤ) * (N * b i) := by rw [h2]
      have hmul : (a i).natAbs = (d * N.natAbs) * (b i).natAbs := by
        rw [hai, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
      exact ⟨(b i).natAbs, hmul⟩
    have hN1 : N.natAbs ∣ 1 := by
      have hdvd' : d * N.natAbs ∣ d * 1 := by simpa only [mul_one] using hdvd
      exact Nat.dvd_of_mul_dvd_mul_left hd_pos hdvd'
    have hNeq : N.natAbs = 1 := Nat.dvd_one.mp hN1
    exact Int.natAbs_eq_iff.mp hNeq

private theorem monomial_sub_nsmul {T : Type*} [CommGroup T] {k : ℕ}
    (u : Fin k → T) (a b : Fin k → ℤ) (M : ℕ) :
    monomial u (b - M • a) = monomial u b / monomial u a ^ M := by
  rw [sub_eq_add_neg, monomial_add, monomial_neg, monomial_nat_smul, div_eq_mul_inv]

/-- The chart values on which the first label has value `s` and the shifted label has value one. -/
private def radialChartSlice (P : ConeChart 2) (M : ℕ) (s : ℚ) : Set (Fin P.k → GammaU) :=
  {v | v ∈ P.D ∧ monomial v (P.a 0) = ratVal s ∧ monomial v (P.a 1 - M • P.a 0) = ratVal 1}

private theorem chartLinearSlice_definable {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) (a b : Fin k → ℤ) (s r : ℚ) :
    GammaOrderLogic.GammaDefinable S_base
      {v | v ∈ D ∧ monomial v a = ratVal s ∧ monomial v b = ratVal r} := by
  have heq (e : Fin k → ℤ) (t : ℚ) : GammaOrderLogic.GammaDefinable S_base
      {v : Fin k → GammaU | monomial v e = ratVal t} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (monomial_map_definable S_base e)
      (GammaDefinableMaps.constant_definable S_base (ratVal t) (ratVal_closure_S t))
  exact GammaRelationLogic.inter_definable_base S_base _ _ (relOpenRatCone_definable_S hD)
    (GammaRelationLogic.inter_definable_base S_base _ _ (heq a s) (heq b r))

private theorem radialChartSlice_definable (P : ConeChart 2) (M : ℕ) (s : ℚ) :
    GammaOrderLogic.GammaDefinable S_base (radialChartSlice P M s) :=
  chartLinearSlice_definable P.D_cone _ _ _ _

private theorem ratVal_add (s r : ℚ) : ratVal (s + r) = ratVal s * ratVal r := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_mul, GammaCells.ι_qpow, GammaCells.ι_qpow, GammaCells.ι_qpow, add_smul]

private theorem ratVal_pow (s : ℚ) (M : ℕ) : ratVal s ^ M = ratVal ((M : ℚ) * s) := by
  apply GammaCells.ι_injective
  rw [GammaCells.ι_npow, GammaCells.ι_qpow, GammaCells.ι_qpow,
    ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]

private theorem chiOf_radialChartSlice (P : ConeChart 2) (M : ℕ) {s : ℚ} (hs : 0 < s) :
    chiOf S_base (radialChartSlice P M s) =
      chiOf S_base (coneSlice P.D (P.a 0) (P.a 1) ((M : ℚ) + s⁻¹)) := by
  let r : ℚ := (M : ℚ) + s⁻¹
  let E := radialChartSlice P M s
  let C := coneSlice P.D (P.a 0) (P.a 1) r
  let T (v : Fin P.k → GammaU) (i : Fin P.k) := GammaCells.qpow (v i) s
  have hE : GammaOrderLogic.GammaDefinable S_base E := radialChartSlice_definable P M s
  have hC : GammaOrderLogic.GammaDefinable S_base C :=
    chartLinearSlice_definable P.D_cone _ _ _ _
  have hT := graphOn_scaleQ_definable C hC s
  have hshift (v : Fin P.k → GammaU) (hv : monomial v (P.a 0) = ratVal s) :
      monomial v (P.a 1 - M • P.a 0) = ratVal 1 ↔
        monomial v (P.a 1) = ratVal (1 + (M : ℚ) * s) := by
    rw [monomial_sub_nsmul, hv, div_eq_iff_eq_mul, ratVal_pow, ratVal_add]
  have hroot : Function.Injective (fun u : GammaU => GammaCells.qpow u s) := by
    intro u w h
    have he := congrArg (fun x => GammaCells.qpow x s⁻¹) h
    simpa only [qpow_qpow, inv_mul_cancel₀ hs.ne', qpow_one] using he
  have hsa : GammaCells.qpow (ratVal 1) s = ratVal s := by rw [qpow_qpow, mul_one]
  have hsb : GammaCells.qpow (ratVal r) s = ratVal (1 + (M : ℚ) * s) := by
    rw [qpow_qpow, show s * r = 1 + (M : ℚ) * s by
      dsimp [r]
      rw [mul_add, mul_inv_cancel₀ hs.ne']
      ring]
  have hmem (v : Fin P.k → GammaU) : T v ∈ E ↔ v ∈ C := by
    simp only [E, radialChartSlice, C, coneSlice, T, Set.mem_ofPred_eq,
      mem_relOpenRatCone_scaleQ P.D_cone hs v, monomial_scaleQ]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨ha, hb⟩
      refine ⟨hroot (ha.trans hsa.symm), hroot ?_⟩
      change GammaCells.qpow (monomial v (P.a 1)) s = GammaCells.qpow (ratVal r) s
      rw [hsb]
      have ha' : monomial (T v) (P.a 0) = ratVal s :=
        (monomial_scaleQ s v _).trans ha
      have hb' : monomial (T v) (P.a 1 - M • P.a 0) = ratVal 1 :=
        (monomial_scaleQ s v _).trans hb
      rw [← monomial_scaleQ s v]
      exact (hshift (T v) ha').mp hb'
    · rintro ⟨ha, hb⟩
      have ha' : monomial (T v) (P.a 0) = ratVal s := by
        simp only [T, monomial_scaleQ, ha, hsa]
      refine ⟨by rw [ha, hsa], ?_⟩
      rw [← monomial_scaleQ s v, hshift (T v) ha']
      simp only [T, monomial_scaleQ, hb, hsb]
  have hinv (v : Fin P.k → GammaU) :
      T (fun i => GammaCells.qpow (v i) s⁻¹) = v := by
    funext i
    simp only [T, qpow_qpow, mul_inv_cancel₀ hs.ne', qpow_one]
  have hbij : Set.BijOn T C E := by
    refine ⟨fun v hv => (hmem v).mpr hv, fun v _ w _ h => ?_, fun v hv => ?_⟩
    · exact funext (fun i => hroot (congrFun h i))
    · exact ⟨_, (hmem _).mp ((hinv v).symm ▸ hv), hinv v⟩
  rw [chiOf_S _ hE, chiOf_S _ hC]
  exact (chi_b_definable_bijection S_context C hC E hE T hT hbij).symm

private theorem radialChart_slice_carrier_eq (P : ConeChart 2) (M : ℕ) (s : ℚ)
    (T : Set (Fin 2 → RV0U)) (hT : ∀ y : Fin 2 → RV0U, y ∈ T ↔
      (∀ l, y l ≠ 0) ∧ Values.vrv (y 0) = (ratVal s).val ∧
        y 1 = rvScalarT 1 * y 0 ^ M) :
    {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧
      (fun l => vrv (P.uPart x l)) ∈ P.D ∧ (fun l => (P.coord l x : RV0U)) ∈ T} =
    {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧
      P.uPart x ∈ sharp (radialChartSlice P M s) ∧
      (monomial (P.zPart x) (P.α 1 - M • P.α 0) *
        monomial (P.uPart x) (P.a 1 - M • P.a 0)).val = rvScalarT 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, hT, sharp, radialChartSlice]
  refine and_congr_right fun hz => ?_
  have hval : Values.vrv (P.coord 0 x : RV0U) = (ratVal s).val ↔
      monomial (fun l => vrv (P.uPart x l)) (P.a 0) = ratVal s := by
    change (vrv (P.coord 0 x)).val = (ratVal s).val ↔ _
    rw [Subtype.val_injective.eq_iff, coneChart_coord_value P 0 x hz]
  have hprod : P.coord 1 x / P.coord 0 x ^ M =
      monomial (P.zPart x) (P.α 1 - M • P.α 0) *
        monomial (P.uPart x) (P.a 1 - M • P.a 0) := by
    simp only [ConeChart.coord, monomial_sub_nsmul, mul_pow, mul_div_mul_comm]
  have hshift : (P.coord 1 x : RV0U) = rvScalarT 1 * (P.coord 0 x : RV0U) ^ M ↔
      (monomial (P.zPart x) (P.α 1 - M • P.α 0) *
        monomial (P.uPart x) (P.a 1 - M • P.a 0)).val = rvScalarT 1 := by
    rw [← hprod, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      div_eq_iff (pow_ne_zero _ (Units.ne_zero _))]
  constructor
  · rintro ⟨hD, -, ha, hb⟩
    have hprodVal := vrv_eq_ratVal_one (hshift.mp hb)
    rw [map_mul, monomial_residue_value P hz, one_mul, monomial_value] at hprodVal
    exact ⟨⟨hD, hval.mp ha, hprodVal⟩, hshift.mp hb⟩
  · rintro ⟨⟨hD, ha, -⟩, hb⟩
    exact ⟨hD, fun l => Units.ne_zero (P.coord l x), hval.mpr ha, hshift.mpr hb⟩

private def radialChartPrepared (P : ConeChart 2) (M : ℕ) (s : ℚ)
    (hne : (radialChartSlice P M s).Nonempty) : PreparedPiece where
  m := P.m
  k := P.k
  Z := P.Z
  Z_subset := P.Z_subset
  E := radialChartSlice P M s
  E_nonempty := hne
  E_poly := rationalPolyhedral_of_definable_S (radialChartSlice_definable P M s)
  J := 1
  h := fun _ => gammaGroundRVUnitRectangularMonomialMap P.Z
    (fun _ : Fin 1 => P.α 1 - M • P.α 0)
  h_residue := fun _ z => monomial_residue_value P z.property _
  a := fun _ => P.a 1 - M • P.a 0
  a_const := fun _ _ hγ _ hδ => hγ.2.2.trans hδ.2.2.symm

private theorem radialChart_slice_evaluation (P : ConeChart 2) (M : ℕ) :
    ∃ κ : KMuHatVar, ∀ (s : ℚ)
      (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))),
      V.carrier = {x | P.zPart x ∈ P.Z.carrier ∧
        P.uPart x ∈ sharp (radialChartSlice P M s) ∧
        (monomial (P.zPart x) (P.α 1 - M • P.α 0) *
          monomial (P.uPart x) (P.a 1 - M • P.a 0)).val = rvScalarT 1} →
      ∀ {d : ℕ} (X : RVObjectOver S_base d), GammaGroundBijection X.domain V →
        ThetaEquiv (Eb S_context (rvModPClass X)) =
          (chiOf S_base (radialChartSlice P M s) : KMuHatVar) * κ := by
  let a := P.a 1 - M • P.a 0
  let E := radialChartSlice P M
  have hempty (s : ℚ) (he : ¬ (E s).Nonempty)
      (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k)))
      (hV : V.carrier = {x | P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp (E s) ∧
        (monomial (P.zPart x) (P.α 1 - M • P.α 0) * monomial (P.uPart x) a).val = rvScalarT 1})
      {d : ℕ} (X : RVObjectOver S_base d) (eX : GammaGroundBijection X.domain V)
      (κ : KMuHatVar) :
      ThetaEquiv (Eb S_context (rvModPClass X)) = (chiOf S_base (E s) : KMuHatVar) * κ := by
    have hX : X.domain.carrier = ∅ := by
      ext x
      refine ⟨fun hx => ?_, False.elim⟩
      let v : V := eX.map ⟨x, hx⟩
      have hv := (Set.ext_iff.mp hV v.val).mp v.property
      exact he ⟨_, hv.2.1⟩
    rw [Set.not_nonempty_iff_eq_empty.mp he, chiOf_empty, Int.cast_zero, zero_mul,
      rvModPClass, AllExponent.Section2.rvClass, gammaGroundRVSemiringClass_of_empty X hX,
      map_zero, map_zero, map_zero, map_zero]
  by_cases hsome : ∃ s : ℚ, (E s).Nonempty
  · obtain ⟨s₀, hs₀⟩ := hsome
    have hane : a ≠ 0 := by
      intro hzero
      obtain ⟨γ, hγ⟩ := hs₀
      have hval : monomial γ a = ratVal 1 := hγ.2.2
      rw [hzero, monomial_zero] at hval
      exact ratVal_one_ne_one hval.symm
    obtain ⟨e, a₀, ha, ha₀⟩ := exists_primitive_factor a hane
    let Q₀ := radialChartPrepared P M s₀ hs₀
    obtain ⟨K, hr, hw, hdom⟩ := corollary_4_3_exists Q₀ rfl e
    refine ⟨DiamondIntegral.Section8.Truncation.dcClass K * torusVar ^ (P.k - 1), ?_⟩
    intro s V hV d X eX
    by_cases hs : (E s).Nonempty
    · let Q := radialChartPrepared P M s hs
      have hVQ : V.carrier =
          {x | x ∈ Q.carrier ∧ (Q.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
        rw [hV]
        ext x
        constructor
        · rintro ⟨hz, hu, hEq⟩
          refine ⟨⟨hz, hu⟩, ?_⟩
          change (if hz : P.zPart x ∈ P.Z.carrier then
            monomial (P.zPart x) (P.α 1 - M • P.α 0) * monomial (P.uPart x) a
            else 1).val = rvScalarT 1
          rw [dite_eq_left hz]
          exact hEq
        · rintro ⟨⟨hz, hu⟩, hEq⟩
          refine ⟨hz, hu, ?_⟩
          change (if hz : P.zPart x ∈ P.Z.carrier then
            monomial (P.zPart x) (P.α 1 - M • P.α 0) * monomial (P.uPart x) a
            else 1).val = rvScalarT 1 at hEq
          change P.zPart x ∈ P.Z.carrier at hz
          rwa [dite_eq_left hz] at hEq
      have hval : ∀ γ ∈ Q.E, monomial γ (Q.a ⟨0, Nat.zero_lt_one⟩) = ratVal 1 :=
        fun _ hγ => hγ.2.2
      -- All nonempty slices share the residue monomial and its Kummer cover.
      have hEval := corollary_4_3 Q rfl hval e a₀ ha ha₀ 1 one_ne_zero V hVQ X eX K hr hw hdom
      rw [mul_assoc] at hEval
      exact hEval
    · exact hempty s hs V hV X eX _
  · refine ⟨0, fun s V hV _ X eX => ?_⟩
    exact hempty s (fun hs => hsome ⟨s, hs⟩) V hV X eX _

end ChartSlices

section ShiftedSlices

open DiamondIntegral.Section4
open SpecialTransformations.DefinableGeometry (DefSet Map)

private theorem rvMonomial_eq_t_definable (a : Fin 2 → ℤ) :
    GammaGroundDefinable ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 2)
      {x | (monomial x a).val = rvU tElem} := by
  have ht : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
      {fun _ : Fin 1 => rvU tElem} := by
    rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
    exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
      (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
  let f := (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 1) S_base.real)).comp
    (rvUnitRectangularMonomialMap S_base.real (fun _ : Fin 1 => a))
  refine (ht.preimage f).congr fun x => ?_
  change (fun _ : Fin 1 => (monomial x a).val) ∈
    ({fun _ : Fin 1 => rvU tElem} : Set (Fin 1 → RV0U)) ↔ _
  rw [Set.mem_singleton_iff, funext_iff, Fin.forall_fin_one]
  rfl

private theorem radial_rvScalarT_one : rvScalarT 1 = rvU tElem := by
  simp only [rvScalarT, cVF, map_one, one_mul]

private def shiftedTarget (M : ℕ) (s : ℚ) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) := by
  have hs : GammaOrderLogic.GammaDefinable S_base {v : Fin 2 → GammaU | v 0 = ratVal s} :=
    GammaDefinableMaps.equal_maps_definable S_base _ _
      (GammaDefinableMaps.projection_definable S_base (0 : Fin 2))
      (GammaDefinableMaps.constant_definable S_base (ratVal s) (ratVal_closure_S s))
  let V := gammaGroundRVUnitGammaPreimage (Section3GammaCodeBridge.native ambient.hc _ hs)
  let W : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 2) :=
    ⟨_, rvMonomial_eq_t_definable ![-(M : ℤ), 1]⟩
  exact (GammaGroundMap.ofGlobal (V.inter W)
    (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 2) S_base.real))
    (fun _ => Set.mem_univ _)).image

private theorem mem_shiftedTarget (M : ℕ) (s : ℚ) (y : Fin 2 → RV0U) :
    y ∈ (shiftedTarget M s).carrier ↔ (∀ l, y l ≠ 0) ∧
      Values.vrv (y 0) = (ratVal s).val ∧ y 1 = rvScalarT 1 * y 0 ^ M := by
  change (∃ u : {u : Fin 2 → RVU | rvUnitTupleValues u 0 = ratVal s ∧
      (monomial u ![-(M : ℤ), 1]).val = rvU tElem},
      (fun i => (u.val i : RV0U)) = y) ↔ _
  have hm (u : Fin 2 → RVU) : (monomial u ![-(M : ℤ), 1]).val = rvU tElem ↔
      (u 1 : RV0U) = rvScalarT 1 * (u 0 : RV0U) ^ M := by
    simp only [monomial, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, zpow_natCast, zpow_one, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.val_pow_eq_pow_val]
    rw [mul_comm, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ (Units.ne_zero (u 0))),
      radial_rvScalarT_one]
  constructor
  · rintro ⟨⟨u, hv, he⟩, rfl⟩
    exact ⟨fun l => Units.ne_zero (u l), congrArg Subtype.val hv, (hm u).mp he⟩
  · rintro ⟨hnz, hv, he⟩
    let u : Fin 2 → RVU := fun l => Units.mk0 (y l) (hnz l)
    exact ⟨⟨u, Subtype.ext hv, (hm u).mpr he⟩, rfl⟩

private def radialMilnorSlice {m : ℕ}
    {B : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0)}
    (f h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (s : ℚ) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0) :=
  milnorSlice (mixedToS (valueRestrict (setCToS0 B) (mapCToS0 f) (ratPoint s)
    (isRationalPolyhedralSet_ratPoint s)))
    ((vfMapToS (mapCToS0 h)).restrict
      (valueRestrict_subset (setCToS0 B) (mapCToS0 f) (ratPoint s) (isRationalPolyhedralSet_ratPoint s)))

private theorem mem_radialMilnorSlice {m : ℕ}
    {B : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0)}
    (f h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (s : ℚ) (x : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
    x ∈ (radialMilnorSlice f h s).carrier ↔ ∃ b : B, b.val = x ∧
      Values.vfValueHom ((f b).val 0) = (ratVal s).val ∧ rvU ((h b).val 0) = rvU tElem := by
  let V := valueRestrict (setCToS0 B) (mapCToS0 f) (ratPoint s) (isRationalPolyhedralSet_ratPoint s)
  let hsub : V.carrier ⊆ B.carrier :=
    valueRestrict_subset (setCToS0 B) (mapCToS0 f) (ratPoint s) (isRationalPolyhedralSet_ratPoint s)
  constructor
  · rintro ⟨a, ha, hr⟩
    obtain ⟨b, hb, t, ht, hv⟩ := a.property
    let bC : B := ⟨b.val, b.property⟩
    have hab : (⟨a.val, hsub a.property⟩ : B) = bC := Subtype.ext hb.symm
    change rvU ((h (⟨a.val, hsub a.property⟩ : B)).val 0) = rvU tElem at hr
    rw [hab] at hr
    exact ⟨bC, hb.trans ha, hv.symm.trans (congrArg Subtype.val (show t 0 = ratVal s from ht)), hr⟩
  · rintro ⟨b, rfl, hv, hr⟩
    let a : mixedToS V := ⟨b.val, ⟨⟨b.val, b.property⟩, rfl, fun _ => ratVal s, rfl, hv.symm⟩⟩
    exact ⟨a, rfl, hr⟩

private def shiftedSlice {m : ℕ}
    {B : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0)}
    (f h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (M : ℕ) (s : ℚ) : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) m 0) := by
  have hreal : C_base.real ⊆ S_base.real := DiamondIntegral.Section8.Remark815.CC_sub_real ambient
  have hgamma : C_base.gamma ⊆ S_base.gamma := Set.empty_subset _
  exact ((radialLabels f h).monoBase hreal hgamma).toUniv.preimage (shiftedTarget M s)

private theorem shiftedSlice_preimage {m : ℕ}
    {B : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) m 0)}
    (f h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (M : ℕ) (s : ℚ) (x : (rawMixedSpace (M := 𝕌) m 0).Carrier) :
    x ∈ (shiftedSlice f h M s).carrier ↔
      ∃ v : B, v.val = x ∧ (radialLabels f h v).val ∈ (shiftedTarget M s).carrier :=
  Iff.rfl

private def replaceLast (n : ℕ) :
    Map (DefSet.univ ((rawMixedSpace (M := 𝕌) (n + 1) 0).prod (rawVFSpace (M := 𝕌) 1)) S_base.real)
      (DefSet.univ (rawMixedSpace (M := 𝕌) (n + 1) 0) S_base.real) := by
  let Q := rawMixedSpace (M := 𝕌) (n + 1) 0
  let R := rawVFSpace (M := 𝕌) 1
  let f (x : (Q.prod R).Carrier) : Q.Carrier := (Fin.snoc (Fin.init x.1.1) (x.2 0), x.1.2)
  let zero : R.Index := (0 : Fin 1)
  let index : Q.Index → (Q.prod R).Index :=
    Sum.elim (Fin.lastCases (Sum.inr zero) (fun i => Sum.inl (Sum.inl i.castSucc)))
      (fun i => i.elim0)
  have hcode (x : (Q.prod R).domain) : mixedValues (f ((Q.prod R).decode x)) = x.val ∘ index := by
    let xl : Q.domain := ⟨x.val ∘ Sum.inl, x.property.1⟩
    let xr : R.domain := ⟨x.val ∘ Sum.inr, x.property.2⟩
    funext i
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Function.comp_apply, index, Sum.elim_inl, Fin.lastCases_last]
        change (Fin.snoc (Fin.init (Q.decode xl).1) (R.decode xr 0) (Fin.last n)).val =
          x.val (Sum.inr zero)
        rw [Fin.snoc_last]
        exact congrFun (vfValues_decode xr) 0
      · simp only [Function.comp_apply, index, Sum.elim_inl, Fin.lastCases_castSucc]
        change (Fin.snoc (Fin.init (Q.decode xl).1) (R.decode xr 0) j.castSucc).val =
          x.val (Sum.inl (Sum.inl j.castSucc))
        rw [Fin.snoc_castSucc]
        exact congrFun (mixedValues_decode xl) (Sum.inl j.castSucc)
    · exact i.elim0
  refine Map.ofCodes _ f (fun x => x ∘ index) (fun _ => Set.DefinableFun.proj LRV)
    (fun x => ?_) ?_
  · rw [← hcode x]
    exact mixedValues_mem_domain _
  · intro x
    exact mixedValues_injective ((mixedValues_decode _).trans (hcode x).symm)

private theorem shiftedSlice_volume (q : ℚ) (c : ℂ) (μ N : ℕ)
    (R : MvPolynomial (Fin 2) ℂ) (s : ℚ)
    (hne : ∀ v l, (radialLabels (powMap (hatG A G F q c) q.num.natAbs)
      (hatMap A G F q c μ R) v).val l ≠ 0) :
    VolObj (vfSetObject (radialMilnorSlice (powMap (hatG A G F q c) q.num.natAbs)
      (hatMap A G F q c μ R) s)) =
    VolObj (vfSetObject (shiftedSlice (powMap (hatG A G F q c) q.num.natAbs)
      (hatMap A G F q c μ R) (μ * N) s)) := by
  let B := hatDomain A G F q c
  let BS := mixedToS (setCToS0 B)
  let f := powMap (hatG A G F q c) q.num.natAbs
  let h := hatMap A G F q c μ R
  let φ (v : B) := (f v).val 0
  let C := radialMilnorSlice f h s
  let D := shiftedSlice f h (μ * N) s
  have hφ (v : B) : φ v ≠ 0 := pow_ne_zero _ (hatBase_data A G F q c v).1
  have hC (v : B) : v.val ∈ C.carrier ↔
      Values.vfValueHom (φ v) = (ratVal s).val ∧ rvU ((h v).val 0) = rvU tElem := by
    rw [mem_radialMilnorSlice]
    constructor
    · rintro ⟨w, hw, hv, hr⟩
      have e : w = v := Subtype.ext hw
      exact e ▸ ⟨hv, hr⟩
    · exact fun hv => ⟨v, rfl, hv⟩
  have hD (v : B) : v.val ∈ D.carrier ↔
      Values.vfValueHom (φ v) = (ratVal s).val ∧
        rvU ((h v).val 0) = rvU tElem * rvU (φ v) ^ (μ * N) := by
    have hmem (w : B) :
        (radialLabels f h w).val ∈ (shiftedTarget (μ * N) s).carrier ↔
        Values.vfValueHom (φ w) = (ratVal s).val ∧
          rvU ((h w).val 0) = rvU tElem * rvU (φ w) ^ (μ * N) := by
      rw [mem_shiftedTarget, and_iff_right (hne w), radialLabels_apply, radial_rvScalarT_one]
      rfl
    rw [shiftedSlice_preimage]
    constructor
    · rintro ⟨w, hw, hr⟩
      have e : w = v := Subtype.ext hw
      exact (hmem v).mp (e ▸ hr)
    · exact fun hv => ⟨v, rfl, (hmem v).mpr hv⟩
  let setY (v : B) (y : VFU) (hy : y ≠ 0) : B :=
    ⟨(Fin.snoc (Fin.init v.val.1) y, v.val.2), by
      change (Fin.init (Fin.snoc (Fin.init v.val.1) y), v.val.2) ∈
        (radialDomain A G F q c).carrier ∧ Fin.snoc (Fin.init v.val.1) y (Fin.last n) ≠ 0
      rw [Fin.init_snoc, Fin.snoc_last]
      exact ⟨v.property.1, hy⟩⟩
  have hbase (v : B) (y : VFU) (hy : y ≠ 0) :
      hatBase A G F q c (setY v y hy) = hatBase A G F q c v := by
    apply Subtype.ext
    change (Fin.init (Fin.snoc (Fin.init v.val.1) y), v.val.2) = (Fin.init v.val.1, v.val.2)
    rw [Fin.init_snoc]
  have hφset (v : B) (y : VFU) (hy : y ≠ 0) : φ (setY v y hy) = φ v := by
    change (G (hatBase A G F q c (setY v y hy))).val 0 ^ q.num.natAbs =
      (G (hatBase A G F q c v)).val 0 ^ q.num.natAbs
    rw [hbase v y hy]
  have hmul (v : B) : v.val.1 (Fin.last n) * φ v ^ N ≠ 0 :=
    mul_ne_zero v.property.2 (pow_ne_zero _ (hφ v))
  have hdiv (v : B) : v.val.1 (Fin.last n) / φ v ^ N ≠ 0 :=
    div_ne_zero v.property.2 (pow_ne_zero _ (hφ v))
  let up (v : B) := setY v (v.val.1 (Fin.last n) * φ v ^ N) (hmul v)
  let down (v : B) := setY v (v.val.1 (Fin.last n) / φ v ^ N) (hdiv v)
  have hφup (v : B) : φ (up v) = φ v := hφset v _ (hmul v)
  have hφdown (v : B) : φ (down v) = φ v := hφset v _ (hdiv v)
  have hrvup (v : B) : rvU ((h (up v)).val 0) =
      rvU ((h v).val 0) * rvU (φ v) ^ (μ * N) := by
    have hy : (up v).val.1 (Fin.last n) = v.val.1 (Fin.last n) * φ v ^ N := by
      simp only [up, setY, Fin.snoc_last]
    have hh : (h (up v)).val 0 = (h v).val 0 * φ v ^ (μ * N) := by
      change (hatMap A G F q c μ R (up v)).val 0 = (hatMap A G F q c μ R v).val 0 * _
      rw [hatMap_apply, hatMap_apply, show hatBase A G F q c (up v) = hatBase A G F q c v from
        hbase v _ (hmul v), hy, mul_pow, ← pow_mul, Nat.mul_comm N μ]
      exact mul_right_comm _ _ _
    let rv := RVOperations.rvHom (M := 𝕌)
    change rv ((h (up v)).val 0) = rv ((h v).val 0) * rv (φ v) ^ (μ * N)
    rw [hh, map_mul, map_pow]
  have hUp (v : B) : down (up v) = v := by
    apply Subtype.ext
    change (Fin.snoc (Fin.init (up v).val.1) ((up v).val.1 (Fin.last n) / φ (up v) ^ N),
      (up v).val.2) = v.val
    rw [hφup]
    simp only [up, setY, Fin.init_snoc, Fin.snoc_last, mul_div_cancel_right₀ _ (pow_ne_zero _ (hφ v)),
      Fin.snoc_init_self]
    rfl
  have hDown (v : B) : up (down v) = v := by
    apply Subtype.ext
    change (Fin.snoc (Fin.init (down v).val.1) ((down v).val.1 (Fin.last n) * φ (down v) ^ N),
      (down v).val.2) = v.val
    rw [hφdown]
    simp only [down, setY, Fin.init_snoc, Fin.snoc_last, div_mul_cancel₀ _ (pow_ne_zero _ (hφ v)),
      Fin.snoc_init_self]
    rfl
  -- Multiplication by `φ^N` carries the Milnor slice to the shifted slice.
  let newY := compMap (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ N) (hatY A G F q c) f
  let shift : GammaGroundMap BS (GammaGroundDefSet.univ ambient.hc S_base
      (rawMixedSpace (M := 𝕌) (n + 1) 0)) :=
    (GammaGroundMap.ofGlobal (BS.prod (GammaGroundDefSet.univ ambient.hc S_base
      (rawVFSpace (M := 𝕌) 1))) _ (replaceLast n) (fun _ => Set.mem_univ _)).comp
      ((GammaGroundMap.id BS).pair (vfMapToS (mapCToS0 newY)))
  have hShiftVal (v : B) : (shift ⟨v.val, v.property⟩).val = (up v).val := by
    change (Fin.snoc (Fin.init v.val.1) ((newY v).val 0), v.val.2) =
      (Fin.snoc (Fin.init v.val.1) (v.val.1 (Fin.last n) * φ v ^ N), v.val.2)
    rw [show (newY v).val 0 = (hatY A G F q c v).val 0 ^ 1 * (f v).val 0 ^ N from
      compMap_monomial_apply B (hatY A G F q c) f 1 N v, pow_one]
    rfl
  have hCs : C.carrier ⊆ BS.carrier := by
    intro x hx
    obtain ⟨v, rfl, -⟩ := (mem_radialMilnorSlice f h s x).mp hx
    exact v.property
  let sh : GammaGroundMap C D := (shift.restrict hCs).corestrict (fun x => by
    obtain ⟨v, hv, hval, hrv⟩ := (mem_radialMilnorSlice f h s x.val).mp x.property
    have he : (⟨x.val, hCs x.property⟩ : BS) = ⟨v.val, v.property⟩ := Subtype.ext hv.symm
    change (shift (⟨x.val, hCs x.property⟩ : BS)).val ∈ D.carrier
    rw [he, hShiftVal]
    exact (hD (up v)).mpr ⟨by rwa [hφup], by rw [hrvup, hφup, hrv]⟩)
  have hsv (x : C) (v : B) (hv : v.val = x.val) : (sh x).val = (up v).val := by
    have he : (⟨x.val, hCs x.property⟩ : BS) = ⟨v.val, v.property⟩ := Subtype.ext hv.symm
    change (shift (⟨x.val, hCs x.property⟩ : BS)).val = _
    rw [he, hShiftVal]
  have hbij : Function.Bijective sh := by
    constructor
    · intro x₁ x₂ he
      obtain ⟨v₁, hv₁, -⟩ := (mem_radialMilnorSlice f h s x₁.val).mp x₁.property
      obtain ⟨v₂, hv₂, -⟩ := (mem_radialMilnorSlice f h s x₂.val).mp x₂.property
      have hu : up v₁ = up v₂ := Subtype.ext ((hsv x₁ v₁ hv₁).symm.trans
        ((congrArg Subtype.val he).trans (hsv x₂ v₂ hv₂)))
      have hv := congrArg down hu
      rw [hUp, hUp] at hv
      exact Subtype.ext (hv₁.symm.trans (hv ▸ hv₂))
    · intro x
      obtain ⟨v, hv, -⟩ := (shiftedSlice_preimage f h (μ * N) s x.val).mp x.property
      have hx : v.val ∈ D.carrier := hv ▸ x.property
      obtain ⟨hval, hrv⟩ := (hD v).mp hx
      have hdown : (down v).val ∈ C.carrier := by
        apply (hC (down v)).mpr
        refine ⟨by rwa [hφdown], ?_⟩
        have he := hrvup (down v)
        rw [hDown, hφdown, hrv] at he
        exact (mul_right_cancel₀ (pow_ne_zero _ ((RVOperations.rv_ne_zero _).mpr (hφ v))) he).symm
      refine ⟨⟨(down v).val, hdown⟩, Subtype.ext ?_⟩
      rw [hsv _ (down v) rfl, hDown]
      exact hv
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (show GammaGroundBijection C D from ⟨sh, hbij⟩)

end ShiftedSlices

/-! ## Theorem 5.2 (a) -/

/-- **Theorem 5.2 (a), first assertion.** Let `(A, G, F)` be a pair, `q ∈ ℚ⁺`, `c ∈ ℂ^×`, `μ ≥ 1` and
`P''` nonzero with `Q_{P''}(c) ≠ 0`. For every `γ ∈ ℚ⁺`, `𝒮_H([Â^γ]) = D^{A,μ}_q(c; P'')`. -/
theorem theorem_5_2_a (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0)
    {μ : ℕ} (hμ : 1 ≤ μ) {P'' : MvPolynomial (Fin 2) ℂ} (hP'' : P'' ≠ 0)
    (hQ : (edgePoly P'' q).eval c ≠ 0) {γ : ℚ} (hγ : 0 < γ) :
    dmuClassOn A G F q c μ P'' (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ) =
      dmuClass A G F q c μ P'' := by
  let f := powMap (hatG A G F q c) q.num.natAbs
  let h := hatMap A G F q c μ P''
  let ρ := radialLabels f h
  have hρ : ∀ v l, (ρ v).val l ≠ 0 := hatLabels_ne_zero A G F hpair hq hc μ hP'' hQ
  obtain ⟨m, P, -, -, hvol⟩ := coneCharts_volume_realized (hatDomain A G F q c) ρ hρ
  -- Choose a shift past the walls of every chart.
  choose W _hWpos hW using fun i =>
    exists_walls_coneSlice (P i).D_cone ((P i).a 0) ((P i).a 1)
  let walls : Finset ℚ := Finset.univ.biUnion W
  obtain ⟨bound, hbound⟩ := walls.finite_toSet.bddAbove
  obtain ⟨N, hN⟩ := exists_nat_gt (max 0 bound)
  let M := μ * N
  have hNM : N ≤ M := by
    simpa only [M, one_mul] using Nat.mul_le_mul_right N hμ
  have hM (i : Fin m) (w : ℚ) (hw : w ∈ W i) : w < (M : ℚ) := by
    have hmem : w ∈ walls := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hw⟩
    exact (((hbound hmem).trans (le_max_right (0 : ℚ) bound)).trans_lt hN).trans_le
      (Nat.cast_le.mpr hNM)
  have hχ (i : Fin m) (s s' : ℚ) (hs : 0 < s) (hs' : 0 < s') :
      chiOf S_base (radialChartSlice (P i) M s) =
        chiOf S_base (radialChartSlice (P i) M s') := by
    rw [chiOf_radialChartSlice (P i) M hs, chiOf_radialChartSlice (P i) M hs']
    have ht (z : ℚ) (hz : 0 < z) (w : ℚ) (hw : w ∈ W i) : w < (M : ℚ) + z⁻¹ :=
      (hM i w hw).trans (lt_add_of_pos_right _ (inv_pos.mpr hz))
    refine hW i _ _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) (inv_pos.mpr hs))
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg M) (inv_pos.mpr hs')) ?_ ?_ ?_
    · intro hsW
      exact (lt_irrefl _ (ht s hs _ hsW))
    · intro hsW
      exact (lt_irrefl _ (ht s' hs' _ hsW))
    · intro w hw
      simp only [not_lt.mpr (ht s hs w hw).le, not_lt.mpr (ht s' hs' w hw).le]
  choose κ hκ using fun i => radialChart_slice_evaluation (P i) M
  have hsum (s : ℚ) :
      dmuClassOn A G F q c μ P'' (ratPoint s) (isRationalPolyhedralSet_ratPoint s) =
        ∑ i, (chiOf S_base (radialChartSlice (P i) M s) : KMuHatVar) * κ i := by
    change VolObj (vfSetObject (radialMilnorSlice f h s)) = _
    rw [shiftedSlice_volume A G F q c μ N P'' s hρ]
    obtain ⟨V, _, X, hbij, hV, hsum⟩ :=
      hvol (shiftedTarget M s) (shiftedSlice f h M s) (shiftedSlice_preimage f h M s)
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact hκ i s (V i)
      ((hV i).trans (radialChart_slice_carrier_eq (P i) M s _ (mem_shiftedTarget M s)))
      (X i) (hbij i).some
  rw [dmuClass, hsum γ, hsum 1]
  exact Finset.sum_congr rfl fun i _ => by rw [hχ i γ 1 hγ one_pos]

/-- **Theorem 5.2 (a), the identity of its proof.** Let `(A, G, F)` be a pair, `q ∈ ℚ⁺`, `c ∈ ℂ^×`,
`μ ≥ 1` and `P''` nonzero with `Q_{P''}(c) ≠ 0`. For every rational polyhedral set `I ⊆ Γ_{>0}`,
`𝒮_H([Â ∩ {p v(G) ∈ I}]) = χ_b(I) D^{A,μ}_q(c; P'')`. -/
theorem theorem_5_2_a_values (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0)
    {μ : ℕ} (hμ : 1 ≤ μ) {P'' : MvPolynomial (Fin 2) ℂ} (hP'' : P'' ≠ 0)
    (hQ : (edgePoly P'' q).eval c ≠ 0)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (hIpos : ∀ s ∈ I, 1 < s 0) :
    dmuClassOn A G F q c μ P'' I hI = (chiOf S_base I : KMuHatVar) * dmuClass A G F q c μ P'' := by
  let B := setCToS0 (hatDomain A G F q c)
  let H := mapCToS0 (hatMap A G F q c μ P'')
  let φ := mapCToS0 (powMap (hatG A G F q c) q.num.natAbs)
  have hconst : ConstantOffWalls ∅ (sliceG B H φ) := by
    intro s s' hs hs' _ _ _
    exact (theorem_5_2_a A G F hpair hq hc hμ hP'' hQ hs).trans
      (theorem_5_2_a A G F hpair hq hc hμ hP'' hQ hs').symm
  have hStep := (proposition_5_1_b B H φ ∅ (by simp)).1 hconst I hI hIpos
  have hReps : cellReps ∅ = {1} := by simp [cellReps, cellMid]
  have hInter : I ∩ posCell ∅ 1 = I := by
    apply Set.inter_eq_left.mpr
    intro s hs
    exact ⟨hIpos s hs, by simp⟩
  rw [stepIntegral, hReps, Finset.sum_singleton, hInter, zsmul_eq_mul] at hStep
  exact hStep

end NewtonTree.Section5
