import NewtonTreeSection2.ConeDefs
import AllExponentSection7

/-! # Section 2: the monomial slice functions on cone charts (the computation of Lemma 2.3 (a))

The proof of Lemma 2.3 (a) presents `A ∩ {GF ≠ 0}` by cone charts for the leading-term map
`(rv ∘ G, rv ∘ F)` ([TS] Lemmas 3.2 and 3.3 over `ℂ`: `coneCharts_volume_realized`). On a chart
`Z × D^♯` the leading terms of `G` and `F` are `z^{α} u^{a}` and `z^{β} u^{b}`, so `G^i F^j` has the
leading term `z^{iα + jβ} u^{ia + jb}`, and the part of its Milnor fiber on the ray `v(F) = s v(G)`
is a prepared piece over `coneRaySlice D a b (ia + jb) s`; [TS] Corollary 4.3 evaluates it as
`χ_b` of that set times a class that does not depend on `s`.

* `sliceMono_chart_formula`: there are finitely many relatively open rational cones `D_ν ⊆ Γ^{k_ν}`
  with `a_ν, b_ν ∈ ℤ^{k_ν}` such that, for every `(i, j) ≠ (0, 0)`, there are classes `κ_ν^{(i,j)}`
  with `𝒜^{(i, j)}(s) = ∑_ν χ_b(coneRaySlice D_ν a_ν b_ν (i a_ν + j b_ν) s) κ_ν^{(i,j)}` for every
  `s ∈ ℚ⁺`. -/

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
open AllExponent.Section7
open AllExponent.Section4 hiding pairMap pairMap_graph_definable

/-! ## The nonzero leading-term map -/

private def pairLeadingTerms {n : ℕ}
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) :=
  (GammaGroundMap.ofGlobal _ _ (universalTupleRVMap C_base.real 2) (fun _ => Set.mem_univ _)).comp
    (pairMap G F)

private theorem pairLeadingTerms_apply {n : ℕ}
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (x : A) :
    (pairLeadingTerms G F x).val = ![rvU ((G x).val 0), rvU ((F x).val 0)] := by
  funext l
  fin_cases l <;> rfl

private def nonzeroRVPair :
    GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2) :=
  (GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawRVUnitSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2))
    (rvUnitToRVMap (SpecialTransformations.DefinableGeometry.DefSet.univ
      (rawRVUnitSpace (M := 𝕌) 2) C_base.real)) (fun _ => Set.mem_univ _)).image

private theorem mem_nonzeroRVPair (y : Fin 2 → RV0U) :
    y ∈ nonzeroRVPair.carrier ↔ ∀ l, y l ≠ 0 := by
  change (∃ u : GammaGroundDefSet.univ ambient.hc C_base (rawRVUnitSpace (M := 𝕌) 2),
    (fun l => (u.val l : RV0U)) = y) ↔ _
  constructor
  · rintro ⟨u, rfl⟩ l
    exact Units.ne_zero (u.val l)
  · intro h
    exact ⟨⟨fun l => Units.mk0 (y l) (h l), Set.mem_univ _⟩, rfl⟩

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- The domain where the two functions have nonzero leading terms. -/
private def nonzeroDomain : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) :=
  (pairLeadingTerms G F).preimage nonzeroRVPair

private def nonzeroLeadingTerms :
    GammaGroundMap (nonzeroDomain A G F)
      (GammaGroundDefSet.univ ambient.hc C_base (rawRVSpace (M := 𝕌) 2)) :=
  (pairLeadingTerms G F).restrict ((pairLeadingTerms G F).preimage_subset nonzeroRVPair)

private theorem nonzeroLeadingTerms_ne_zero (x : nonzeroDomain A G F) (l : Fin 2) :
    (nonzeroLeadingTerms A G F x).val l ≠ 0 := by
  obtain ⟨y, hy, h⟩ := x.property
  have hxy : (⟨x.val, (pairLeadingTerms G F).preimage_subset nonzeroRVPair x.property⟩ : A) = y :=
    Subtype.ext hy.symm
  change (pairLeadingTerms G F
    ⟨x.val, (pairLeadingTerms G F).preimage_subset nonzeroRVPair x.property⟩).val l ≠ 0
  rw [hxy]
  exact (mem_nonzeroRVPair _).mp h l

/-! ## The leading-term target for a monomial Milnor slice -/

section SliceTarget

open DiamondIntegral.Section4
open SpecialTransformations.DefinableGeometry

private theorem slopeRay_definable (s : ℚ) : GammaOrderLogic.GammaDefinable S_base (slopeRay s) := by
  unfold slopeRay
  refine GammaDefinableMaps.equal_maps_definable S_base _ _ ?_ ?_
  · simpa only [zpow_natCast] using GammaDefinableMaps.int_power_definable S_base _
      (GammaDefinableMaps.projection_definable S_base (1 : Fin 2)) (s.den : ℤ)
  · simpa only [zpow_natCast] using GammaDefinableMaps.int_power_definable S_base _
      (GammaDefinableMaps.projection_definable S_base (0 : Fin 2)) (s.num.natAbs : ℤ)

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

private theorem slice_rvScalarT_one : rvScalarT 1 = rvU tElem := by
  simp only [rvScalarT, cVF, map_one, one_mul]

private def sliceTarget (i j : ℕ) (s : ℚ) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  let V := gammaGroundRVUnitGammaPreimage
    (Section3GammaCodeBridge.native ambient.hc (slopeRay s) (slopeRay_definable s))
  let W : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) 2) :=
    ⟨_, rvMonomial_eq_t_definable ![(i : ℤ), (j : ℤ)]⟩
  (GammaGroundMap.ofGlobal (V.inter W)
    (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (rvUnitToRVMap (DefSet.univ (rawRVUnitSpace (M := 𝕌) 2) S_base.real))
    (fun _ => Set.mem_univ _)).image

private theorem sliceSlope_values_iff (s : ℚ) (t : Fin 2 → GammaU) :
    t ∈ slopeRay s ↔ (t 1).val ^ s.den = (t 0).val ^ s.num.natAbs := by
  change t 1 ^ s.den = t 0 ^ s.num.natAbs ↔ _
  rw [Subtype.ext_iff]
  change Values.gammaValHom (t 1 ^ s.den) = Values.gammaValHom (t 0 ^ s.num.natAbs) ↔ _
  simp only [map_pow]
  rfl

private theorem mem_sliceTarget (i j : ℕ) (s : ℚ) (y : Fin 2 → RV0U) :
    y ∈ (sliceTarget i j s).carrier ↔ (∀ l, y l ≠ 0) ∧
      Values.vrv (y 1) ^ s.den = Values.vrv (y 0) ^ s.num.natAbs ∧
      y 0 ^ i * y 1 ^ j = rvScalarT 1 := by
  change (∃ u : {u : Fin 2 → RVU | rvUnitTupleValues u ∈ slopeRay s ∧
      (monomial u ![(i : ℤ), (j : ℤ)]).val = rvU tElem}, (fun l => (u.val l : RV0U)) = y) ↔ _
  have hmon (u : Fin 2 → RVU) :
      (monomial u ![(i : ℤ), (j : ℤ)]).val = (u 0 : RV0U) ^ i * (u 1 : RV0U) ^ j := by
    simp only [monomial, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  constructor
  · rintro ⟨⟨u, hs, hm⟩, rfl⟩
    refine ⟨fun l => Units.ne_zero (u l), (sliceSlope_values_iff s _).mp hs, ?_⟩
    rw [slice_rvScalarT_one, ← hmon]
    exact hm
  · rintro ⟨hnz, hs, hm⟩
    let u : Fin 2 → RVU := fun l => Units.mk0 (y l) (hnz l)
    refine ⟨⟨u, (sliceSlope_values_iff s _).mpr hs, ?_⟩, rfl⟩
    rw [hmon]
    exact hm.trans slice_rvScalarT_one

end SliceTarget

/-! ## The Milnor slice as the inverse image of the target -/

private theorem chart_compMap_monomial_apply (i j : ℕ) (a : A) :
    (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F a).val 0 =
      (G a).val 0 ^ i * (F a).val 0 ^ j := by
  simp only [compMap_apply, cEval, DiamondIntegral.Section8.Milnor.fN, map_mul, map_pow,
    MvPolynomial.map_X, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]

private def sliceDomain (i j : ℕ) (s : ℚ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice
    (mixedToS (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (slopeRay s) (isRationalPolyhedralSet_slopeRay s)))
    ((vfMapToS (mapCToS0 (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F))).restrict
      (valueRestrictTuple_subset (setCToS0 A) (mapCToS0 (pairMap G F))
        (slopeRay s) (isRationalPolyhedralSet_slopeRay s)))

private theorem sliceDomain_mem (i j : ℕ) (s : ℚ) (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (sliceDomain A G F i j s).carrier ↔ ∃ a : A, a.val = x ∧
      ![rvU ((G a).val 0), rvU ((F a).val 0)] ∈ (sliceTarget i j s).carrier := by
  let label (a : A) : Fin 2 → RV0U := ![rvU ((G a).val 0), rvU ((F a).val 0)]
  have hlabel (a : setCToS0 A) (l : Fin 2) :
      Values.vrv (label ⟨a.val, a.property⟩ l) =
        Values.vfValueHom ((mapCToS0 (pairMap G F) a).val l) := by
    rw [mapCToS0_apply, pairMap_apply]
    fin_cases l <;> rfl
  have hmono (a : A) :
      rvU ((compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F a).val 0) =
        label a 0 ^ i * label a 1 ^ j := by
    rw [chart_compMap_monomial_apply A G F]
    change RVOperations.rvHom ((G a).val 0 ^ i * (F a).val 0 ^ j) =
      RVOperations.rvHom ((G a).val 0) ^ i * RVOperations.rvHom ((F a).val 0) ^ j
    simp only [map_mul, map_pow]
  constructor
  · rintro ⟨p, rfl, hr⟩
    obtain ⟨a, ha, t, ht, hv⟩ := p.property
    let aC : A := ⟨a.val, a.property⟩
    have he (l : Fin 2) : (t l).val = Values.vrv (label aC l) :=
      (hv l).trans (hlabel a l).symm
    refine ⟨aC, ha, (mem_sliceTarget i j s _).mpr ⟨?_, ?_, ?_⟩⟩
    · intro l hzero
      change label aC l = 0 at hzero
      exact (t l).property (by rw [he l, hzero, RVOperations.vrv_zero, Values.infinity_eq_zero])
    · rw [← he 0, ← he 1]
      exact (sliceSlope_values_iff s t).mp ht
    · have hsub : (⟨p.val, ha ▸ a.property⟩ : A) = aC := Subtype.ext ha.symm
      change rvU ((compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F
        ⟨p.val, ha ▸ a.property⟩).val 0) = rvU tElem at hr
      rw [hsub, hmono, ← slice_rvScalarT_one] at hr
      exact hr
  · rintro ⟨a, rfl, hmem⟩
    obtain ⟨hnz, hs, hm⟩ := (mem_sliceTarget i j s _).mp hmem
    let aS : setCToS0 A := ⟨a.val, a.property⟩
    let t : Fin 2 → GammaU := fun l => vrv (Units.mk0 (label a l) (hnz l))
    let p : mixedToS (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
        (slopeRay s) (isRationalPolyhedralSet_slopeRay s)) :=
      ⟨a.val, ⟨aS, rfl, t, (sliceSlope_values_iff s t).mpr hs, hlabel aS⟩⟩
    refine ⟨p, rfl, ?_⟩
    change rvU ((compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F a).val 0) = rvU tElem
    rw [hmono, ← slice_rvScalarT_one]
    exact hm

private theorem sliceDomain_preimage (i j : ℕ) (s : ℚ)
    (x : (rawMixedSpace (M := 𝕌) n 0).Carrier) :
    x ∈ (sliceDomain A G F i j s).carrier ↔ ∃ y : nonzeroDomain A G F, y.val = x ∧
      (nonzeroLeadingTerms A G F y).val ∈ (sliceTarget i j s).carrier := by
  rw [sliceDomain_mem]
  constructor
  · rintro ⟨y, rfl, hy⟩
    rw [← pairLeadingTerms_apply] at hy
    have hn := (mem_sliceTarget i j s _).mp hy
    let z : nonzeroDomain A G F := ⟨y.val, ⟨y, rfl, (mem_nonzeroRVPair _).mpr hn.1⟩⟩
    exact ⟨z, rfl, hy⟩
  · rintro ⟨y, rfl, hy⟩
    let z : A :=
      ⟨y.val, (pairLeadingTerms G F).preimage_subset nonzeroRVPair y.property⟩
    refine ⟨z, rfl, ?_⟩
    rw [← pairLeadingTerms_apply]
    exact hy

/-! ## The monomial equation on a cone chart -/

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

private theorem coneChart_coord_monomial (P : ConeChart 2) (i j : ℕ)
    (x : Fin (P.m + P.k) → RVU) :
    (P.coord 0 x : RV0U) ^ i * (P.coord 1 x : RV0U) ^ j =
      (monomial (P.zPart x) (i • P.α 0 + j • P.α 1) *
        monomial (P.uPart x) (i • P.a 0 + j • P.a 1)).val := by
  rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  simp only [ConeChart.coord, monomial_add, monomial_nat_smul, mul_pow]
  ac_rfl

private theorem coneChart_coord_ray (P : ConeChart 2) (s : ℚ) (x : Fin (P.m + P.k) → RVU)
    (hz : P.zPart x ∈ P.Z.carrier) :
    Values.vrv (P.coord 1 x : RV0U) ^ s.den = Values.vrv (P.coord 0 x : RV0U) ^ s.num.natAbs ↔
      monomial (fun r => vrv (P.uPart x r)) (P.a 1) ^ s.den =
        monomial (fun r => vrv (P.uPart x r)) (P.a 0) ^ s.num.natAbs := by
  change Values.gammaValHom (vrv (P.coord 1 x)) ^ s.den =
      Values.gammaValHom (vrv (P.coord 0 x)) ^ s.num.natAbs ↔ _
  rw [← map_pow (Values.gammaValHom (M := 𝕌)), ← map_pow (Values.gammaValHom (M := 𝕌)),
    coneChart_coord_value P 1 x hz, coneChart_coord_value P 0 x hz]
  exact Subtype.val_injective.eq_iff

private theorem vrv_eq_ratVal_one {r : RVU} (hr : (r : RV0U) = rvScalarT 1) :
    vrv r = ratVal 1 := by
  apply Subtype.ext
  change Values.vrv (r : RV0U) = (ratVal 1).val
  rw [hr]
  change Values.vfValueHom (cVF 1 * tElem) = (ratVal 1).val
  rw [show cVF (1 : ℂ) = 1 from map_one _, one_mul,
    DiamondIntegral.Section8.Milnor.value_tN ambient, ratVal_one]

private theorem coneChart_slice_carrier_eq (P : ConeChart 2) (i j : ℕ) (s : ℚ)
    (T : Set (Fin 2 → RV0U)) (hT : ∀ y : Fin 2 → RV0U, y ∈ T ↔
      (∀ l, y l ≠ 0) ∧ Values.vrv (y 1) ^ s.den = Values.vrv (y 0) ^ s.num.natAbs ∧
        y 0 ^ i * y 1 ^ j = rvScalarT 1) :
    {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧
      (fun l => vrv (P.uPart x l)) ∈ P.D ∧ (fun l => (P.coord l x : RV0U)) ∈ T} =
    {x : Fin (P.m + P.k) → RVU | P.zPart x ∈ P.Z.carrier ∧
      P.uPart x ∈ sharp (coneRaySlice P.D (P.a 0) (P.a 1) (i • P.a 0 + j • P.a 1) s) ∧
      (monomial (P.zPart x) (i • P.α 0 + j • P.α 1) *
        monomial (P.uPart x) (i • P.a 0 + j • P.a 1)).val = rvScalarT 1} := by
  ext x
  simp only [Set.mem_ofPred_eq, hT, coneChart_coord_monomial, sharp, coneRaySlice]
  refine and_congr_right fun hz => ?_
  rw [coneChart_coord_ray P s x hz]
  constructor
  · rintro ⟨hD, -, hray, hprod⟩
    refine ⟨⟨hD, hray, ?_⟩, hprod⟩
    have hval := vrv_eq_ratVal_one hprod
    rwa [map_mul, monomial_residue_value P hz, one_mul, monomial_value] at hval
  · rintro ⟨⟨hD, hray, -⟩, hprod⟩
    exact ⟨hD, fun l => Units.ne_zero (P.coord l x), hray, hprod⟩

/-! ## Evaluation of the chart volumes -/

private theorem monomial_zero {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G) :
    monomial x 0 = 1 := by
  simp [monomial]

private theorem monomial_neg {G : Type*} [CommGroup G] {N : ℕ} (x : Fin N → G)
    (a : Fin N → ℤ) : monomial x (-a) = (monomial x a)⁻¹ := by
  simp [monomial, zpow_neg, Finset.prod_inv_distrib]

private theorem ratVal_zero : ratVal 0 = 1 := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_qpow, zero_smul,
    DiamondIntegral.Section8.GammaCells.ι_one]

private theorem ratVal_zpow (q : ℚ) (c : ℤ) : ratVal q ^ c = ratVal (c * q) := by
  apply DiamondIntegral.Section8.GammaCells.ι_injective
  rw [DiamondIntegral.Section8.GammaCells.ι_zpow, DiamondIntegral.Section8.GammaCells.ι_qpow,
    DiamondIntegral.Section8.GammaCells.ι_qpow, mul_smul, Int.cast_smul_eq_zsmul]

private theorem ratVal_neg (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  simpa using (ratVal_zpow q (-1)).symm

private theorem isRationalPolyhedralSet_univ {k : ℕ} :
    IsRationalPolyhedralSet (Set.univ : Set (Fin k → GammaU)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun _ => true, by simp⟩

private theorem isRationalPolyhedralSet_ratHalfspace {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet (ratHalfspace a q) := by
  refine ⟨1, fun _ => a, fun _ => q, fun b => b 0, ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_compl {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRationalPolyhedralSet D) : IsRationalPolyhedralSet Dᶜ := by
  obtain ⟨N, a, q, β, rfl⟩ := hD
  refine ⟨N, a, q, fun b => !(β b), ?_⟩
  ext s
  simp

private theorem isRationalPolyhedralSet_inter {k : ℕ} {D₁ D₂ : Set (Fin k → GammaU)}
    (h₁ : IsRationalPolyhedralSet D₁) (h₂ : IsRationalPolyhedralSet D₂) :
    IsRationalPolyhedralSet (D₁ ∩ D₂) := by
  obtain ⟨N, a, q, β, rfl⟩ := h₁
  obtain ⟨M, a', q', β', rfl⟩ := h₂
  refine ⟨N + M, Fin.append a a', Fin.append q q',
    fun b => β (b ∘ Fin.castAdd M) && β' (b ∘ Fin.natAdd N), ?_⟩
  ext s
  simp [Function.comp_def]

private theorem isRationalPolyhedralSet_biInter {k : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin k → GammaU)) (hF : ∀ i ∈ s, IsRationalPolyhedralSet (F i)) :
    IsRationalPolyhedralSet (⋂ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ] using
      isRationalPolyhedralSet_univ
  | insert i s hi ih =>
    rw [Finset.set_biInter_insert]
    exact isRationalPolyhedralSet_inter (hF i (Finset.mem_insert_self i s))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

private theorem isRationalPolyhedralSet_monomial_eq {k : ℕ} (a : Fin k → ℤ) (q : ℚ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | monomial s a = ratVal q} := by
  have hset : {s : Fin k → GammaU | monomial s a = ratVal q} =
      ratHalfspace a q ∩ ratHalfspace (-a) (-q) := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, ratHalfspace, monomial_neg, ratVal_neg,
      inv_le_inv_iff, le_antisymm_iff]
  rw [hset]
  exact isRationalPolyhedralSet_inter
    (isRationalPolyhedralSet_ratHalfspace a q) (isRationalPolyhedralSet_ratHalfspace (-a) (-q))

private theorem isRationalPolyhedralSet_one_lt_monomial {k : ℕ} (a : Fin k → ℤ) :
    IsRationalPolyhedralSet {s : Fin k → GammaU | 1 < monomial s a} := by
  have hset : {s : Fin k → GammaU | 1 < monomial s a} = (ratHalfspace a 0)ᶜ := by
    ext s
    simp [ratHalfspace, ratVal_zero]
  rw [hset]
  exact isRationalPolyhedralSet_compl (isRationalPolyhedralSet_ratHalfspace a 0)

private theorem isRationalPolyhedralSet_of_relOpenRatCone {k : ℕ} {D : Set (Fin k → GammaU)}
    (hD : IsRelOpenRatCone D) : IsRationalPolyhedralSet D := by
  obtain ⟨-, EqSet, IneqSet, rfl⟩ := hD
  have hset :
      {s : Fin k → GammaU | (∀ a ∈ EqSet, monomial s a = 1) ∧ ∀ c ∈ IneqSet, 1 < monomial s c} =
        (⋂ a ∈ EqSet, {s : Fin k → GammaU | monomial s a = ratVal 0}) ∩
          (⋂ c ∈ IneqSet, {s : Fin k → GammaU | 1 < monomial s c}) := by
    ext s
    simp [ratVal_zero]
  rw [hset]
  exact isRationalPolyhedralSet_inter
    (isRationalPolyhedralSet_biInter EqSet _ fun a _ => isRationalPolyhedralSet_monomial_eq a 0)
    (isRationalPolyhedralSet_biInter IneqSet _ fun c _ => isRationalPolyhedralSet_one_lt_monomial c)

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

private theorem isRationalPolyhedralSet_coneRaySlice {k : ℕ}
    {D : Set (Fin k → GammaU)} (hD : IsRelOpenRatCone D)
    (a b e : Fin k → ℤ) (s : ℚ) :
    IsRationalPolyhedralSet (coneRaySlice D a b e s) := by
  let c := (s.den : ℤ) • b - (s.num.natAbs : ℤ) • a
  have hslice : coneRaySlice D a b e s =
      D ∩ ({γ | monomial γ c = ratVal 0} ∩ {γ | monomial γ e = ratVal 1}) := by
    ext γ
    simp only [coneRaySlice, Set.mem_ofPred_eq, Set.mem_inter_iff, c, sub_eq_add_neg,
      monomial_add, monomial_neg, monomial_smul, zpow_natCast, ratVal_zero, mul_inv_eq_one]
  rw [hslice]
  exact isRationalPolyhedralSet_inter (isRationalPolyhedralSet_of_relOpenRatCone hD)
    (isRationalPolyhedralSet_inter (isRationalPolyhedralSet_monomial_eq c 0)
      (isRationalPolyhedralSet_monomial_eq e 1))

private def coneChartPrepared (P : ConeChart 2) (i j : ℕ) (s : ℚ)
    (hne : (coneRaySlice P.D (P.a 0) (P.a 1) (i • P.a 0 + j • P.a 1) s).Nonempty) :
    PreparedPiece where
  m := P.m
  k := P.k
  Z := P.Z
  Z_subset := P.Z_subset
  E := coneRaySlice P.D (P.a 0) (P.a 1) (i • P.a 0 + j • P.a 1) s
  E_nonempty := hne
  E_poly := isRationalPolyhedralSet_coneRaySlice P.D_cone _ _ _ s
  J := 1
  h := fun _ => gammaGroundRVUnitRectangularMonomialMap P.Z
    (fun _ : Fin 1 => i • P.α 0 + j • P.α 1)
  h_residue := fun _ z => monomial_residue_value P z.property _
  a := fun _ => i • P.a 0 + j • P.a 1
  a_const := fun _ _ hγ _ hδ => hγ.2.2.trans hδ.2.2.symm

private theorem coneChart_slice_evaluation (P : ConeChart 2) (i j : ℕ) :
    ∃ κ : KMuHatVar, ∀ (s : ℚ)
      (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k))),
      V.carrier = {x | P.zPart x ∈ P.Z.carrier ∧
        P.uPart x ∈ sharp (coneRaySlice P.D (P.a 0) (P.a 1) (i • P.a 0 + j • P.a 1) s) ∧
        (monomial (P.zPart x) (i • P.α 0 + j • P.α 1) *
          monomial (P.uPart x) (i • P.a 0 + j • P.a 1)).val = rvScalarT 1} →
      ∀ {d : ℕ} (X : RVObjectOver S_base d), GammaGroundBijection X.domain V →
        ThetaEquiv (Eb S_context (rvModPClass X)) =
          (chiOf S_base (coneRaySlice P.D (P.a 0) (P.a 1) (i • P.a 0 + j • P.a 1) s) : KMuHatVar) * κ := by
  let a := i • P.a 0 + j • P.a 1
  let E := coneRaySlice P.D (P.a 0) (P.a 1) a
  have hempty (s : ℚ) (he : ¬ (E s).Nonempty)
      (V : GammaGroundDefSet ambient.hc S_base (rawRVUnitSpace (M := 𝕌) (P.m + P.k)))
      (hV : V.carrier = {x | P.zPart x ∈ P.Z.carrier ∧ P.uPart x ∈ sharp (E s) ∧
        (monomial (P.zPart x) (i • P.α 0 + j • P.α 1) * monomial (P.uPart x) a).val = rvScalarT 1})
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
    let Q₀ := coneChartPrepared P i j s₀ hs₀
    obtain ⟨K, hr, hw, hdom⟩ := corollary_4_3_exists Q₀ rfl e
    refine ⟨DiamondIntegral.Section8.Truncation.dcClass K * torusVar ^ (P.k - 1), ?_⟩
    intro s V hV d X eX
    by_cases hs : (E s).Nonempty
    · let Q := coneChartPrepared P i j s hs
      have hVQ : V.carrier =
          {x | x ∈ Q.carrier ∧ (Q.H ⟨0, Nat.zero_lt_one⟩ x).val = rvScalarT 1} := by
        rw [hV]
        ext x
        constructor
        · rintro ⟨hz, hu, hEq⟩
          refine ⟨⟨hz, hu⟩, ?_⟩
          change (if hz : P.zPart x ∈ P.Z.carrier then
            monomial (P.zPart x) (i • P.α 0 + j • P.α 1) * monomial (P.uPart x) a
            else 1).val = rvScalarT 1
          rw [dite_eq_left hz]
          exact hEq
        · rintro ⟨⟨hz, hu⟩, hEq⟩
          refine ⟨hz, hu, ?_⟩
          change (if hz : P.zPart x ∈ P.Z.carrier then
            monomial (P.zPart x) (i • P.α 0 + j • P.α 1) * monomial (P.uPart x) a
            else 1).val = rvScalarT 1 at hEq
          change P.zPart x ∈ P.Z.carrier at hz
          rwa [dite_eq_left hz] at hEq
      have hval : ∀ γ ∈ Q.E, monomial γ (Q.a ⟨0, Nat.zero_lt_one⟩) = ratVal 1 :=
        fun _ hγ => hγ.2.2
      -- Both pieces use the same residue monomial and factor e of the value exponent.
      have hEval := corollary_4_3 Q rfl hval e a₀ ha ha₀ 1 one_ne_zero V hVQ X eX K hr hw hdom
      rw [mul_assoc] at hEval
      exact hEval
    · exact hempty s hs V hV X eX _
  · refine ⟨0, fun s V hV _ X eX => ?_⟩
    exact hempty s (fun hs => hsome ⟨s, hs⟩) V hV X eX _

/-- **The chart formula for the monomial slice functions.** There are finitely many relatively open
rational cones `D_ν ⊆ Γ^{k_ν}` and integral vectors `a_ν, b_ν ∈ ℤ^{k_ν}` (the values of `v(G)` and
`v(F)` on the charts) such that, for every `(i, j) ∈ ℕ² ∖ {(0, 0)}`, there are classes
`κ_ν ∈ K^μ̂ Var_ℂ`, not depending on `s`, with
`𝒜^{(i, j)}(s) = ∑_ν χ_b{γ ∈ D_ν : b_ν · γ = s (a_ν · γ), (i a_ν + j b_ν) · γ = 1} κ_ν`
for every `s ∈ ℚ⁺`. -/
theorem sliceMono_chart_formula :
    ∃ (N : ℕ) (k : Fin N → ℕ) (D : ∀ ν, Set (Fin (k ν) → GammaU)) (a b : ∀ ν, Fin (k ν) → ℤ),
      (∀ ν, IsRelOpenRatCone (D ν)) ∧
      ∀ i j : ℕ, (i, j) ≠ (0, 0) → ∃ κ : Fin N → KMuHatVar, ∀ s : ℚ, 0 < s →
        sliceMono A G F i j s =
          ∑ ν, (chiOf S_base (coneRaySlice (D ν) (a ν) (b ν) (i • a ν + j • b ν) s) : KMuHatVar) *
            κ ν := by
  obtain ⟨N, P, -, -, hvol⟩ :=
    coneCharts_volume_realized (nonzeroDomain A G F) (nonzeroLeadingTerms A G F)
      (nonzeroLeadingTerms_ne_zero A G F)
  refine ⟨N, fun ν => (P ν).k, fun ν => (P ν).D, fun ν => (P ν).a 0,
    fun ν => (P ν).a 1, fun ν => (P ν).D_cone, ?_⟩
  intro i j _
  choose κ hκ using fun ν => coneChart_slice_evaluation (P ν) i j
  refine ⟨κ, fun s _ => ?_⟩
  obtain ⟨V, _, X, hbij, hV, hsum⟩ :=
    hvol (sliceTarget i j s) (sliceDomain A G F i j s) (sliceDomain_preimage A G F i j s)
  change VolObj (vfSetObject (sliceDomain A G F i j s)) = _
  rw [hsum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  exact hκ ν s (V ν)
    ((hV ν).trans (coneChart_slice_carrier_eq (P ν) i j s _ (mem_sliceTarget i j s)))
    (X ν) (hbij ν).some

end NewtonTree.Section2
