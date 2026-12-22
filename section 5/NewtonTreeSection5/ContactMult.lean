import NewtonTreeSection5.RadialMult
import NewtonTreeSection5.RadialOne
import NewtonTreeSection5.Products
import NewtonTreeSection5.Presentations
import NewtonTreeSection5.LeadingTerms

/-! # Section 5: Theorem 5.2 (b)

For a pair `(A, G, F)`, a slope `q = p/r ∈ ℚ⁺`, `P = P'^μ P''` with `μ ≥ 1`, nonzero `P'`, `P''`,
`P'(0, 0) = 0`, a simple root `c` of `Q_{P'}` with `Q_{P''}(c) ≠ 0`, and a uniform exact presentation of
the pair on `Ω_{q,c}`:

* **Theorem 5.2 (b)** (`theorem_5_2_b`): `𝒮_{P(G, F)}([A ∩ {GF ≠ 0, v(U − c) > 0}]) =
  −D^{A,μ}_q(c; P'')`;
* for `μ = 1` and `P'' = 1` this is Theorem 3.2 (d) (`theorem_5_2_b_simple`). -/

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

open SpecialTransformations.DefinableGeometry (DefSet Map Space)
open DiamondIntegral.Section5

private abbrev groundUniv (Q : Space LRV 𝕌) := GammaGroundDefSet.univ ambient.hc S_base Q

private abbrev realMap (Q R : Space LRV 𝕌) :=
  Map (DefSet.univ Q S_base.real) (DefSet.univ R S_base.real)

private theorem complexSubset : C_base.real ⊆ S_base.real :=
  DiamondIntegral.Section8.Remark815.CC_sub_real ambient

private abbrev overGround {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc C_base Q) :=
  D.monoBase complexSubset (Set.empty_subset _)

private def globalMap {Q R : Space LRV 𝕌} (h : realMap Q R) :
    GammaGroundMap (groundUniv Q) (groundUniv R) :=
  GammaGroundMap.ofGlobal _ _ h (fun _ => Set.mem_univ _)

private def appendVF {Q : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc S_base Q}
    {a b : ℕ} (F : GammaGroundMap D (groundUniv (rawVFSpace a)))
    (G : GammaGroundMap D (groundUniv (rawVFSpace b))) :
    GammaGroundMap D (groundUniv (rawVFSpace (a + b))) :=
  (GammaGroundMap.ofGlobal _ _ (vfAppendMap S_base.real a b) (fun _ => Set.mem_univ _)).comp
    (F.pair G)

private def extendComplexMap {Q R : Space LRV 𝕌}
    {D : GammaGroundDefSet ambient.hc C_base Q}
    {E : GammaGroundDefSet ambient.hc C_base R}
    (f : GammaGroundMap D E) :
    GammaGroundMap (overGround D) (groundUniv R) :=
  (f.monoBase complexSubset (Set.empty_subset _)).toUniv

private def leadingMap {Q : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc S_base Q}
    {k : ℕ} (f : GammaGroundMap D (groundUniv (rawVFSpace k))) :
    GammaGroundMap D (groundUniv (rawRVSpace k)) :=
  (globalMap (universalTupleRVMap S_base.real k)).comp f

local notation "rvTuple" => DiamondIntegral.Section2.tupleRV 𝕌

private abbrev exactCoords (x : A) : Fin 2 → VFU := ![(G x).val 0, (F x).val 0]

private theorem tupleRV_append {α β : ℕ} (ab : Fin α → VFU) (y : Fin β → VFU) :
    rvTuple (Fin.append ab y) = Fin.append (rvTuple ab) (rvTuple y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_left]
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_right]

private theorem omega_of_radial_iff (hpair : IsPair A G F) (q : ℚ) (c : ℂ) (x : A) :
    x.val ∈ (radialDomain A G F q c).carrier ↔ rvTuple (exactCoords A G F x) ∈ omegaSet q c := by
  let a := (G x).val 0
  let b := (F x).val 0
  let rv := RVOperations.rvHom (M := 𝕌)
  have he (ha : a ≠ 0) :
      rvU ((ratioMap A G F q x).val 0) = rvU (cVF c) ↔
        rv b ^ q.den = rv (cVF c) * rv a ^ q.num.natAbs := by
    change rv (b ^ q.den * (a ^ q.num.natAbs)⁻¹) = rv (cVF c) ↔ _
    rw [map_mul, map_pow, map_inv₀, map_pow, ← div_eq_mul_inv]
    exact (div_eq_iff (pow_ne_zero _ (show rv a ≠ 0 from (RVOperations.rv_ne_zero a).mpr ha))).trans
      (by rw [mul_comm (rv (cVF c))])
  constructor
  · rintro ⟨x', h, ha, hb, hr⟩
    have hx : x' = x := Subtype.ext h
    subst x'
    refine ⟨fun i => ?_, (he ha).mp hr⟩
    fin_cases i
    · exact ⟨(RVOperations.rv_ne_zero a).mpr ha, hpair.1 x⟩
    · exact ⟨(RVOperations.rv_ne_zero b).mpr hb, hpair.2 x⟩
  · intro h
    have ha : a ≠ 0 := (RVOperations.rv_ne_zero a).mp (h.1 0).1
    have hb : b ≠ 0 := (RVOperations.rv_ne_zero b).mp (h.1 1).1
    exact ⟨x, rfl, ha, hb, (he ha).mpr h.2⟩

private theorem contact_iff_radial (q : ℚ) {c : ℂ} (hc : c ≠ 0) (x : A) :
    x.val ∈ (contactSet A G F q c).carrier ↔ x.val ∈ (radialDomain A G F q c).carrier := by
  rw [mem_contactSet_iff A G F q hc x]
  have hc0 : cVF c ≠ 0 := (map_ne_zero (ambientComplexFieldHom ambient.e)).mpr hc
  have he : rvU ((ratioMap A G F q x).val 0) = rvU (cVF c) ↔
      1 < Values.vfValueHom ((ratioMap A G F q x).val 0 - cVF c) := by
    rw [DiamondIntegral.Section6.rv_eq_iff_value_close hc0]
    change Values.vfValueHom (cVF c) < Values.vfValueHom _ ↔ _
    rw [DiamondIntegral.Section8.Milnor.complex_value ambient c hc]
  constructor
  · rintro ⟨ha, hb, hr⟩
    exact ⟨x, rfl, ha, hb, he.mpr hr⟩
  · rintro ⟨x', hx, ha, hb, hr⟩
    have e : x' = x := Subtype.ext hx
    subst x'
    exact ⟨ha, hb, he.mp hr⟩

/-- The Milnor slice of the contact set, over the base containing the parameter `t`. -/
private def contactMilnorSlice
    (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) (c : ℂ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 (contactSet A G F q c)))
    ((vfMapToS (mapCToS0 (compMap P G F))).restrict (contactSet_subset A G F q c))

private theorem mem_contactMilnorSlice (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) (c : ℂ)
    (x : A) :
    x.val ∈ (contactMilnorSlice A G F P q c).carrier ↔
      x.val ∈ (contactSet A G F q c).carrier ∧ rvU (cEval P (exactCoords A G F x)) = rvU tElem := by
  change (∃ d : contactSet A G F q c, d.val = x.val ∧
    rvU (cEval P (exactCoords A G F ⟨d.val, contactSet_subset A G F q c d.property⟩)) =
      rvU tElem) ↔ _
  constructor
  · rintro ⟨d, hd, hr⟩
    have he : (⟨d.val, contactSet_subset A G F q c d.property⟩ : A) = x := Subtype.ext hd
    exact ⟨hd ▸ d.property, he ▸ hr⟩
  · rintro ⟨hx, hr⟩
    exact ⟨⟨x.val, hx⟩, rfl, hr⟩

private theorem contactMilnorSlice_subset (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) (c : ℂ) :
    (contactMilnorSlice A G F P q c).carrier ⊆ A.carrier := by
  rintro _ ⟨d, rfl, _⟩
  exact contactSet_subset A G F q c d.property

/-- The Milnor slice of the auxiliary function on the indicated radial values. -/
private def hatMilnorSlice (q : ℚ) (c : ℂ) (μ : ℕ) (P : MvPolynomial (Fin 2) ℂ)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (n + 1) 0) :=
  let B := setCToS0 (hatDomain A G F q c)
  let φ := mapCToS0 (powMap (hatG A G F q c) q.num.natAbs)
  milnorSlice (mixedToS (valueRestrict B φ I hI))
    ((vfMapToS (mapCToS0 (hatMap A G F q c μ P))).restrict (valueRestrict_subset B φ I hI))

private theorem mem_hatMilnorSlice (q : ℚ) (c : ℂ) (μ : ℕ) (P : MvPolynomial (Fin 2) ℂ)
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I)
    (w : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
    w ∈ (hatMilnorSlice A G F q c μ P I hI).carrier ↔
      ∃ v : hatDomain A G F q c, v.val = w ∧
        (∃ s ∈ I, (s 0).val =
          Values.vfValueHom ((G (hatBase A G F q c v)).val 0 ^ q.num.natAbs)) ∧
        rvU ((hatMap A G F q c μ P v).val 0) = rvU tElem := by
  let B := setCToS0 (hatDomain A G F q c)
  let φ := mapCToS0 (powMap (hatG A G F q c) q.num.natAbs)
  let R := valueRestrict B φ I hI
  let toHat (u : mixedToS R) : hatDomain A G F q c :=
    ⟨u.val, valueRestrict_subset B φ I hI u.property⟩
  change (∃ u : mixedToS R, u.val = w ∧ rvU ((hatMap A G F q c μ P (toHat u)).val 0) =
    rvU tElem) ↔ _
  constructor
  · rintro ⟨u, rfl, hr⟩
    obtain ⟨v, hv, hs⟩ := u.property
    have he : toHat u = v := Subtype.ext hv.symm
    exact ⟨v, hv, hs, he ▸ hr⟩
  · rintro ⟨v, rfl, hs, hr⟩
    exact ⟨⟨v.val, ⟨v, rfl, hs⟩⟩, rfl, hr⟩

/-! ## The radial interval -/

private def contactInterval (p r mq : ℕ) : Set (Fin 1 → GammaU) :=
  {s | 1 < s 0 ∧ s 0 < ratVal (((p * r : ℕ) : ℚ) / (mq : ℚ))}

private theorem slopeNumerator_ne_zero {q : ℚ} (hq : 0 < q) : q.num.natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne'

private def finiteValue (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp
    ((Values.vrv_eq_infinity_iff _).mp h))⟩

private theorem finiteValue_pow (x : VFU) (hx : x ≠ 0) (k : ℕ) :
    (finiteValue x hx ^ k).val = Values.vfValueHom (x ^ k) :=
  (map_pow Values.gammaValHom (finiteValue x hx) k).trans (map_pow Values.vfValueHom x k).symm

private theorem slopeWeight_pos_of_ne_zero {q : ℚ} (hq : 0 < q) {m : Fin 2 →₀ ℕ}
    (hm : m ≠ 0) : 0 < slopeWeight q m := by
  have hp : q.num.natAbs ≠ 0 := (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne').ne'
  apply Nat.pos_of_ne_zero
  intro hw
  simp only [slopeWeight, Nat.add_eq_zero_iff, mul_eq_zero, q.den_nz, hp, false_or] at hw
  apply hm
  ext i
  fin_cases i
  · exact hw.1
  · exact hw.2

private theorem newtonFace_eq_singleton_zero {R : MvPolynomial (Fin 2) ℂ}
    (hR : MvPolynomial.constantCoeff R ≠ 0) {q : ℚ} (hq : 0 < q) :
    newtonFace R q = {0} := by
  have hmem : 0 ∈ R.support := MvPolynomial.mem_support_iff.mpr hR
  ext m
  rw [Finset.mem_singleton]
  constructor
  · intro hm
    have hw := slopeWeight_le_of_mem_newtonFace R hm hmem
    simp only [slopeWeight, Finsupp.zero_apply, mul_zero, add_zero] at hw
    by_contra hne
    exact (not_lt_of_ge hw) (slopeWeight_pos_of_ne_zero hq hne)
  · rintro rfl
    exact Finset.mem_filter.mpr ⟨hmem, fun n _ => by simp [slopeWeight]⟩

open DiamondIntegral.Section8.GammaCells in
private theorem ratVal_neg (b : ℚ) : ratVal (-b) = (ratVal b)⁻¹ := by
  apply ι_injective
  rw [ι_qpow, ι_inv, ι_qpow]
  exact neg_smul b (ι tVal)

private theorem contactInterval_poly (p r mq : ℕ) :
    IsRationalPolyhedralSet (contactInterval p r mq) := by
  refine ⟨2, ![![1], ![-1] ], ![0, -(((p * r : ℕ) : ℚ) / (mq : ℚ))],
    fun t => !(t 0) && !(t 1), ?_⟩
  ext s
  simp only [contactInterval, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg_one, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, ratVal_neg, inv_le_inv_iff, not_le,
    DiamondIntegral.Section8.Hm.qpow_zero' ambient]

open DiamondIntegral.Section4 in
private theorem contactInterval_chi (p r mq : ℕ) (hp : 0 < p) (hr : 0 < r) (hmq : 0 < mq) :
    chiOf S_base (contactInterval p r mq) = -1 := by
  let b : ℚ := ((p * r : ℕ) : ℚ) / (mq : ℚ)
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hp hr)) (Nat.cast_pos.mpr hmq)
  have hconst (a : ℚ) : GammaDefinableClosureAtBase S_base (ratVal a) :=
    (ratVal_definable_S a).mono subset_rfl (Set.empty_subset _)
  have h0 := GammaDefinableMaps.constant_definable (n := 1) S_base (ratVal 0) (hconst 0)
  have hb' := GammaDefinableMaps.constant_definable (n := 1) S_base (ratVal b) (hconst b)
  have hp' := GammaDefinableMaps.projection_definable S_base (0 : Fin 1)
  have hdef : GammaOrderLogic.GammaDefinable S_base
      {s : Fin 1 → GammaU | ratVal 0 < s 0 ∧ s 0 < ratVal b} :=
    GammaRelationLogic.inter_definable_base S_base _ _
      (GammaMapOrder.lt_maps_definable S_base _ _ h0 hp')
      (GammaMapOrder.lt_maps_definable S_base _ _ hp' hb')
  change chiOf S_base {s : Fin 1 → GammaU | 1 < s 0 ∧ s 0 < ratVal b} = -1
  rw [← DiamondIntegral.Section8.Hm.qpow_zero' ambient, chiOf_S _ hdef]
  exact eq_2_2_open_interval S_context (ratVal 0) (ratVal b)
    ((DiamondIntegral.Section8.Hm.qpow_lt_iff ambient).mpr hb) hdef

open DiamondIntegral.Section8.GammaCells in
private theorem ratVal_pow (q : ℚ) (k : ℕ) : ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem contact_radial_values_iff {q : ℚ} (hq : 0 < q)
    (m : Fin 2 →₀ ℕ) (hL : 0 < slopeWeight q m) {a b : VFU} (ha : a ≠ 0) (hb : b ≠ 0)
    (hapos : 1 < Values.vfValueHom a)
    (hrel : finiteValue b hb ^ q.den = finiteValue a ha ^ q.num.natAbs) :
    (∃ s ∈ contactInterval q.num.natAbs q.den (slopeWeight q m),
        (s 0).val = Values.vfValueHom (a ^ q.num.natAbs)) ↔
      Values.vfValueHom (a ^ m 0 * b ^ m 1) < tVal.val := by
  let α := finiteValue a ha
  let β := finiteValue b hb
  let i := m 0
  let j := m 1
  let p := q.num.natAbs
  let r := q.den
  let mq := slopeWeight q m
  have hp : p ≠ 0 := slopeNumerator_ne_zero hq
  have hr : r ≠ 0 := q.den_nz
  have hmq : mq ≠ 0 := hL.ne'
  let valB : ℚ := ((p * r : ℕ) : ℚ) / (mq : ℚ)
  have hval : (∃ s ∈ contactInterval p r mq, (s 0).val = Values.vfValueHom (a ^ p)) ↔
      α ^ p < ratVal valB := by
    constructor
    · rintro ⟨s, hs, he⟩
      have hs0 : s 0 = α ^ p := Subtype.ext (he.trans (finiteValue_pow a ha p).symm)
      exact hs0 ▸ hs.2
    · intro h
      have hp1 : 1 < α ^ p := by
        simpa only [one_pow] using
          (pow_left_strictMono (M := GammaU) hp) (show (1 : GammaU) < α from hapos)
      exact ⟨fun _ => α ^ p, ⟨hp1, h⟩, finiteValue_pow a ha p⟩
  have he : ratVal valB ^ mq = tVal ^ (p * r) := by
    rw [← ratVal_one, ratVal_pow, ratVal_pow]
    congr 1
    have hmq' : (mq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmq
    dsimp only [valB]
    field_simp
  have hmon_val : (α ^ i * β ^ j).val = Values.vfValueHom (a ^ i * b ^ j) := by
    rw [Values.gamma_val_mul, finiteValue_pow, finiteValue_pow, map_mul]
  have hmon_pow : (α ^ i * β ^ j) ^ r = α ^ mq := by
    calc (α ^ i * β ^ j) ^ r
        = (α ^ i) ^ r * (β ^ j) ^ r := mul_pow _ _ _
      _ = α ^ (r * i) * (β ^ r) ^ j := by rw [← pow_mul, mul_comm i r, pow_right_comm]
      _ = α ^ (r * i) * (α ^ p) ^ j := by rw [hrel]
      _ = α ^ (r * i + p * j) := by rw [← pow_mul, ← pow_add]
      _ = α ^ mq := rfl
  rw [hval, ← hmon_val]
  change (α ^ p < ratVal valB) ↔ α ^ i * β ^ j < tVal
  calc
    (α ^ p < ratVal valB) ↔ (α ^ p) ^ mq < (ratVal valB) ^ mq :=
      (pow_left_strictMono (M := GammaU) hmq).lt_iff_lt.symm
    _ ↔ (α ^ mq) ^ p < (tVal ^ r) ^ p := by
      rw [he, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm p mq, Nat.mul_comm r p]
    _ ↔ α ^ mq < tVal ^ r :=
      (pow_left_strictMono (M := GammaU) hp).lt_iff_lt
    _ ↔ (α ^ i * β ^ j) ^ r < tVal ^ r := by rw [hmon_pow]
    _ ↔ α ^ i * β ^ j < tVal :=
      (pow_left_strictMono (M := GammaU) hr).lt_iff_lt

private theorem contactWeight_pos {q : ℚ} (hq : 0 < q) {μ : ℕ} (hμ : 1 ≤ μ)
    {P' : MvPolynomial (Fin 2) ℂ} (hP' : P' ≠ 0) (h0 : MvPolynomial.constantCoeff P' = 0)
    (P'' : MvPolynomial (Fin 2) ℂ) :
    0 < slopeWeight q (μ • faceBase P' q + faceBase P'' q) := by
  apply slopeWeight_pos_of_ne_zero hq
  intro hm
  apply definition_5_1_base_ne_zero hP' h0 q
  ext i
  have hi := congrArg (fun s : Fin 2 →₀ ℕ => s i) hm
  simp only [Finsupp.add_apply, Finsupp.nsmul_apply, Nat.nsmul_eq_mul, Finsupp.zero_apply,
    Nat.add_eq_zero_iff, Nat.mul_eq_zero] at hi
  exact hi.1.resolve_left (by omega)

/-! ## Finite fibers in the leading-term coordinates -/

private abbrev cancelVal : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem cancel_hensel_near_one {r : ℕ} (hr : r ≠ 0) {d : VFU}
    (hd : cancelVal (d - 1) < 1) :
    ∃! y : VFU, cancelVal (y - 1) < 1 ∧ y ^ r = d := by
  let v := cancelVal
  let R := v.valuationSubring
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing R := SpecialTransformations.Section7.valuationRing_henselian v
  have hle (x : VFU) (hx : v (x - 1) < 1) : x ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    calc
      v x = v ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (v (x - 1)) (v 1) := v.map_add _ _
      _ ≤ 1 := max_le hx.le (le_of_eq (map_one v))
  let dR : R := ⟨d, hle d hd⟩
  let pol : Polynomial R := Polynomial.X ^ r - Polynomial.C dR
  have hm : pol.Monic := Polynomial.monic_X_pow_sub_C dR hr
  have hev (y : R) : pol.eval y = y ^ r - dR := by simp [pol]
  have hc0 : pol.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff VFU v).mpr
    rw [hev, one_pow]
    change v (1 - d) < 1
    rw [show (1 - d) = -(d - 1) by ring, Valuation.map_neg]
    exact hd
  have hunit : IsUnit (pol.derivative.eval 1) := by
    simp only [pol, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
      one_pow, mul_one]
    let i : ℂ →+* R :=
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).codRestrict R
        complex_mem_valuationSubring
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr : (r : ℂ) ≠ 0)).map i
  obtain ⟨b, hb, hbclose⟩ := HenselianLocalRing.is_henselian pol hm (1 : R) hc0 hunit
  have hbpow : b ^ r = dR := sub_eq_zero.mp ((hev b).symm.trans hb)
  refine ⟨b.val, ⟨(Valuation.mem_maximalIdeal_iff VFU v).mp hbclose, congrArg Subtype.val hbpow⟩, ?_⟩
  intro y hy
  let yR : R := ⟨y, hle y hy.1⟩
  have hyroot : pol.eval yR = 0 := by
    rw [hev, sub_eq_zero]
    exact Subtype.val_injective hy.2
  have hyclose : yR - 1 ∈ IsLocalRing.maximalIdeal R :=
    (Valuation.mem_maximalIdeal_iff VFU v).mpr hy.1
  exact congrArg Subtype.val (DiamondIntegral.Section2.hensel_root_unique
    pol 1 yR b hyroot hb hyclose hbclose hunit)

private theorem cancel_root_of_rv_pow {r : ℕ} (hr : r ≠ 0) {w : RV0U}
    (hw : w ≠ 0) {d : VFU} (hd : rvU d = w ^ r) :
    ∃! b : VFU, rvU b = w ∧ b ^ r = d := by
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ cancelVal (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers cancelVal Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one cancelVal x
  obtain ⟨b₀, hb₀⟩ := DiamondIntegral.Section2.rv_surjective w
  have hb₀' : ν b₀ = w := hb₀
  have hb₀nz : b₀ ≠ 0 := by
    intro hz
    apply hw
    rw [← hb₀', hz, map_zero]
  have hR : ν (d / b₀ ^ r) = ν 1 := by
    rw [map_div₀, map_pow, hb₀', show ν d = w ^ r from hd, map_one, div_self (pow_ne_zero _ hw)]
  obtain ⟨y, hy, hunique⟩ := cancel_hensel_near_one hr ((hRV _).mp hR)
  have hyr : ν y = ν 1 := (hRV _).mpr hy.1
  refine ⟨b₀ * y, ⟨?_, ?_⟩, ?_⟩
  · change ν (b₀ * y) = w
    rw [map_mul, hb₀', hyr, map_one, mul_one]
  · rw [mul_pow, hy.2, mul_div_cancel₀ _ (pow_ne_zero _ hb₀nz)]
  · intro b hb
    have hbrv : ν (b / b₀) = ν 1 := by
      rw [map_div₀, (show ν b = w from hb.1), hb₀', map_one, div_self hw]
    have hby := hunique (b / b₀) ⟨(hRV _).mp hbrv, by rw [div_pow, hb.2]⟩
    rw [← hby, mul_div_cancel₀ _ hb₀nz]

private theorem cancel_rv_pow_finite {r : ℕ} (hr : r ≠ 0) (v : RV0U) :
    {w : RV0U | w ^ r = v}.Finite := by
  obtain ⟨d, hd⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) v
  let roots : Finset VFU := Polynomial.nthRootsFinset r d
  refine ((roots.finite_toSet.image rvU).insert 0).subset ?_
  intro w hw
  by_cases hw0 : w = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hw0)
  · obtain ⟨b, ⟨hb, hpow⟩, _⟩ := cancel_root_of_rv_pow hr hw0 (hd.trans hw.symm)
    exact Set.mem_insert_iff.mpr (Or.inr ⟨b, (Polynomial.mem_nthRootsFinset
      (Nat.pos_of_ne_zero hr) d).mpr hpow, hb⟩)

/-! ## The common RV labels -/

private theorem rvTriple_definable {p : (Fin 3 → 𝕌) → Prop}
    (hp : S_base.real.Definable LRV {z | p z}) :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 3)
      {uw | p (rvValues uw)} := by
  apply GammaGroundDefinable.of_real
  let Q := rawRVSpace (M := 𝕌) 3
  change S_base.real.Definable LRV (Q.preimage {uw | p (rvValues uw)})
  convert (Q.definable_domain S_base.real).inter hp using 1
  ext z
  change (∃ hz : z ∈ Q.domain, p (rvValues (Q.decode ⟨z, hz⟩))) ↔ z ∈ Q.domain ∧ p z
  have hdecode (hz : z ∈ Q.domain) : rvValues (Q.decode ⟨z, hz⟩) = z :=
    rvValues_decode ⟨z, hz⟩
  constructor
  · rintro ⟨hz, h⟩
    rw [hdecode hz] at h
    exact ⟨hz, h⟩
  · rintro ⟨hz, h⟩
    exact ⟨hz, by rwa [hdecode hz]⟩

private def faceMonomialRV (m : Fin 2 →₀ ℕ) (s : Fin 3 → RV0U) : RV0U :=
  s 0 ^ m 0 * s 1 ^ m 1

/-- The shared labels recording the leading terms of the two coordinates and of the canceling factor. -/
private def contactLabels (q : ℚ) (c d : ℂ) (μ : ℕ) (m' m'' : Fin 2 →₀ ℕ) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 3) where
  carrier := {s | s ∘ Fin.castAdd 1 ∈ omegaSet q c ∧
    s 2 ^ μ * (rvU (cVF d) * faceMonomialRV m'' s) = rvU tElem ∧
    Values.vrv (faceMonomialRV m' s) < Values.vrv (s 2)}
  definable := by
    let e : Fin 3 → ℤ := ![(m'' 0 : ℤ), (m'' 1 : ℤ), (μ : ℤ)]
    let f : (Fin 3 → 𝕌) → 𝕌 := (rvIntegerMonomialTerm e).realize
    have hf : S_base.real.DefinableFun LRV f :=
      Set.DefinableFun.of_empty (rvIntegerMonomialTerm e).definableFun_realize
    let em : Fin 3 → ℤ := ![(m' 0 : ℤ), (m' 1 : ℤ), 0]
    let m : (Fin 3 → 𝕌) → 𝕌 := (rvIntegerMonomialTerm em).realize
    have hm : S_base.real.DefinableFun LRV m :=
      Set.DefinableFun.of_empty (rvIntegerMonomialTerm em).definableFun_realize
    have hconst (x : VFU) (hx : x.val ∈ S_base.real) :
        S_base.real.DefinableFun LRV (fun _ : Fin 3 → 𝕌 => (rvU x).val) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
        (show S_base.real.DefinableMap LRV (fun _ : Fin 3 → 𝕌 => ![x.val]) from by
          intro i
          fin_cases i
          exact LRV.definableFun_const _ hx)
    have hd := hconst (cVF d) (complexSubset (DiamondIntegral.Section8.Remark815.CC_complex ambient d))
    have ht := hconst tElem (DiamondIntegral.Section8.Milnor.tN_mem ambient)
    have hprod : S_base.real.DefinableFun LRV (fun z => iRVMul (f z) (rvU (cVF d)).val) :=
      (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMul)).comp
        (show S_base.real.DefinableMap LRV (fun z => ![f z, (rvU (cVF d)).val]) from by
          intro i
          fin_cases i
          · exact hf
          · exact hd)
    have hraw := (hprod.ofPred_eq ht).inter
      (rvRaw_le_definable (fun z : Fin 3 → 𝕌 => z 2) m (Set.DefinableFun.proj LRV) hm).compl
    have hcut : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 3)
        {s | s 2 ^ μ * (rvU (cVF d) * faceMonomialRV m'' s) = rvU tElem ∧
          Values.vrv (faceMonomialRV m' s) < Values.vrv (s 2)} := by
      refine (rvTriple_definable hraw).congr fun s => ?_
      have hfval : f (rvValues s) = (faceMonomialRV m'' s * s 2 ^ μ).val := by
        change (rvIntegerMonomialTerm e).realize (rvValues s) = _
        rw [rvIntegerMonomialTerm_realize, Fin.prod_univ_three]
        change (s 0 ^ (m'' 0 : ℤ) * s 1 ^ (m'' 1 : ℤ) * s 2 ^ (μ : ℤ)).val = _
        simp only [zpow_natCast, faceMonomialRV]
      have hmval : m (rvValues s) = (faceMonomialRV m' s).val := by
        change (rvIntegerMonomialTerm em).realize (rvValues s) = _
        rw [rvIntegerMonomialTerm_realize, Fin.prod_univ_three]
        change (s 0 ^ (m' 0 : ℤ) * s 1 ^ (m' 1 : ℤ) * s 2 ^ (0 : ℤ)).val = _
        simp only [zpow_natCast, zpow_zero, mul_one, faceMonomialRV]
      change (iRVMul (f (rvValues s)) (rvU (cVF d)).val = (rvU tElem).val ∧
        ¬ iLe (s 2).val (m (rvValues s))) ↔ _
      rw [hfval, hmval, ← RVOperations.mul_val, ← Subtype.ext_iff, ← Values.vrv_le_iff, not_le]
      rw [show (faceMonomialRV m'' s * s 2 ^ μ) * rvU (cVF d) =
        s 2 ^ μ * (rvU (cVF d) * faceMonomialRV m'' s) by ac_rfl]
      rfl
    exact ((overGround (omegaSetDef q c)).definable.preimage
      (rvSelectCoordinates (Fin.castAdd 1) (DefSet.univ (rawRVSpace 3) S_base.real))).inter hcut

private theorem contactLabels_nonzero {q : ℚ} {c d : ℂ} {μ : ℕ} (hμ : 1 ≤ μ)
    {m' m'' : Fin 2 →₀ ℕ} (s : contactLabels q c d μ m' m'') (i : Fin 3) : s.val i ≠ 0 := by
  fin_cases i
  · exact (s.property.1.1 0).1
  · exact (s.property.1.1 1).1
  · intro h
    change s.val 2 = 0 at h
    have hr := s.property.2.1
    rw [h, zero_pow (by omega : μ ≠ 0), zero_mul] at hr
    have ht : tElem = 0 := by
      by_contra hn
      exact ((RVOperations.rv_ne_zero tElem).mpr hn) hr.symm
    exact rv_t_ne_zero ((DiamondIntegral.Section2.rv_eq_zero_iff tElem).mpr ht)

private def contactProjection {q : ℚ} {c d : ℂ} {μ : ℕ} {m' m'' : Fin 2 →₀ ℕ} :
    GammaGroundMap (contactLabels q c d μ m' m'') (groundUniv (rawRVSpace 2)) :=
  GammaGroundMap.ofGlobal _ _
    (rvSelectCoordinates (![0, 2] : Fin 2 → Fin 3) (DefSet.univ (rawRVSpace 3) S_base.real))
    (fun _ => Set.mem_univ _)

private theorem contactProjection_finite {q : ℚ} {c d : ℂ} {μ : ℕ} {m' m'' : Fin 2 →₀ ℕ} :
    (contactProjection (q := q) (c := c) (d := d) (μ := μ) (m' := m') (m'' := m'')).FiniteFibres := by
  intro z
  let T := contactLabels q c d μ m' m''
  have h0 (s : T) (hs : contactProjection s = z) : s.val 0 = z.val 0 :=
    congrFun (congrArg Subtype.val hs) 0
  have h2 (s : T) (hs : contactProjection s = z) : s.val 2 = z.val 1 :=
    congrFun (congrArg Subtype.val hs) 1
  let w (s : T) := s.val 1
  have hinj : Set.InjOn w {s : T | contactProjection s = z} := by
    intro s hs t ht he
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (h0 s hs).trans (h0 t ht).symm
    · exact he
    · exact (h2 s hs).trans (h2 t ht).symm
  apply Set.Finite.of_finite_image (f := w) _ hinj
  refine (cancel_rv_pow_finite q.den_nz (rvU (cVF c) * z.val 0 ^ q.num.natAbs)).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  change s.val 1 ^ q.den = rvU (cVF c) * z.val 0 ^ q.num.natAbs
  exact s.property.1.2.trans (congrArg (fun u => rvU (cVF c) * u ^ q.num.natAbs) (h0 s hs))

private theorem faceMonomialRV_tuple (m : Fin 2 →₀ ℕ) (ab : Fin 2 → VFU) (y : Fin 1 → VFU) :
    faceMonomialRV m (rvTuple (Fin.append ab y)) = rvU (ab 0 ^ m 0 * ab 1 ^ m 1) := by
  let rv := RVOperations.rvHom (M := 𝕌)
  change rv (ab 0) ^ m 0 * rv (ab 1) ^ m 1 = rv (ab 0 ^ m 0 * ab 1 ^ m 1)
  rw [map_mul, map_pow, map_pow]

private theorem leading_append_base (ab : Fin 2 → VFU) (y : Fin 1 → VFU) :
    rvTuple (Fin.append ab y) ∘ Fin.castAdd 1 = rvTuple ab := by
  rw [tupleRV_append]
  funext i
  exact Fin.append_left _ _ i

private theorem edge_leading_eq {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0)
    {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) (hQ : (edgePoly P q).eval c ≠ 0)
    {ab : Fin 2 → VFU} (hΩ : rvTuple ab ∈ omegaSet q c) (y : Fin 1 → VFU) :
    rvU (cEval P ab) = rvU (cVF ((edgePoly P q).eval c)) *
      faceMonomialRV (faceBase P q) (rvTuple (Fin.append ab y)) := by
  have hab : ![ab 0, ab 1] = ab := by
    funext i
    fin_cases i <;> rfl
  have hr : ![rvU (ab 0), rvU (ab 1)] = rvTuple ab := by
    funext i
    fin_cases i <;> rfl
  rw [faceMonomialRV_tuple]
  have hw : ![rvU (ab 0), rvU (ab 1)] ∈ omegaSet q c := by
    rw [hr]
    exact hΩ
  have he := edge_rv_nonroot hP hq hc hQ hw
  rw [hab] at he
  exact he

private theorem hat_radial_cut_iff (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ}
    (hc : c ≠ 0) {μ : ℕ} (hμ : 1 ≤ μ) (m' m'' : Fin 2 →₀ ℕ)
    (hL : 0 < slopeWeight q (μ • m' + m'')) (x : A)
    (hdom : x.val ∈ (radialDomain A G F q c).carrier) {y : VFU} (hy : y ≠ 0)
    (hM : Values.vfValueHom
      (y ^ μ * ((G x).val 0 ^ m'' 0 * (F x).val 0 ^ m'' 1)) = tVal.val) :
    (∃ s ∈ contactInterval q.num.natAbs q.den (slopeWeight q (μ • m' + m'')),
        (s 0).val = Values.vfValueHom ((G x).val 0 ^ q.num.natAbs)) ↔
      Values.vfValueHom ((G x).val 0 ^ m' 0 * (F x).val 0 ^ m' 1) <
        Values.vfValueHom y := by
  let a := (G x).val 0
  let b := (F x).val 0
  have hΩ := (omega_of_radial_iff A G F hpair q c x).mp hdom
  have ha : a ≠ 0 := (RVOperations.rv_ne_zero a).mp (hΩ.1 0).1
  have hb : b ≠ 0 := (RVOperations.rv_ne_zero b).mp (hΩ.1 1).1
  have hrel : finiteValue b hb ^ q.den = finiteValue a ha ^ q.num.natAbs := by
    apply Subtype.ext
    rw [finiteValue_pow, finiteValue_pow]
    exact radialDomain_value_eq A G F q hc x hdom
  let x' := a ^ m' 0 * b ^ m' 1
  let x'' := a ^ m'' 0 * b ^ m'' 1
  let α := finiteValue x' (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  let β := finiteValue x'' (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb))
  let z := finiteValue y hy
  have hprod : a ^ (μ • m' + m'') 0 * b ^ (μ • m' + m'') 1 = x' ^ μ * x'' := by
    dsimp only [x', x'']
    simp only [Finsupp.add_apply, Finsupp.nsmul_apply, Nat.nsmul_eq_mul, mul_pow, ← pow_mul,
      Nat.mul_comm μ, pow_add]
    ac_rfl
  have hα : (α ^ μ * β).val = Values.vfValueHom (x' ^ μ * x'') := by
    rw [Values.gamma_val_mul, show (α ^ μ).val = Values.vfValueHom (x' ^ μ) from finiteValue_pow ..,
      map_mul]
    rfl
  have hz : (z ^ μ * β).val = tVal.val := by
    rw [Values.gamma_val_mul, show (z ^ μ).val = Values.vfValueHom (y ^ μ) from finiteValue_pow ..]
    exact (map_mul Values.vfValueHom _ _).symm.trans hM
  rw [contact_radial_values_iff hq _ hL ha hb (hpair.1 x) hrel, hprod, ← hα, ← hz]
  change (α ^ μ * β < z ^ μ * β) ↔ α < z
  exact (mul_lt_mul_iff_right β).trans
    (pow_left_strictMono (M := GammaU) (by omega : μ ≠ 0)).lt_iff_lt

private theorem contact_restore {q : ℚ} {c d : ℂ} {μ : ℕ}
    {P' : MvPolynomial (Fin 2) ℂ} (hq : q ∈ edgeSlopes P')
    (hc : (edgePoly P' q).rootMultiplicity c = 1) {m'' : Fin 2 →₀ ℕ}
    (s : contactLabels q c d μ (faceBase P' q) m'') (az : Fin 2 → VFU)
    (haz : rvTuple az = (contactProjection s).val) :
    ∃! z : (Fin 2 → VFU) × (Fin 0 → VFU),
      rvTuple (Fin.append z.1 (fun _ : Fin 1 => cEval P' z.1)) = s.val ∧ True ∧
        ![z.1 0, cEval P' z.1] = az := by
  have ha : rvU (az 0) = s.val 0 := congrFun haz 0
  have hz : rvU (az 1) = s.val 2 := congrFun haz 1
  obtain ⟨b₀, hb₀⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) (s.val 1)
  have hab₀ : ![rvU (az 0), rvU b₀] = s.val ∘ Fin.castAdd 1 := by
    funext i
    fin_cases i
    · exact ha
    · exact hb₀
  have hΩ : ![rvU (az 0), rvU b₀] ∈ omegaSet q c := hab₀ ▸ s.property.1
  have hzlt : Values.vfValueHom (az 0 ^ faceBase P' q 0 * b₀ ^ faceBase P' q 1) <
      Values.vfValueHom (az 1) := by
    have hs := s.property.2.2
    change Values.vrv (s.val 0 ^ faceBase P' q 0 * s.val 1 ^ faceBase P' q 1) <
      Values.vrv (s.val 2) at hs
    rw [← ha, ← hb₀, ← hz] at hs
    let rv := RVOperations.rvHom (M := 𝕌)
    change Values.vrv (rv (az 0) ^ faceBase P' q 0 * rv b₀ ^ faceBase P' q 1) <
      Values.vfValueHom (az 1) at hs
    rwa [← map_pow, ← map_pow, ← map_mul] at hs
  obtain ⟨b, hb, hbuniq⟩ := edge_hensel P' hq hc hΩ hzlt
  refine ⟨(![az 0, b], Fin.elim0), ⟨?_, trivial, ?_⟩, ?_⟩
  · funext i
    fin_cases i
    · exact ha
    · exact hb.1.trans hb₀
    · exact (congrArg rvU hb.2).trans hz
  · funext i
    fin_cases i
    · rfl
    · exact hb.2
  · rintro ⟨ab, y⟩ h
    have he₀ : ab 0 = az 0 := congrFun h.2.2 0
    have heP : cEval P' ab = az 1 := congrFun h.2.2 1
    have hab : ab = ![az 0, ab 1] := by
      funext i
      fin_cases i
      · exact he₀
      · rfl
    have he₁ : ab 1 = b :=
      hbuniq (ab 1) ⟨(congrFun h.1 1).trans hb₀.symm, hab ▸ heP⟩
    exact Prod.ext (by rw [hab, he₁]) (Subsingleton.elim _ _)

private def emptyVFMap {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc S_base Q) :
    GammaGroundMap D (groundUniv (rawVFSpace 0)) where
  toFun _ := ⟨Fin.elim0, Set.mem_univ _⟩
  graph_definable := by
    apply (D.definable.preimage (universalProductFst Q (rawVFSpace 0) S_base.real)).congr
    rintro ⟨x, y⟩
    change x ∈ D.carrier ↔ ∃ a : D, a.val = x ∧ (Fin.elim0 : Fin 0 → VFU) = y
    exact ⟨fun hx => ⟨⟨x, hx⟩, rfl, Subsingleton.elim _ _⟩,
      fun ⟨a, ha, _⟩ => ha ▸ a.property⟩

private theorem hat_label_conditions (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ}
    (hc : c ≠ 0) {μ : ℕ} (hμ : 1 ≤ μ) (m' : Fin 2 →₀ ℕ)
    {P'' : MvPolynomial (Fin 2) ℂ} (hP'' : P'' ≠ 0) (hQ : (edgePoly P'' q).eval c ≠ 0)
    (hL : 0 < slopeWeight q (μ • m' + faceBase P'' q)) (x : A) (y : Fin 1 → VFU) :
    rvTuple (Fin.append (exactCoords A G F x) y) ∈
        (contactLabels q c ((edgePoly P'' q).eval c) μ m' (faceBase P'' q)).carrier ↔
      x.val ∈ (radialDomain A G F q c).carrier ∧ y 0 ≠ 0 ∧
      (∃ s ∈ contactInterval q.num.natAbs q.den (slopeWeight q (μ • m' + faceBase P'' q)),
        (s 0).val = Values.vfValueHom ((G x).val 0 ^ q.num.natAbs)) ∧
      rvU (y 0 ^ μ * cEval P'' (exactCoords A G F x)) = rvU tElem := by
  let ab := exactCoords A G F x
  let τ := rvTuple (Fin.append ab y)
  let Q := (edgePoly P'' q).eval c
  let m'' := faceBase P'' q
  let rv := RVOperations.rvHom (M := 𝕌)
  have hbase : τ ∘ Fin.castAdd 1 = rvTuple ab := leading_append_base ab y
  have hdom : τ ∘ Fin.castAdd 1 ∈ omegaSet q c ↔
      x.val ∈ (radialDomain A G F q c).carrier := by
    rw [hbase]
    exact (omega_of_radial_iff A G F hpair q c x).symm
  have hleading (h : x.val ∈ (radialDomain A G F q c).carrier) :
      τ 2 ^ μ * (rvU (cVF Q) * faceMonomialRV m'' τ) =
        rvU (y 0 ^ μ * cEval P'' ab) := by
    have hΩ := (omega_of_radial_iff A G F hpair q c x).mp h
    change rv (y 0) ^ μ * (rvU (cVF Q) * faceMonomialRV m'' τ) =
      rv (y 0 ^ μ * cEval P'' ab)
    rw [map_mul, map_pow]
    exact congrArg (rv (y 0) ^ μ * ·) (edge_leading_eq hP'' hq hc hQ hΩ y).symm
  have hvalue (hr : τ 2 ^ μ * (rvU (cVF Q) * faceMonomialRV m'' τ) = rvU tElem) :
      Values.vfValueHom (y 0 ^ μ * (ab 0 ^ m'' 0 * ab 1 ^ m'' 1)) = tVal.val := by
    rw [faceMonomialRV_tuple] at hr
    let v := RVOperations.vrvHom (M := 𝕌)
    have h := congrArg v hr
    rw [map_mul, map_pow, map_mul] at h
    change Values.vfValueHom (y 0) ^ μ *
        (Values.vfValueHom (cVF Q) * Values.vfValueHom (ab 0 ^ m'' 0 * ab 1 ^ m'' 1)) =
      tVal.val at h
    rw [DiamondIntegral.Section8.Milnor.complex_value ambient Q hQ, one_mul] at h
    rw [map_mul, map_pow]
    exact h
  have hcut (hx : x.val ∈ (radialDomain A G F q c).carrier) (hy : y 0 ≠ 0)
      (hr : τ 2 ^ μ * (rvU (cVF Q) * faceMonomialRV m'' τ) = rvU tElem) :
      (Values.vrv (faceMonomialRV m' τ) < Values.vrv (τ 2)) ↔
        ∃ s ∈ contactInterval q.num.natAbs q.den (slopeWeight q (μ • m' + m'')),
          (s 0).val = Values.vfValueHom ((G x).val 0 ^ q.num.natAbs) := by
    rw [faceMonomialRV_tuple]
    exact (hat_radial_cut_iff A G F hpair hq hc hμ m' m'' hL x hx hy (hvalue hr)).symm
  change (τ ∘ Fin.castAdd 1 ∈ omegaSet q c ∧
    τ 2 ^ μ * (rvU (cVF Q) * faceMonomialRV m'' τ) = rvU tElem ∧
      Values.vrv (faceMonomialRV m' τ) < Values.vrv (τ 2)) ↔ _
  constructor
  · rintro ⟨h, hr, hv⟩
    have hx := hdom.mp h
    have hy : y 0 ≠ 0 := (RVOperations.rv_ne_zero _).mp
      (contactLabels_nonzero hμ ⟨τ, h, hr, hv⟩ 2)
    exact ⟨hx, hy, (hcut hx hy hr).mp hv, (hleading hx).symm.trans hr⟩
  · rintro ⟨hx, hy, hv, hr⟩
    have he := (hleading hx).trans hr
    exact ⟨hdom.mpr hx, he, (hcut hx hy he).mpr hv⟩

/-! ## Theorem 5.2 (b) -/

set_option maxHeartbeats 1600000 in
/-- **Theorem 5.2 (b) (contact at a factor of multiplicity `μ`).** Let `(A, G, F)` be a pair,
`q ∈ ℚ⁺`, `μ ≥ 1`, and `P', P''` nonzero complex polynomials with `P'(0, 0) = 0`; let `c` be a simple
root of `Q_{P'}` (so `c ≠ 0`) with `Q_{P''}(c) ≠ 0`. If the pair admits a uniform exact presentation
on `Ω_{q,c}`, then for `P = P'^μ P''`,
`𝒮_{P(G, F)}([A ∩ {GF ≠ 0, v(U − c) > 0}]) = −D^{A,μ}_q(c; P'')`. -/
theorem theorem_5_2_b (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {μ : ℕ} (hμ : 1 ≤ μ)
    {P' P'' : MvPolynomial (Fin 2) ℂ} (hP' : P' ≠ 0) (hP'' : P'' ≠ 0)
    (h0 : MvPolynomial.constantCoeff P' = 0) {c : ℂ}
    (hc : (edgePoly P' q).rootMultiplicity c = 1) (hQ : (edgePoly P'' q).eval c ≠ 0)
    (hU : AdmitsUniformExactPresentation A G F (omegaSetDef q c)) :
    edgeContactClass A G F (P' ^ μ * P'') q c = -dmuClass A G F q c μ P'' := by
  obtain ⟨U⟩ := hU
  have hQne := edgePoly_ne_zero P' hP' q
  have hroot : (edgePoly P' q).IsRoot c :=
    (Polynomial.rootMultiplicity_pos hQne).mp (by omega)
  have hc0 := edgePoly_root_ne_zero P' q ((Polynomial.mem_roots hQne).mpr hroot)
  have hq' : q ∈ edgeSlopes P' := mem_edgeSlopes_of_isRoot hP' hq hroot
  let P := P' ^ μ * P''
  let m' := faceBase P' q
  let m'' := faceBase P'' q
  let L := slopeWeight q (μ • m' + m'')
  have hL : 0 < L := contactWeight_pos hq hμ hP' h0 P''
  let T := contactLabels q c ((edgePoly P'' q).eval c) μ m' m''
  have hT ⦃s⦄ (hs : s ∈ T.carrier) : s ∘ Fin.castAdd 1 ∈ (omegaSetDef q c).carrier := hs.1
  let R : GammaGroundMap T (groundUniv (rawRVSpace 2)) := contactProjection
  have hR : R.FiniteFibres := contactProjection_finite
  have hRn (s : T) (i : Fin 2) : (R s).val i ≠ 0 :=
    contactLabels_nonzero hμ s (![0, 2] i)
  let R' : GammaGroundMap T (groundUniv (rawRVSpace 3)) := (GammaGroundMap.id T).toUniv
  have hR' : R'.FiniteFibres := by
    intro s
    have hinj : Function.Injective R' := by
      intro x y h
      exact Subtype.ext (congrArg (fun z : groundUniv (rawRVSpace 3) => z.val) h)
    apply Set.Finite.of_finite_image (f := R') _ hinj.injOn
    apply (Set.finite_singleton s).subset
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hRn' (s : T) (i : Fin 3) : (R' s).val i ≠ 0 := contactLabels_nonzero hμ s i

  let D := contactMilnorSlice A G F P q c
  have hD : D.carrier ⊆ A.carrier := contactMilnorSlice_subset A G F P q c
  let π (z : D) : A := ⟨z.val, hD z.property⟩
  let B := (extendComplexMap (pairMap G F)).restrict hD
  let aD := (extendComplexMap (GammaGroundMap.id A)).restrict hD
  let Y := emptyVFMap D
  let value := (extendComplexMap (compMap P' G F)).restrict hD
  let J (ab : Fin 2 → VFU) (_ : Fin 0 → VFU) := ![ab 0, cEval P' ab]
  let JD := appendVF ((extendComplexMap G).restrict hD) value
  let τ (ab : Fin 2 → VFU) (_ : Fin 0 → VFU) :=
    rvTuple (Fin.append ab (fun _ : Fin 1 => cEval P' ab))
  let τD := leadingMap (appendVF B value)
  have hmemC (x : A) :
      x.val ∈ D.carrier ↔ τ (exactCoords A G F x) Fin.elim0 ∈ T.carrier := by
    let ab := exactCoords A G F x
    let s := τ ab Fin.elim0
    have hbase : s ∘ Fin.castAdd 1 = rvTuple ab := leading_append_base ab _
    have hΩ : x.val ∈ (contactSet A G F q c).carrier ↔ s ∘ Fin.castAdd 1 ∈ omegaSet q c := by
      rw [contact_iff_radial A G F q hc0 x, hbase]
      exact omega_of_radial_iff A G F hpair q c x
    have hprod (hw : rvTuple ab ∈ omegaSet q c) :
        rvU (cEval P ab) =
          s 2 ^ μ * (rvU (cVF ((edgePoly P'' q).eval c)) * faceMonomialRV m'' s) := by
      let rv := RVOperations.rvHom (M := 𝕌)
      change rv (cEval (P' ^ μ * P'') ab) = rv (cEval P' ab) ^ μ * _
      rw [show cEval (P' ^ μ * P'') ab = cEval P' ab ^ μ * cEval P'' ab by
        simp only [cEval, DiamondIntegral.Section8.Milnor.fN, map_mul, map_pow], map_mul, map_pow]
      exact congrArg (rv (cEval P' ab) ^ μ * ·) (edge_leading_eq hP'' hq hc0 hQ hw _)
    have hgt (hw : rvTuple ab ∈ omegaSet q c) :
        Values.vrv (faceMonomialRV m' s) < Values.vrv (s 2) := by
      have he : ![rvU (ab 0), rvU (ab 1)] = rvTuple ab := by
        funext i
        fin_cases i <;> rfl
      have hw' : ![rvU (ab 0), rvU (ab 1)] ∈ omegaSet q c := by rwa [he]
      rw [faceMonomialRV_tuple]
      exact edge_value_gt P' hq' hroot hw'
    rw [mem_contactMilnorSlice A G F P q c x]
    change (_ ∧ rvU (cEval P ab) = rvU tElem) ↔
      s ∘ Fin.castAdd 1 ∈ omegaSet q c ∧ _ ∧ _
    constructor
    · rintro ⟨hx, hr⟩
      have hw := hΩ.mp hx
      have hw' : rvTuple ab ∈ omegaSet q c := hbase ▸ hw
      exact ⟨hw, (hprod hw').symm.trans hr, hgt hw'⟩
    · rintro ⟨hw, hr, _⟩
      exact ⟨hΩ.mpr hw, (hprod (hbase ▸ hw)).trans hr⟩
  have hmem (x : A) (y : Fin 0 → VFU) :
      (∃ z : D, π z = x ∧ (Y z).val = y) ↔ τ (exactCoords A G F x) y ∈ T.carrier ∧ True := by
    constructor
    · rintro ⟨z, rfl, _⟩
      exact ⟨(hmemC (π z)).mp z.property, trivial⟩
    · rintro ⟨hx, _⟩
      refine ⟨⟨x.val, (hmemC x).mpr hx⟩, rfl, ?_⟩
      funext i
      exact i.elim0
  have hcvol := volume_presentation_gen (e := 1) U T hT R hR hRn D π B aD Y
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => Subtype.ext (congrArg (fun z : A => z.val) (congrArg Prod.fst h)))
    τ (fun _ _ => leading_append_base _ _) (fun _ _ => True) J JD τD
    (fun x => by funext i; fin_cases i <;> rfl) (fun _ => rfl) hmem
    (fun s ab y h _ => by
      funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 2)
    (contact_restore hq' hc)

  let I := contactInterval q.num.natAbs q.den L
  let hI := contactInterval_poly q.num.natAbs q.den L
  let D' := hatMilnorSlice A G F q c μ P'' I hI
  have hD' : D'.carrier ⊆ (hatDomain A G F q c).carrier := by
    intro w hw
    obtain ⟨v, rfl, _, _⟩ := (mem_hatMilnorSlice A G F q c μ P'' I hI w).mp hw
    exact v.property
  let toHat (z : D') : hatDomain A G F q c := ⟨z.val, hD' z.property⟩
  let π' (z : D') : A := hatBase A G F q c (toHat z)
  let B' := (extendComplexMap (pairMap (hatG A G F q c) (hatF A G F q c))).restrict hD'
  let aD' := (extendComplexMap (hatBase A G F q c)).restrict hD'
  let Y' := (extendComplexMap (hatY A G F q c)).restrict hD'
  let J' (ab : Fin 2 → VFU) (y : Fin 1 → VFU) := Fin.append ab y
  let JD' := appendVF B' Y'
  let τ' (ab : Fin 2 → VFU) (y : Fin 1 → VFU) := rvTuple (J' ab y)
  let τD' := leadingMap JD'
  have hinj' : Function.Injective (fun z : D' => (π' z, (Y' z).val)) := by
    intro u v he
    have hbase : (Fin.init u.val.1, u.val.2) = (Fin.init v.val.1, v.val.2) :=
      congrArg (fun z : A × (Fin 1 → VFU) => z.1.val) he
    have hlast : u.val.1 (Fin.last n) = v.val.1 (Fin.last n) :=
      congrArg (fun z : A × (Fin 1 → VFU) => z.2 0) he
    have hi : Fin.init u.val.1 = Fin.init v.val.1 := congrArg Prod.fst hbase
    have hvf : u.val.1 = v.val.1 := by
      calc
        u.val.1 = Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last n)) := (Fin.snoc_init_self _).symm
        _ = Fin.snoc (Fin.init v.val.1) (v.val.1 (Fin.last n)) := congrArg₂ Fin.snoc hi hlast
        _ = v.val.1 := Fin.snoc_init_self _
    have hrv : u.val.2 = v.val.2 :=
      congrArg (fun z : (Fin n → VFU) × (Fin 0 → RV0U) => z.2) hbase
    exact Subtype.ext (Prod.ext hvf hrv)
  have hmem' (x : A) (y : Fin 1 → VFU) :
      (∃ z : D', π' z = x ∧ (Y' z).val = y) ↔ τ' (exactCoords A G F x) y ∈ T.carrier ∧ True := by
    have hlabels := hat_label_conditions A G F hpair hq hc0 hμ m' hP'' hQ hL x y
    constructor
    · rintro ⟨z, hx, hy⟩
      obtain ⟨v, hv, hi, hr⟩ := (mem_hatMilnorSlice A G F q c μ P'' I hI z.val).mp z.property
      have he : v = toHat z := Subtype.ext hv
      subst v
      rw [hatMap_apply] at hr
      have hd : x.val ∈ (radialDomain A G F q c).carrier := hx ▸ (toHat z).property.1
      have hy0 : z.val.1 (Fin.last n) = y 0 := congrFun hy 0
      have hyn : y 0 ≠ 0 := hy0 ▸ (toHat z).property.2
      change (∃ s ∈ I, (s 0).val = Values.vfValueHom ((G (π' z)).val 0 ^ q.num.natAbs)) at hi
      change rvU (z.val.1 (Fin.last n) ^ μ * cEval P'' (exactCoords A G F (π' z))) = rvU tElem at hr
      rw [hx] at hi hr
      rw [hy0] at hr
      exact ⟨hlabels.mpr ⟨hd, hyn, hi, hr⟩, trivial⟩
    · rintro ⟨h, _⟩
      obtain ⟨hx, hy, hi, hr⟩ := hlabels.mp h
      let w : Fin (n + 1) → VFU := Fin.snoc x.val.1 (y 0)
      have hi' : Fin.init w = x.val.1 :=
        Fin.init_snoc (α := fun _ : Fin (n + 1) => VFU) (y 0) x.val.1
      have hy' : w (Fin.last n) = y 0 :=
        Fin.snoc_last (α := fun _ : Fin (n + 1) => VFU) (y 0) x.val.1
      let v : hatDomain A G F q c := ⟨(w, x.val.2), by
        change (Fin.init w, x.val.2) ∈ (radialDomain A G F q c).carrier ∧ w (Fin.last n) ≠ 0
        rw [hi', hy']
        exact ⟨hx, hy⟩⟩
      have hb : hatBase A G F q c v = x := Subtype.ext (Prod.ext hi' rfl)
      have hy0 : v.val.1 (Fin.last n) = y 0 := hy'
      have hv : v.val ∈ D'.carrier := (mem_hatMilnorSlice A G F q c μ P'' I hI _).mpr
        ⟨v, rfl, by rw [hb]; exact hi, by rw [hatMap_apply, hb, hy0]; exact hr⟩
      let z : D' := ⟨v.val, hv⟩
      refine ⟨z, hb, ?_⟩
      funext i
      fin_cases i
      exact hy0
  have hrestore' (s : T) (az : Fin 3 → VFU) (haz : rvTuple az = (R' s).val) :
      ∃! z : (Fin 2 → VFU) × (Fin 1 → VFU),
        τ' z.1 z.2 = s.val ∧ True ∧ J' z.1 z.2 = az := by
    let ab : Fin 2 → VFU := az ∘ Fin.castAdd 1
    let y : Fin 1 → VFU := az ∘ Fin.natAdd 2
    have he : J' ab y = az := Fin.append_castAdd_natAdd
    refine ⟨(ab, y), ⟨?_, trivial, he⟩, ?_⟩
    · change rvTuple (J' ab y) = s.val
      rw [he]
      exact haz
    · rintro ⟨ab', y'⟩ ⟨_, _, h⟩
      apply Prod.ext
      · funext i
        simpa only [J', Fin.append_left, ab, Function.comp_apply] using congrFun h (Fin.castAdd 1 i)
      · funext i
        simpa only [J', Fin.append_right, y, Function.comp_apply] using congrFun h (Fin.natAdd 2 i)
  have hhvol := volume_presentation_gen (e := 1) U T hT R' hR' hRn' D' π' B' aD' Y'
    (fun _ => rfl) (fun _ => rfl) hinj' τ' leading_append_base (fun _ _ => True) J' JD' τD'
    (fun _ => rfl) (fun _ => rfl) hmem' (fun _ _ _ h _ => h) hrestore'
  have hvol : VolObj (vfSetObject D) = VolObj (vfSetObject D') := by
    rw [hcvol, hhvol]
    refine Finset.sum_congr rfl fun ν _ => ?_
    apply congrArg (fun v => ThetaEquiv v)
    exact Eb_presentationObjectGen_eq (e := 1) U ν T hT R R' hR hRn hR' hRn'
  change VolObj (vfSetObject D) = _
  rw [hvol]
  change dmuClassOn A G F q c μ P'' I hI = _
  rw [theorem_5_2_a_values A G F hpair hq hc0 hμ hP'' hQ I hI (fun _ hs => hs.1),
    contactInterval_chi q.num.natAbs q.den L (Nat.pos_of_ne_zero (slopeNumerator_ne_zero hq)) q.pos hL]
  simp

/-- **Theorem 5.2, the case `μ = 1`, `P'' = 1`.** Theorem 5.2 (b) with `P' = P`, `μ = 1` and
`P'' = 1`, together with Theorem 5.2 (a), gives Theorem 3.2 (d): for an edge slope `q` of `P`, a
simple root `c` of `Q_q` and a uniform exact presentation of the pair on `Ω_{q,c}`,
`C_q(c) = −D^A_q(c)`. -/
theorem theorem_5_2_b_simple (hpair : IsPair A G F) {P : MvPolynomial (Fin 2) ℂ} {q : ℚ}
    (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).rootMultiplicity c = 1)
    (hU : AdmitsUniformExactPresentation A G F (omegaSetDef q c)) :
    edgeContactClass A G F (P ^ 1 * 1) q c = -dmuClass A G F q c 1 1 ∧
      dmuClass A G F q c 1 1 = radialClass A G F q c ∧
      edgeContactClass A G F P q c = -radialClass A G F q c := by
  obtain ⟨hqpos, hcard⟩ := (mem_edgeSlopes P).mp hq
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m, newtonFace_subset P q hm⟩
  have h0 : MvPolynomial.constantCoeff P = 0 := by
    by_contra hn
    simp [newtonFace_eq_singleton_zero hn hqpos] at hcard
  have hQne := edgePoly_ne_zero P hP q
  have hroot : (edgePoly P q).IsRoot c :=
    (Polynomial.rootMultiplicity_pos hQne).mp (by omega)
  have hc0 := edgePoly_root_ne_zero P q ((Polynomial.mem_roots hQne).mpr hroot)
  have hone : newtonFace (1 : MvPolynomial (Fin 2) ℂ) q = {0} :=
    newtonFace_eq_singleton_zero (by simp) hqpos
  have hQ : (edgePoly (1 : MvPolynomial (Fin 2) ℂ) q).eval c ≠ 0 := by
    simp [edgePoly, hone, faceStep, MvPolynomial.coeff_one]
  have hb := theorem_5_2_b A G F hpair hqpos (μ := 1) le_rfl hP one_ne_zero h0 hc hQ hU
  have ha := theorem_5_2_a_one A G F hpair hqpos hc0 one_ne_zero hQ
  exact ⟨hb, ha, by simpa only [pow_one, mul_one, ha] using hb⟩

end NewtonTree.Section5
