import NewtonTreeSection3.Terms
import NewtonTreeSection3.RegionPart
import NewtonTreeSection3.EdgePart

/-! # Section 3: the decomposition (Theorem 3.2 (a), (b))

For a pair `(A, G, F)` and a nonzero complex polynomial `P` in two variables with `P(0, 0) = 0`, with
`h = P(G, F)`:

* **Theorem 3.2 (a)** (`theorem_3_2_a`): `𝒮_h([A])` is the sum of the vertex terms `T_κ` over the
  slope intervals, of the edge terms `Ψ̇_κ` over the edges, and of the contact classes `C_κ(c)` over
  the edges and the distinct roots `c` of their edge polynomials;
* **Theorem 3.2 (b)** (`theorem_3_2_b`): `Ψ̈_κ = ∑_c D^A_{q_κ}(c)` for every edge, and
  (`theorem_3_2_b_decomposition`) `𝒮_h([A]) = ∑ T_κ + ∑ (Ψ̇_κ − Ψ̈_κ) + ∑ K_κ`.

The sums over `κ` of the paper are sums over the slopes: the vertex terms are indexed by the lower
ends `a ∈ regionLowers P` of the slope intervals (`a = q_{κ+1}` for `T_κ`), the edge terms by the
edge slopes `q ∈ edgeSlopes P` (`q = q_κ`); see `newton_regions` and `newton_slopes`. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
  (P : MvPolynomial (Fin 2) ℂ)

/-! ## Helpers for the partition and edge-root decomposition -/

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

open DiamondIntegral.Section8.GammaCells in
private theorem ratVal_pow (q : ℚ) (k : ℕ) :
    ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem rvU_zero_ne_tElem : rvU (0 : VFU) ≠ rvU tElem := by
  intro h
  have hv := congrArg Values.vrv h
  change Values.vfValueHom (0 : VFU) = Values.vfValueHom tElem at hv
  rw [map_zero, ← Values.infinity_eq_zero] at hv
  exact tVal.property hv.symm

private theorem rvU_eq_iff_value_close (x y : VFU) (hy : y ≠ 0) :
    rvU x = rvU y ↔ Values.vfValueHom y < Values.vfValueHom (x - y) := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ _
  rw [Subtype.ext_iff]
  change (iRv x.val = iRv y.val) ↔ _
  rw [CanonicalRV.encoded_eq_iff_close x.property y.property (fun h => hy (Subtype.ext h))]
  change (¬ VFValued.predV y (x - y)) ↔ _
  rw [Values.vf_pred_iff_gamma_le, not_le]

private theorem rvU_eq_cVF_iff {c : ℂ} (hc : c ≠ 0) (x : VFU) :
    rvU x = rvU (cVF c) ↔ 1 < Values.vfValueHom (x - cVF c) := by
  have hc0 : cVF c ≠ 0 :=
    (map_ne_zero (ambientComplexFieldHom ambient.e)).mpr hc
  rw [rvU_eq_iff_value_close x (cVF c) hc0,
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc]

private theorem cVF_eq_of_rvU_eq {c₁ c₂ : ℂ} (hc₂ : c₂ ≠ 0)
    (h : rvU (cVF c₁) = rvU (cVF c₂)) : c₁ = c₂ := by
  by_contra hne
  have hlt : 1 < Values.vfValueHom (cVF c₁ - cVF c₂) := (rvU_eq_cVF_iff hc₂ (cVF c₁)).mp h
  have hsub : cVF c₁ - cVF c₂ = cVF (c₁ - c₂) :=
    (map_sub (ambientComplexFieldHom ambient.e) c₁ c₂).symm
  rw [hsub,
    DiamondIntegral.Section8.Milnor.complex_value ambient (c₁ - c₂) (sub_ne_zero.mpr hne)] at hlt
  exact lt_irrefl 1 hlt

private theorem rat_num_natAbs_div {q : ℚ} (hq : 0 ≤ q) :
    (q.num.natAbs : ℚ) / (q.den : ℚ) = q := by
  have h : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq)
  rw [← Int.cast_natCast, h, Rat.num_div_den]

private theorem rat_cross_le {q₁ q₂ : ℚ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hle : q₁ ≤ q₂) :
    q₁.num.natAbs * q₂.den ≤ q₂.num.natAbs * q₁.den := by
  have hdiv : (q₁.num.natAbs : ℚ) / (q₁.den : ℚ) ≤ (q₂.num.natAbs : ℚ) / (q₂.den : ℚ) := by
    rwa [rat_num_natAbs_div hq₁, rat_num_natAbs_div hq₂]
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr q₁.pos) (Nat.cast_pos.mpr q₂.pos)] at hdiv
  exact_mod_cast hdiv

private theorem rat_cross_lt {q₁ q₂ : ℚ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hlt : q₁ < q₂) :
    q₁.num.natAbs * q₂.den < q₂.num.natAbs * q₁.den := by
  have hdiv : (q₁.num.natAbs : ℚ) / (q₁.den : ℚ) < (q₂.num.natAbs : ℚ) / (q₂.den : ℚ) := by
    rwa [rat_num_natAbs_div hq₁, rat_num_natAbs_div hq₂]
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr q₁.pos) (Nat.cast_pos.mpr q₂.pos)] at hdiv
  exact_mod_cast hdiv

private theorem slope_le_mono {α β : GammaU} (hα : 1 < α) {q₁ q₂ : ℚ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hle : q₁ ≤ q₂) (h : β ^ q₁.den ≤ α ^ q₁.num.natAbs) :
    β ^ q₂.den ≤ α ^ q₂.num.natAbs := by
  apply (pow_left_strictMono (M := GammaU) q₁.den_nz).le_iff_le.mp
  calc (β ^ q₂.den) ^ q₁.den
      = (β ^ q₁.den) ^ q₂.den := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ (α ^ q₁.num.natAbs) ^ q₂.den := (pow_left_strictMono (M := GammaU) q₂.den_nz).monotone h
    _ = α ^ (q₁.num.natAbs * q₂.den) := (pow_mul α _ _).symm
    _ ≤ α ^ (q₂.num.natAbs * q₁.den) := pow_le_pow_right' hα.le (rat_cross_le hq₁ hq₂ hle)
    _ = (α ^ q₂.num.natAbs) ^ q₁.den := pow_mul α _ _

private theorem slope_lt_mono {α β : GammaU} (hα : 1 < α) {q₁ q₂ : ℚ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hle : q₁ ≤ q₂) (h : β ^ q₁.den < α ^ q₁.num.natAbs) :
    β ^ q₂.den < α ^ q₂.num.natAbs := by
  apply (pow_left_strictMono (M := GammaU) q₁.den_nz).lt_iff_lt.mp
  calc (β ^ q₂.den) ^ q₁.den
      = (β ^ q₁.den) ^ q₂.den := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ < (α ^ q₁.num.natAbs) ^ q₂.den := pow_left_strictMono (M := GammaU) q₂.den_nz h
    _ = α ^ (q₁.num.natAbs * q₂.den) := (pow_mul α _ _).symm
    _ ≤ α ^ (q₂.num.natAbs * q₁.den) := pow_le_pow_right' hα.le (rat_cross_le hq₁ hq₂ hle)
    _ = (α ^ q₂.num.natAbs) ^ q₁.den := pow_mul α _ _

private theorem slope_eq_inj {α β : GammaU} (hα : 1 < α) {q₁ q₂ : ℚ}
    (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂)
    (h1 : β ^ q₁.den = α ^ q₁.num.natAbs) (h2 : β ^ q₂.den = α ^ q₂.num.natAbs) :
    q₁ = q₂ := by
  have heq : α ^ (q₁.num.natAbs * q₂.den) = α ^ (q₂.num.natAbs * q₁.den) := by
    calc α ^ (q₁.num.natAbs * q₂.den)
        = (α ^ q₁.num.natAbs) ^ q₂.den := pow_mul α _ _
      _ = (β ^ q₁.den) ^ q₂.den := by rw [h1]
      _ = (β ^ q₂.den) ^ q₁.den := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ = (α ^ q₂.num.natAbs) ^ q₁.den := by rw [h2]
      _ = α ^ (q₂.num.natAbs * q₁.den) := (pow_mul α _ _).symm
  rcases lt_trichotomy q₁ q₂ with hlt | rfl | hgt
  · exact absurd heq (pow_lt_pow_right' hα (rat_cross_lt hq₁ hq₂ hlt)).ne
  · rfl
  · exact absurd heq.symm (pow_lt_pow_right' hα (rat_cross_lt hq₂ hq₁ hgt)).ne

private theorem compMap_zero_zero (h0 : MvPolynomial.constantCoeff P = 0) (a : A)
    (hG : (G a).val 0 = 0) (hF : (F a).val 0 = 0) :
    (compMap P G F a).val 0 = 0 := by
  rw [compMap_apply, hG, hF]
  have hz : ![(0 : VFU), 0] = (0 : Fin 2 → VFU) := by
    funext i
    fin_cases i <;> rfl
  rw [hz, cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_map, h0, map_zero]

private theorem milnorOpC_finite_partition {ι : Type*} [Fintype ι]
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (D : ι → GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (hsub : ∀ k, (D k).carrier ⊆ A.carrier)
    (hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (D k₁).carrier (D k₂).carrier)
    (hcov : ∀ a : A, rvU ((h a).val 0) = rvU tElem → ∃ k, a.val ∈ (D k).carrier) :
    milnorOpC A h = ∑ k : ι, milnorOnSub A h (D k) (hsub k) := by
  let hS := vfMapToS (mapCToS0 h)
  let M_A := milnorSlice (mixedToS (setCToS0 A)) hS
  let M_D (k : ι) := milnorSlice (mixedToS (setCToS0 (D k))) (hS.restrict (hsub k))
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let pieces (i : Fin (Fintype.card ι)) := M_D (e i)
  have hMsub (k : ι) : (M_D k).carrier ⊆ (D k).carrier := by
    rintro _ ⟨d, rfl, _⟩
    exact d.property
  have hd : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := fun i j hij =>
    (hdisj (e i) (e j) (fun h' => hij (e.injective h'))).mono (hMsub (e i)) (hMsub (e j))
  have hc : ∀ x, x ∈ (vfSetObject M_A).domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ M_A.carrier ↔ _
    constructor
    · rintro ⟨a, rfl, hrv⟩
      let aC : A := ⟨a.val, a.property⟩
      have hrv' : rvU ((h aC).val 0) = rvU tElem := hrv
      obtain ⟨k, hk⟩ := hcov aC hrv'
      refine ⟨e.symm k, ?_⟩
      dsimp only [pieces]
      rw [Equiv.apply_symm_apply]
      exact ⟨⟨a.val, hk⟩, rfl, hrv'⟩
    · rintro ⟨i, ⟨d, rfl, hrv⟩⟩
      exact ⟨⟨d.val, hsub (e i) d.property⟩, rfl, hrv⟩
  change Vol (DiamondIntegral.Section5.nativeVFClass (vfSetObject M_A)) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition (vfSetObject M_A) pieces hd hc,
    map_sum]
  exact Fintype.sum_equiv e (fun i => milnorOnSub A h (D (e i)) (hsub (e i)))
    (fun k => milnorOnSub A h (D k) (hsub k)) (fun _ => rfl)

private theorem disjoint_newtonRegion_newtonRegion (hpair : IsPair A G F)
    {a₁ a₂ : ℚ} (ha₁ : a₁ ∈ regionLowers P) (ha₂ : a₂ ∈ regionLowers P) (hne : a₁ ≠ a₂) :
    Disjoint (newtonRegion A G F a₁ (upperSlope P a₁)).carrier
      (newtonRegion A G F a₂ (upperSlope P a₂)).carrier := by
  have aux : ∀ {u v : ℚ}, u ∈ regionLowers P → v ∈ regionLowers P → u < v →
      Disjoint (newtonRegion A G F u (upperSlope P u)).carrier
        (newtonRegion A G F v (upperSlope P v)).carrier := by
    intro u v hu hv huv
    have hu0 : 0 ≤ u := regionLowers_nonneg P hu
    have hvpos : 0 < v := lt_of_le_of_lt hu0 huv
    have hvE : v ∈ edgeSlopes P := (Finset.mem_insert.mp hv).resolve_left hvpos.ne'
    have hup_le : upperSlope P u ≤ (v : WithTop ℚ) := upperSlope_le P hvE huv
    cases hup : upperSlope P u with
    | top =>
      rw [hup] at hup_le
      exact absurd hup_le (not_le_of_gt (WithTop.coe_lt_top v))
    | coe b =>
      rw [hup] at hup_le
      have hbv : b ≤ v := WithTop.coe_le_coe.mp hup_le
      have hb0 : 0 ≤ b := (edgeSlopes_pos P (upperSlope_mem P hup).1).le
      rw [Set.disjoint_left]
      rintro x ⟨y₁, rfl, _, _, hhi₁⟩ ⟨y₂, hy₂, _, hlo₂, _⟩
      have heq : y₂ = y₁ := Subtype.ext hy₂
      rw [heq] at hlo₂
      have hhi : Values.vfValueHom ((F y₁).val 0 ^ b.den) <
          Values.vfValueHom ((G y₁).val 0 ^ b.num.natAbs) := hhi₁ b rfl
      have hlo : Values.vfValueHom ((G y₁).val 0 ^ v.num.natAbs) <
          Values.vfValueHom ((F y₁).val 0 ^ v.den) := hlo₂.resolve_left hvpos.ne'
      have hF : (F y₁).val 0 ≠ 0 := by
        intro hF0
        rw [hF0, zero_pow b.den_nz, map_zero, ← Values.infinity_eq_zero] at hhi
        exact not_le_of_gt hhi (Values.le_infinity _)
      have hG : (G y₁).val 0 ≠ 0 := by
        intro hG0
        have hpne : v.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hvpos).ne'
        rw [hG0, zero_pow hpne, map_zero, ← Values.infinity_eq_zero] at hlo
        exact not_le_of_gt hlo (Values.le_infinity _)
      let α : GammaU := posValue ((G y₁).val 0) hG
      let β : GammaU := posValue ((F y₁).val 0) hF
      have hα : (1 : GammaU) < α := hpair.1 y₁
      have hhiΓ : β ^ b.den < α ^ b.num.natAbs := by
        change (β ^ b.den).val < (α ^ b.num.natAbs).val
        rwa [posValue_pow, posValue_pow]
      have hloΓ : α ^ v.num.natAbs < β ^ v.den := by
        change (α ^ v.num.natAbs).val < (β ^ v.den).val
        rwa [posValue_pow, posValue_pow]
      exact not_lt_of_gt hloΓ (slope_lt_mono hα hb0 hvpos.le hbv hhiΓ)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux ha₁ ha₂ hlt
  · exact (aux ha₂ ha₁ hgt).symm

private theorem disjoint_edgeSet_edgeSet (hpair : IsPair A G F)
    {q₁ q₂ : ℚ} (hq₁ : q₁ ∈ edgeSlopes P) (hq₂ : q₂ ∈ edgeSlopes P) (hne : q₁ ≠ q₂) :
    Disjoint (edgeSet A G F q₁).carrier (edgeSet A G F q₂).carrier := by
  rw [Set.disjoint_left]
  rintro x ⟨y₁, rfl, hG, hF, hrel₁⟩ ⟨y₂, hy₂, _, _, hrel₂⟩
  have heq : y₂ = y₁ := Subtype.ext hy₂
  rw [heq] at hrel₂
  let α : GammaU := posValue ((G y₁).val 0) hG
  let β : GammaU := posValue ((F y₁).val 0) hF
  have h1 : β ^ q₁.den = α ^ q₁.num.natAbs := by
    apply Subtype.ext
    rwa [posValue_pow, posValue_pow]
  have h2 : β ^ q₂.den = α ^ q₂.num.natAbs := by
    apply Subtype.ext
    rwa [posValue_pow, posValue_pow]
  exact hne (slope_eq_inj (hpair.1 y₁) (edgeSlopes_pos P hq₁).le (edgeSlopes_pos P hq₂).le h1 h2)

private theorem disjoint_newtonRegion_edgeSet (hpair : IsPair A G F)
    {a q : ℚ} (hq : q ∈ edgeSlopes P) :
    Disjoint (newtonRegion A G F a (upperSlope P a)).carrier (edgeSet A G F q).carrier := by
  rw [Set.disjoint_left]
  rintro x ⟨y₁, rfl, _, hlo, hhi⟩ ⟨y₂, hy₂, hG, hF, hrel⟩
  have heq : y₂ = y₁ := Subtype.ext hy₂
  rw [heq] at hG hF hrel
  let α : GammaU := posValue ((G y₁).val 0) hG
  let β : GammaU := posValue ((F y₁).val 0) hF
  have hα : (1 : GammaU) < α := hpair.1 y₁
  have hqpos : 0 < q := edgeSlopes_pos P hq
  have hrelΓ : β ^ q.den = α ^ q.num.natAbs := by
    apply Subtype.ext
    rwa [posValue_pow, posValue_pow]
  rcases le_or_gt q a with hqa | haq
  · have hapos : 0 < a := lt_of_lt_of_le hqpos hqa
    have hloΓ : α ^ a.num.natAbs < β ^ a.den := by
      change (α ^ a.num.natAbs).val < (β ^ a.den).val
      rw [posValue_pow, posValue_pow]
      exact hlo.resolve_left hapos.ne'
    have hle : β ^ a.den ≤ α ^ a.num.natAbs :=
      slope_le_mono hα hqpos.le hapos.le hqa hrelΓ.le
    exact not_lt_of_ge hle hloΓ
  · have hup_le : upperSlope P a ≤ (q : WithTop ℚ) := upperSlope_le P hq haq
    cases hup : upperSlope P a with
    | top =>
      rw [hup] at hup_le
      exact absurd hup_le (not_le_of_gt (WithTop.coe_lt_top q))
    | coe b =>
      rw [hup] at hup_le
      have hbq : b ≤ q := WithTop.coe_le_coe.mp hup_le
      have hb0 : 0 ≤ b := (edgeSlopes_pos P (upperSlope_mem P hup).1).le
      have hhiΓ : β ^ b.den < α ^ b.num.natAbs := by
        change (β ^ b.den).val < (α ^ b.num.natAbs).val
        rw [posValue_pow, posValue_pow]
        exact hhi b hup
      have hlt : β ^ q.den < α ^ q.num.natAbs := slope_lt_mono hα hb0 hqpos.le hbq hhiΓ
      exact hlt.ne hrelΓ

private theorem cover_regions_and_edges (y : A)
    (hnotboth : ¬((G y).val 0 = 0 ∧ (F y).val 0 = 0)) :
    (∃ a ∈ regionLowers P, y.val ∈ (newtonRegion A G F a (upperSlope P a)).carrier) ∨
      (∃ q ∈ edgeSlopes P, y.val ∈ (edgeSet A G F q).carrier) := by
  by_cases hG0 : (G y).val 0 = 0
  · have hF0 : (F y).val 0 ≠ 0 := fun hF => hnotboth ⟨hG0, hF⟩
    left
    refine ⟨0, Finset.mem_insert_self 0 (edgeSlopes P), y, rfl, hnotboth, Or.inl rfl, ?_⟩
    intro r hr
    have hrpos : 0 < r := edgeSlopes_pos P (upperSlope_mem P hr).1
    have hpne : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hrpos).ne'
    rw [hG0, zero_pow hpne, map_zero, ← Values.infinity_eq_zero]
    exact lt_of_le_of_ne (Values.le_infinity _) (vfValueHom_ne_infinity (pow_ne_zero r.den hF0))
  · by_cases hF0 : (F y).val 0 = 0
    · left
      have ⟨hreg, _, htop, _⟩ := newton_regions P
      have ha_mem : edgeSlope P 1 ∈ regionLowers P := by
        rw [hreg]
        exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), rfl⟩
      refine ⟨edgeSlope P 1, ha_mem, y, rfl, hnotboth, Or.inr ?_, ?_⟩
      · rw [hF0, zero_pow (edgeSlope P 1).den_nz, map_zero, ← Values.infinity_eq_zero]
        exact lt_of_le_of_ne (Values.le_infinity _)
          (vfValueHom_ne_infinity (pow_ne_zero _ hG0))
      · intro r hr
        rw [htop] at hr
        exact absurd hr WithTop.top_ne_coe
    · let α : GammaU := posValue ((G y).val 0) hG0
      let β : GammaU := posValue ((F y).val 0) hF0
      by_cases hedge : ∃ q ∈ edgeSlopes P, β ^ q.den = α ^ q.num.natAbs
      · obtain ⟨q, hq, hrelΓ⟩ := hedge
        right
        refine ⟨q, hq, y, rfl, hG0, hF0, ?_⟩
        rw [← posValue_pow _ hF0, ← posValue_pow _ hG0]
        exact congrArg Subtype.val hrelΓ
      · push Not at hedge
        left
        let S_lo : Finset ℚ :=
          (regionLowers P).filter (fun a => a = 0 ∨ α ^ a.num.natAbs < β ^ a.den)
        have h0_mem : (0 : ℚ) ∈ S_lo :=
          Finset.mem_filter.mpr ⟨Finset.mem_insert_self 0 (edgeSlopes P), Or.inl rfl⟩
        let a : ℚ := S_lo.max' ⟨0, h0_mem⟩
        have ha_S : a ∈ S_lo := Finset.max'_mem S_lo ⟨0, h0_mem⟩
        have ha_reg : a ∈ regionLowers P := (Finset.mem_filter.mp ha_S).1
        have ha_cond : a = 0 ∨ α ^ a.num.natAbs < β ^ a.den := (Finset.mem_filter.mp ha_S).2
        refine ⟨a, ha_reg, y, rfl, hnotboth, ?_, ?_⟩
        · exact ha_cond.imp id fun hlt => by
            rw [← posValue_pow _ hG0, ← posValue_pow _ hF0]
            exact hlt
        · intro r hr
          obtain ⟨hrE, har⟩ := upperSlope_mem P hr
          have hr_not_lt : ¬(α ^ r.num.natAbs < β ^ r.den) := by
            intro hlt
            have hr_mem : r ∈ S_lo :=
              Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hrE, Or.inr hlt⟩
            exact not_lt_of_ge (Finset.le_max' S_lo r hr_mem) har
          have hltΓ : β ^ r.den < α ^ r.num.natAbs := by
            rcases lt_trichotomy (β ^ r.den) (α ^ r.num.natAbs) with h | h | h
            · exact h
            · exact absurd h (hedge r hrE)
            · exact absurd h hr_not_lt
          rw [← posValue_pow _ hF0, ← posValue_pow _ hG0]
          exact hltΓ

/-- **Theorem 3.2 (a) (decomposition).** Let `(A, G, F)` be a pair and `P` a nonzero complex
polynomial in two variables with `P(0, 0) = 0`, `h = P(G, F)`. Then
`𝒮_h([A]) = ∑_κ T_κ + ∑_κ Ψ̇_κ + ∑_κ ∑_{Q_κ(c) = 0} C_κ(c)`,
the vertex terms indexed by the lower ends of the slope intervals, the edge terms by the edge
slopes, and the last sum running over the distinct roots of each edge polynomial. -/
theorem theorem_3_2_a (hpair : IsPair A G F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) :
    milnorOpC A (compMap P G F) =
      ∑ a ∈ regionLowers P, vertexTerm A G F P a +
        ∑ q ∈ edgeSlopes P, edgePsiDot A G F P q +
        ∑ q ∈ edgeSlopes P, ∑ c ∈ (edgePoly P q).roots.toFinset, edgeContactClass A G F P q c := by
  let ι := (regionLowers P) ⊕ (edgeSlopes P)
  let D : ι → GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) :=
    Sum.elim (fun a => newtonRegion A G F a.val (upperSlope P a.val))
      (fun q => edgeSet A G F q.val)
  have hsub : ∀ k : ι, (D k).carrier ⊆ A.carrier := by
    rintro (a | q)
    · exact newtonRegion_subset A G F a.val (upperSlope P a.val)
    · exact edgeSet_subset A G F q.val
  have hdisj : ∀ k₁ k₂ : ι, k₁ ≠ k₂ → Disjoint (D k₁).carrier (D k₂).carrier := by
    rintro (a₁ | q₁) (a₂ | q₂) hne
    · exact disjoint_newtonRegion_newtonRegion A G F P hpair a₁.property a₂.property
        (fun h => hne (congrArg Sum.inl (Subtype.ext h)))
    · exact disjoint_newtonRegion_edgeSet A G F P hpair q₂.property
    · exact (disjoint_newtonRegion_edgeSet A G F P hpair q₁.property).symm
    · exact disjoint_edgeSet_edgeSet A G F P hpair q₁.property q₂.property
        (fun h => hne (congrArg Sum.inr (Subtype.ext h)))
  have hcov : ∀ y : A, rvU ((compMap P G F y).val 0) = rvU tElem → ∃ k : ι, y.val ∈ (D k).carrier := by
    intro y hrv
    have hnotboth : ¬((G y).val 0 = 0 ∧ (F y).val 0 = 0) := by
      rintro ⟨hG0, hF0⟩
      rw [compMap_zero_zero A G F P h0 y hG0 hF0] at hrv
      exact rvU_zero_ne_tElem hrv
    rcases cover_regions_and_edges A G F P y hnotboth with ⟨a, ha, hmem⟩ | ⟨q, hq, hmem⟩
    · exact ⟨Sum.inl ⟨a, ha⟩, hmem⟩
    · exact ⟨Sum.inr ⟨q, hq⟩, hmem⟩
  rw [milnorOpC_finite_partition A (compMap P G F) D hsub hdisj hcov, Fintype.sum_sum_type]
  have hreg : ∑ a : regionLowers P,
        milnorOnSub A (compMap P G F) (D (Sum.inl a)) (hsub (Sum.inl a)) =
      ∑ a ∈ regionLowers P, vertexTerm A G F P a := by
    rw [← Finset.sum_coe_sort (regionLowers P) (fun a => vertexTerm A G F P a)]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact milnorOnSub_newtonRegion A G F P hpair hP a.property
  have hedge : ∑ q : edgeSlopes P,
        milnorOnSub A (compMap P G F) (D (Sum.inr q)) (hsub (Sum.inr q)) =
      ∑ q ∈ edgeSlopes P, edgePsiDot A G F P q +
        ∑ q ∈ edgeSlopes P, ∑ c ∈ (edgePoly P q).roots.toFinset, edgeContactClass A G F P q c := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_coe_sort (edgeSlopes P)
      (fun q => edgePsiDot A G F P q +
        ∑ c ∈ (edgePoly P q).roots.toFinset, edgeContactClass A G F P q c)]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact milnorOnSub_edgeSet A G F P hpair q.property
  rw [hreg, hedge, add_assoc]

/-- **Theorem 3.2 (b) (the edge terms `Ψ̈`).** For every edge slope `q = q_κ`,
`Ψ̈_κ = ∑_{Q_κ(c) = 0} D^A_{q_κ}(c)`, the sum over the distinct roots of the edge polynomial. -/
theorem theorem_3_2_b {q : ℚ} (hq : q ∈ edgeSlopes P) :
    edgePsiDdot A G F P q = ∑ c ∈ (edgePoly P q).roots.toFinset, radialClass A G F q c := by
  have hqpos : 0 < q := edgeSlopes_pos P hq
  have hp_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_pos.mpr hqpos).ne'
  have hr_pos : 0 < q.den := q.pos
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
  have hm_pos : 0 < edgeLevel P q := by
    have hdeg_pos : 0 < (edgePoly P q).natDegree := edgePoly_natDegree_pos P hq
    have hspec := (faceStep_spec P (faceTop_mem P hP q)).2
    rw [← edgePoly_natDegree P q] at hspec
    have h0pos : 0 < faceBase P q 0 := by
      have : 0 < (edgePoly P q).natDegree * q.num.natAbs := Nat.mul_pos hdeg_pos hp_pos
      omega
    unfold edgeLevel slopeWeight
    have : 0 < q.den * faceBase P q 0 := Nat.mul_pos hr_pos h0pos
    omega
  let γ : ℚ := ((q.num.natAbs * q.den : ℕ) : ℚ) / (edgeLevel P q : ℚ)
  have hγ_pos : 0 < γ :=
    div_pos (Nat.cast_pos.mpr (Nat.mul_pos hp_pos hr_pos)) (Nat.cast_pos.mpr hm_pos)
  have hslice_iff : ∀ (α β : GammaU), β ^ q.den = α ^ q.num.natAbs →
      (α ^ faceBase P q 0 * β ^ faceBase P q 1 = ratVal 1 ↔ α ^ q.num.natAbs = ratVal γ) := by
    intro α β hrel
    set p := q.num.natAbs
    set r := q.den
    set i := faceBase P q 0
    set j := faceBase P q 1
    set m := edgeLevel P q
    have hpow_lhs : (α ^ i * β ^ j) ^ (r * p) = (α ^ p) ^ m := by
      calc (α ^ i * β ^ j) ^ (r * p)
          = ((α ^ i * β ^ j) ^ r) ^ p := pow_mul _ r p
        _ = (α ^ (i * r) * (β ^ r) ^ j) ^ p := by
            rw [mul_pow, ← pow_mul α, ← pow_mul β, mul_comm j r, pow_mul β]
        _ = (α ^ (i * r) * (α ^ p) ^ j) ^ p := by rw [hrel]
        _ = (α ^ (r * i + p * j)) ^ p := by rw [← pow_mul, ← pow_add, mul_comm i r]
        _ = (α ^ p) ^ m := by rw [← pow_mul, mul_comm (r * i + p * j) p, pow_mul]; rfl
    have hpow_rhs : (ratVal 1) ^ (r * p) = (ratVal γ) ^ m := by
      rw [ratVal_pow, ratVal_pow]
      congr 1
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      dsimp only [γ]
      rw [mul_div_cancel₀ _ hm_ne]
      push_cast
      ring
    constructor
    · intro h
      apply (pow_left_strictMono (M := GammaU) hm_pos.ne').injective
      change (α ^ p) ^ m = (ratVal γ) ^ m
      rw [← hpow_lhs, h, hpow_rhs]
    · intro h
      apply (pow_left_strictMono (M := GammaU) (Nat.mul_pos hr_pos hp_pos).ne').injective
      change (α ^ i * β ^ j) ^ (r * p) = (ratVal 1) ^ (r * p)
      rw [hpow_lhs, h, ← hpow_rhs]
  let R : Finset ℂ := (edgePoly P q).roots.toFinset
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let pieces (i : Fin (Fintype.card R)) :
      GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
    mixedToS (radialSet A G F q (e i).val (ratPoint γ) (isRationalPolyhedralSet_ratPoint γ))
  have hd : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨a₁, rfl, _, _, hrv₁, _⟩ ⟨a₂, ha₂, _, _, hrv₂, _⟩
    have haeq : a₂ = a₁ := Subtype.ext ha₂
    rw [haeq] at hrv₂
    have hcj0 : (e j).val ≠ 0 :=
      edgePoly_root_ne_zero P q (Multiset.mem_toFinset.mp (e j).property)
    have hceq : (e i).val = (e j).val := cVF_eq_of_rvU_eq hcj0 (hrv₁.symm.trans hrv₂)
    exact hij (e.injective (Subtype.ext hceq))
  have hc_part : ∀ x,
      x ∈ (vfSetObject (mixedToS (edgeRootSet A G F P q))).domain.carrier ↔
        ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (edgeRootSet A G F P q).carrier ↔ _
    constructor
    · rintro ⟨⟨b, hba, t, ⟨ht_rel, ht_val⟩, hcoord⟩, ⟨a, rfl, hG, hF, c, hc_root, hrv_c⟩⟩
      have hb : (⟨b.val, b.property⟩ : A) = a := Subtype.ext hba
      have h0 : (t 0).val = Values.vfValueHom ((G a).val 0) := by
        have h := hcoord 0
        change (t 0).val = Values.vfValueHom ((G ⟨b.val, b.property⟩).val 0) at h
        exact hb ▸ h
      have htp : t 0 ^ q.num.natAbs = ratVal γ := (hslice_iff (t 0) (t 1) ht_rel).mp ht_val
      have hvg : (ratVal γ).val = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) := by
        rw [← htp, gammaVal_pow, h0, map_pow]
      let cR : R := ⟨c, Multiset.mem_toFinset.mpr hc_root⟩
      refine ⟨e.symm cR, ?_⟩
      dsimp only [pieces]
      rw [Equiv.apply_symm_apply]
      exact ⟨a, rfl, hG, hF, hrv_c, ⟨fun _ => ratVal γ, rfl, hvg⟩⟩
    · rintro ⟨i, ⟨a, rfl, hG, hF, hrv_c, ⟨s, hs, hsg⟩⟩⟩
      have hc_root : (e i).val ∈ (edgePoly P q).roots := Multiset.mem_toFinset.mp (e i).property
      have hc0 : (e i).val ≠ 0 := edgePoly_root_ne_zero P q hc_root
      have hrel : Values.vfValueHom ((F a).val 0 ^ q.den) =
          Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) :=
        radialDomain_value_eq A G F q hc0 a ⟨a, rfl, hG, hF, hrv_c⟩
      let α : GammaU := posValue ((G a).val 0) hG
      let β : GammaU := posValue ((F a).val 0) hF
      have hrelΓ : β ^ q.den = α ^ q.num.natAbs := by
        apply Subtype.ext
        rwa [posValue_pow, posValue_pow]
      have hαp : α ^ q.num.natAbs = ratVal γ := by
        apply Subtype.ext
        rw [posValue_pow, ← hsg]
        exact congrArg Subtype.val hs
      have hvalΓ : α ^ faceBase P q 0 * β ^ faceBase P q 1 = ratVal 1 :=
        (hslice_iff α β hrelΓ).mpr hαp
      refine ⟨⟨⟨a.val, a.property⟩, rfl, ![α, β], ⟨hrelΓ, hvalΓ⟩, ?_⟩,
        ⟨a, rfl, hG, hF, (e i).val, hc_root, hrv_c⟩⟩
      intro k
      fin_cases k <;> rfl
  unfold edgePsiDdot
  change Vol (DiamondIntegral.Section5.nativeVFClass
      (vfSetObject (mixedToS (edgeRootSet A G F P q)))) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition
      (vfSetObject (mixedToS (edgeRootSet A G F P q))) pieces hd hc_part, map_sum]
  change ∑ i : Fin (Fintype.card R), VolObj (vfSetObject (pieces i)) = _
  have hsum_eq : ∑ i : Fin (Fintype.card R), VolObj (vfSetObject (pieces i)) =
      ∑ i : Fin (Fintype.card R), radialClass A G F q (e i).val :=
    Finset.sum_congr rfl fun i _ =>
      lemma_2_9_b A G F hqpos
        (edgePoly_root_ne_zero P q (Multiset.mem_toFinset.mp (e i).property)) hγ_pos
  rw [hsum_eq, Fintype.sum_equiv e _ (fun c : R => radialClass A G F q c.val) (fun _ => rfl)]
  exact Finset.sum_coe_sort R (fun c => radialClass A G F q c)

/-- **Theorem 3.2 (b), the decomposition with the contact terms.** Under the hypotheses of (a),
`𝒮_h([A]) = ∑_κ T_κ + ∑_κ (Ψ̇_κ − Ψ̈_κ) + ∑_κ K_κ`. -/
theorem theorem_3_2_b_decomposition (hpair : IsPair A G F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) :
    milnorOpC A (compMap P G F) =
      ∑ a ∈ regionLowers P, vertexTerm A G F P a +
        ∑ q ∈ edgeSlopes P, (edgePsiDot A G F P q - edgePsiDdot A G F P q) +
        ∑ q ∈ edgeSlopes P, edgeContactSum A G F P q := by
  rw [theorem_3_2_a A G F P hpair hP h0]
  have hsum : ∑ q ∈ edgeSlopes P, edgeContactSum A G F P q =
      ∑ q ∈ edgeSlopes P, ∑ c ∈ (edgePoly P q).roots.toFinset, edgeContactClass A G F P q c +
        ∑ q ∈ edgeSlopes P, edgePsiDdot A G F P q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    unfold edgeContactSum edgeContactTerm
    rw [Finset.sum_add_distrib, ← theorem_3_2_b A G F P hq]
  rw [hsum, Finset.sum_sub_distrib]
  abel

end NewtonTree.Section3
