import NewtonTreeSection2.Slices

/-! # Section 2: tails of a pair (the sets `A^±_q` and Lemma 2.5)

For a pair `(A, G, F)` and a slope `q = p/r ∈ ℚ⁺` (`p, r` positive integers, not necessarily
coprime):

* `regionPlus A G F p r = A^+_q = {x ∈ A : G(x) ≠ 0, v(F(x)) > q v(G(x))}`, written as
  `v(G^p) < v(F^r)` ([TS] `regionLt`; `v(0) = ∞`, so `Z_F ∖ Z_G ⊆ A^+_q`);
* `regionMinus A G F p r = A^-_q = {x ∈ A : F(x) ≠ 0, v(F(x)) < q v(G(x))}`, written as
  `v(F^r) < v(G^p)` (so `Z_G ∖ Z_F ⊆ A^-_q`);
* `milnorOnSub A h D hD = 𝒮_h([D])` for `D ⊆ A` definable over `ℂ`;
* **Lemma 2.5** (`lemma_2_5_g`, `lemma_2_5_f`, `lemma_2_5`), with the sums over `w > q` and `w ≥ q`
  taken over any finite set `W ⊆ ℚ⁺` off which the slice function is constant (the jumps vanish off
  such a set, `pairJumpG_eq_zero_of_not_mem`, `pairJumpF_eq_zero_of_not_mem`). -/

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

/-! ## The sets `A^±_q` -/

/-- `𝒮_h([D])`, for `D ⊆ A` and `h : A → VF` definable over `ℂ`. -/
def milnorOnSub (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) : KMuHatVar :=
  milnorOp (mixedToS (setCToS0 D)) ((vfMapToS (mapCToS0 h)).restrict hD)

/-- The set `A^+_q = {x ∈ A : G(x) ≠ 0, v(F(x)) > q v(G(x))}` for `q = p/r`, with `v(0) = ∞`:
the points where `v(G^p) < v(F^r)`. -/
def regionPlus (p r : ℕ+) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) :=
  regionLt A G F p r

/-- The set `A^-_q = {x ∈ A : F(x) ≠ 0, v(F(x)) < q v(G(x))}` for `q = p/r`, with `v(0) = ∞`:
the points where `v(F^r) < v(G^p)`. -/
def regionMinus (p r : ℕ+) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) :=
  regionLt A F G r p

theorem regionPlus_subset (p r : ℕ+) : (regionPlus A G F p r).carrier ⊆ A.carrier :=
  regionLt_subset A G F p r

theorem regionMinus_subset (p r : ℕ+) : (regionMinus A G F p r).carrier ⊆ A.carrier :=
  regionLt_subset A F G r p

/-! ## Lemma 2.5 -/

private theorem milnorOp_eq_add_of_slice_union
    {D₀ D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    {h₀ : GammaGroundMap D₀ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₁ : GammaGroundMap D₁ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₂ : GammaGroundMap D₂ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    (hcov : (milnorSlice D₀ h₀).carrier = (milnorSlice D₁ h₁).carrier ∪ (milnorSlice D₂ h₂).carrier)
    (hdis : Disjoint (milnorSlice D₁ h₁).carrier (milnorSlice D₂ h₂).carrier) :
    milnorOp D₀ h₀ = milnorOp D₁ h₁ + milnorOp D₂ h₂ := by
  let U := vfSetObject (milnorSlice D₀ h₀)
  let pieces : Fin 2 → _ := ![milnorSlice D₁ h₁, milnorSlice D₂ h₂]
  have hd : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hdis
    · exact hdis.symm
    · exact (hij rfl).elim
  have hc : ∀ x, x ∈ U.domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ (milnorSlice D₀ h₀).carrier ↔ _
    rw [hcov, Fin.exists_fin_two]
    rfl
  change Vol (DiamondIntegral.Section5.nativeVFClass U) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition U pieces hd hc, map_sum,
    Fin.sum_univ_two]
  rfl

private theorem mem_milnorSlice_restrict
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) (a : B) :
    a.val ∈ (milnorSlice D (h.restrict hDB)).carrier ↔
      a.val ∈ D.carrier ∧ Section2.rv 𝕌 ((h a).val 0) = Section2.rv 𝕌 tElem := by
  constructor
  · rintro ⟨d, hda, hrv⟩
    have he : (⟨d.val, hDB d.property⟩ : B) = a := Subtype.ext hda
    change Section2.rv 𝕌 ((h ⟨d.val, hDB d.property⟩).val 0) = Section2.rv 𝕌 tElem at hrv
    exact ⟨hda ▸ d.property, he ▸ hrv⟩
  · rintro ⟨ha, hrv⟩
    exact ⟨⟨a.val, ha⟩, rfl, hrv⟩

private theorem milnorSlice_restrict_carrier
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) :
    (milnorSlice D (h.restrict hDB)).carrier = (milnorSlice B h).carrier ∩ D.carrier := by
  ext x
  constructor
  · rintro ⟨d, rfl, hrv⟩
    exact ⟨⟨⟨d.val, hDB d.property⟩, rfl, hrv⟩, d.property⟩
  · rintro ⟨⟨a, rfl, hrv⟩, ha⟩
    exact (mem_milnorSlice_restrict h hDB a).mpr ⟨ha, hrv⟩

private theorem mem_zeroLocusC
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    {a : A} : a.val ∈ (zeroLocusC A φ).carrier ↔ (φ a).val 0 = 0 := by
  constructor
  · rintro ⟨b, hba, hb⟩
    have he : b = a := Subtype.ext hba
    exact he ▸ hb
  · intro ha
    exact ⟨a, rfl, ha⟩

private theorem mem_valueRestrictC
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (a : A) :
    a.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 φ) I hI).carrier ↔
      ∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ a).val 0) := by
  constructor
  · rintro ⟨b, hba, s, hs, he⟩
    have hb : (⟨b.val, b.property⟩ : A) = a := Subtype.ext hba
    exact ⟨s, hs, hb ▸ he⟩
  · rintro ⟨s, hs, he⟩
    exact ⟨⟨a.val, a.property⟩, rfl, s, hs, he⟩

private theorem zeroLocusC_disjoint_valueRestrict
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) :
    Disjoint (zeroLocusC A φ).carrier (valueRestrict (setCToS0 A) (mapCToS0 φ) I hI).carrier := by
  rw [Set.disjoint_left]
  rintro _ ⟨a, rfl, ha⟩ hI_mem
  obtain ⟨s, _, he⟩ := (mem_valueRestrictC A φ I hI a).mp hI_mem
  exact (s 0).property (by rw [he, ha, map_zero, Values.infinity_eq_zero])

private theorem tailRatCast_pos (m : ℕ+) : 0 < (m : ℚ) :=
  Nat.cast_pos.mpr m.pos

private theorem tailRatVal_zero : ratVal 0 = 1 :=
  DiamondIntegral.Section8.Hm.qpow_zero' ambient

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private theorem milnorOpC_eq_zero_add_pos
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (hpos : ∀ a : A, 1 < Values.vfValueHom ((φ a).val 0)) :
    milnorOpC A h = milnorOpZero A h φ +
      milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoi 0)
        (isRationalPolyhedralSet_ratIoi _) := by
  let V := valueRestrict (setCToS0 A) (mapCToS0 φ) (ratIoi 0) (isRationalPolyhedralSet_ratIoi _)
  have hcov : A.carrier = (zeroLocusC A φ).carrier ∪ V.carrier := by
    ext x
    constructor
    · intro hx
      let a : A := ⟨x, hx⟩
      change a.val ∈ (zeroLocusC A φ).carrier ∨ a.val ∈ V.carrier
      rw [mem_zeroLocusC A φ, mem_valueRestrictC A φ (ratIoi 0) _ a]
      by_cases ha : (φ a).val 0 = 0
      · exact Or.inl ha
      · right
        let γ : GammaU := ⟨Values.vfValueHom ((φ a).val 0), vfValueHom_ne_infinity ha⟩
        refine ⟨fun _ => γ, ?_, rfl⟩
        change ratVal 0 < γ
        rw [tailRatVal_zero]
        exact hpos a
    · rintro (hz | hv)
      · exact zeroLocusC_subset A φ hz
      · exact valueRestrict_subset (setCToS0 A) (mapCToS0 φ) (ratIoi 0) _ hv
  unfold milnorOpC milnorOpZero milnorOnValues
  refine milnorOp_eq_add_of_slice_union ?_ ?_
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier, ← Set.inter_union_distrib_left]
    change _ = (milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h))).carrier ∩
      ((zeroLocusC A φ).carrier ∪ V.carrier)
    rw [← hcov]
    exact (Set.inter_eq_left.mpr (by rintro _ ⟨a, rfl, _⟩; exact a.property)).symm
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact (zeroLocusC_disjoint_valueRestrict A φ (ratIoi 0) (isRationalPolyhedralSet_ratIoi _)).mono
      Set.inter_subset_right Set.inter_subset_right

private theorem milnorOnValues_split_pos
    (h φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (q : ℚ) (hq : 0 ≤ q) :
    milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoi 0)
        (isRationalPolyhedralSet_ratIoi _) =
      milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoc 0 q)
        (isRationalPolyhedralSet_ratIoc _ _) +
      milnorOnValues (setCToS0 A) (mapCToS0 h) (mapCToS0 φ) (ratIoi q)
        (isRationalPolyhedralSet_ratIoi _) := by
  let V := valueRestrict (setCToS0 A) (mapCToS0 φ)
  have hq' : ratVal 0 ≤ ratVal q := (DiamondIntegral.Section8.Hm.qpow_le_iff ambient).2 hq
  have hcov : (V (ratIoi 0) (isRationalPolyhedralSet_ratIoi _)).carrier =
      (V (ratIoc 0 q) (isRationalPolyhedralSet_ratIoc _ _)).carrier ∪
        (V (ratIoi q) (isRationalPolyhedralSet_ratIoi _)).carrier := by
    ext x
    constructor
    · rintro ⟨a, rfl, s, hs, he⟩
      rcases le_or_gt (s 0) (ratVal q) with hle | hlt
      · exact Or.inl ⟨a, rfl, s, ⟨hs, hle⟩, he⟩
      · exact Or.inr ⟨a, rfl, s, hlt, he⟩
    · rintro (⟨a, rfl, s, hs, he⟩ | ⟨a, rfl, s, hs, he⟩)
      · exact ⟨a, rfl, s, hs.1, he⟩
      · exact ⟨a, rfl, s, hq'.trans_lt hs, he⟩
  have hdis : Disjoint (V (ratIoc 0 q) (isRationalPolyhedralSet_ratIoc _ _)).carrier
      (V (ratIoi q) (isRationalPolyhedralSet_ratIoi _)).carrier := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, rfl, s, hs, he⟩ ht
    obtain ⟨t, ht, ht'⟩ := (mem_valueRestrictC A φ (ratIoi q) _ ⟨a.val, a.property⟩).mp ht
    have hst : s 0 = t 0 := Subtype.ext (he.trans ht'.symm)
    exact (not_lt_of_ge hs.2) (hst.symm ▸ ht)
  unfold milnorOnValues
  refine milnorOp_eq_add_of_slice_union ?_ ?_
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier, milnorSlice_restrict_carrier,
      ← Set.inter_union_distrib_left]
    apply congrArg ((milnorSlice (mixedToS (setCToS0 A)) (vfMapToS (mapCToS0 h))).carrier ∩ ·)
    exact hcov
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact hdis.mono Set.inter_subset_right Set.inter_subset_right

open DiamondIntegral.Section8.GammaCells in
private theorem ratVal_pow (q : ℚ) (b : ℕ) :
    ratVal q ^ b = ratVal ((b : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem pow_value_lt_pow_iff (m a b : ℕ+) (x y : VFU)
    (hrv : Section2.rv 𝕌 (x ^ (m : ℕ)) = Section2.rv 𝕌 tElem) :
    Values.vfValueHom (x ^ (a : ℕ)) < Values.vfValueHom (y ^ (b : ℕ)) ↔
      y = 0 ∨ ∃ s ∈ ratIoi (((a : ℚ) / b) / m), (s 0).val = Values.vfValueHom y := by
  have hvxm : Values.vfValueHom (x ^ (m : ℕ)) = Values.vfValueHom tElem := congrArg Values.vrv hrv
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow m.ne_zero, map_zero, ← Values.infinity_eq_zero] at hvxm
    exact tVal.property hvxm.symm
  let γx : GammaU := ⟨Values.vfValueHom x, vfValueHom_ne_infinity hx⟩
  have hγx_pow_m : (γx ^ (m : ℕ)).val = Values.vfValueHom (x ^ (m : ℕ)) :=
    (map_pow Values.gammaValHom γx (m : ℕ)).trans (map_pow Values.vfValueHom x (m : ℕ)).symm
  have hm : (m : ℚ) ≠ 0 := (tailRatCast_pos m).ne'
  have hb : (b : ℚ) ≠ 0 := (tailRatCast_pos b).ne'
  have hγx_eq : γx = ratVal (m : ℚ)⁻¹ := by
    apply (pow_left_strictMono (M := GammaU) m.ne_zero).injective
    change γx ^ (m : ℕ) = ratVal (m : ℚ)⁻¹ ^ (m : ℕ)
    rw [ratVal_pow, mul_inv_cancel₀ hm, ratVal_one]
    exact Subtype.ext (hγx_pow_m.trans hvxm)
  have hpow_x : (γx ^ (a : ℕ)).val = Values.vfValueHom (x ^ (a : ℕ)) :=
    (map_pow Values.gammaValHom γx (a : ℕ)).trans (map_pow Values.vfValueHom x (a : ℕ)).symm
  have hγxa : γx ^ (a : ℕ) = ratVal (((a : ℚ) / b) / m) ^ (b : ℕ) := by
    rw [hγx_eq, ratVal_pow, ratVal_pow]
    congr 1
    rw [← mul_div_assoc, mul_div_cancel₀ _ hb, div_eq_mul_inv]
  by_cases hy : y = 0
  · subst y
    rw [zero_pow b.ne_zero, map_zero, ← Values.infinity_eq_zero, ← hpow_x]
    exact iff_of_true (lt_of_le_of_ne (Values.le_infinity _) (γx ^ (a : ℕ)).property) (Or.inl rfl)
  · let γy : GammaU := ⟨Values.vfValueHom y, vfValueHom_ne_infinity hy⟩
    have hpow_y : (γy ^ (b : ℕ)).val = Values.vfValueHom (y ^ (b : ℕ)) :=
      (map_pow Values.gammaValHom γy (b : ℕ)).trans (map_pow Values.vfValueHom y (b : ℕ)).symm
    rw [← hpow_x, ← hpow_y, hγxa]
    change ratVal (((a : ℚ) / b) / m) ^ (b : ℕ) < γy ^ (b : ℕ) ↔ _
    rw [(pow_left_strictMono (M := GammaU) b.ne_zero).lt_iff_lt, or_iff_right hy]
    constructor
    · intro h
      exact ⟨fun _ => γy, h, rfl⟩
    · rintro ⟨s, hs, hval⟩
      exact (show s 0 = γy from Subtype.ext hval) ▸ hs

private theorem milnorOnSub_regionLt_eq_add
    (g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (m a b : ℕ+) :
    milnorOnSub A (powMap g m) (regionLt A g f a b) (regionLt_subset A g f a b) =
      milnorOpZero A (powMap g m) f +
        milnorOnValues (setCToS0 A) (mapCToS0 (powMap g m)) (mapCToS0 f)
          (ratIoi (((a : ℚ) / b) / m)) (isRationalPolyhedralSet_ratIoi _) := by
  unfold milnorOnSub milnorOpZero milnorOnValues
  apply milnorOp_eq_add_of_slice_union
  · ext x
    by_cases hx : x ∈ A.carrier
    · let pt : A := ⟨x, hx⟩
      let ptS : mixedToS (setCToS0 A) := ⟨x, hx⟩
      have hreg : pt.val ∈ (regionLt A g f a b).carrier ↔
          Values.vfValueHom ((g pt).val 0 ^ (a : ℕ)) < Values.vfValueHom ((f pt).val 0 ^ (b : ℕ)) := by
        constructor
        · rintro ⟨pt', hpt, h⟩
          have he : pt' = pt := Subtype.ext hpt
          simpa only [he] using h
        · intro h
          exact ⟨pt, rfl, h⟩
      change ptS.val ∈ _ ↔ ptS.val ∈ _
      simp only [Set.mem_union, mem_milnorSlice_restrict _ _ ptS]
      change (pt.val ∈ (regionLt A g f a b).carrier ∧
          Section2.rv 𝕌 ((g pt).val 0 ^ (m : ℕ)) = Section2.rv 𝕌 tElem) ↔
        (pt.val ∈ (zeroLocusC A f).carrier ∧
          Section2.rv 𝕌 ((g pt).val 0 ^ (m : ℕ)) = Section2.rv 𝕌 tElem) ∨
        (pt.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 f) (ratIoi (((a : ℚ) / b) / m))
          (isRationalPolyhedralSet_ratIoi _)).carrier ∧
          Section2.rv 𝕌 ((g pt).val 0 ^ (m : ℕ)) = Section2.rv 𝕌 tElem)
      rw [← or_and_right]
      refine and_congr_left fun hrv => ?_
      rw [hreg, mem_zeroLocusC A f, mem_valueRestrictC A f _ _ pt]
      exact pow_value_lt_pow_iff m a b ((g pt).val 0) ((f pt).val 0) hrv
    · rw [Set.mem_union]
      refine iff_of_false ?_ ?_
      · rintro ⟨z, hz, _⟩
        exact hx (hz ▸ regionLt_subset A g f a b z.property)
      · rintro (⟨z, hz, _⟩ | ⟨z, hz, _⟩)
        · exact hx (hz ▸ zeroLocusC_subset A f z.property)
        · exact hx (hz ▸ valueRestrict_subset _ _ _ (isRationalPolyhedralSet_ratIoi _) z.property)
  · rw [milnorSlice_restrict_carrier, milnorSlice_restrict_carrier]
    exact (zeroLocusC_disjoint_valueRestrict A f _ (isRationalPolyhedralSet_ratIoi _)).mono
      Set.inter_subset_right Set.inter_subset_right

private theorem milnorOnValues_congr
    {D : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0)}
    {h φ : GammaGroundMap D
      (GammaGroundDefSet.univ ambient.hc S0_base (rawVFSpace (M := 𝕌) 1))}
    {I J : Set (Fin 1 → GammaU)} {hI : IsRationalPolyhedralSet I}
    (hJ : IsRationalPolyhedralSet J) (hIJ : I = J) :
    milnorOnValues D h φ I hI = milnorOnValues D h φ J hJ := by
  subst J
  rfl

private theorem ratIoi_pos {q : ℚ} (hq : 0 ≤ q) : ∀ s ∈ ratIoi q, 1 < s 0 := by
  intro s hs
  have h : ratVal 0 ≤ ratVal q := (DiamondIntegral.Section8.Hm.qpow_le_iff ambient).2 hq
  rw [tailRatVal_zero] at h
  exact h.trans_lt hs

private theorem inverseWalls_pos {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) :
    ∀ t ∈ W.image (·⁻¹), 0 < t := by
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp ht
  exact inv_pos.mpr (hW w hw)

private theorem constantOffInverseWalls {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) :
    ConstantOffWalls (W.image (·⁻¹)) (fun t => F t⁻¹) := by
  intro t t' ht ht' htW ht'W hside
  have ht_inv : t⁻¹ ∉ W := fun h => htW (by simpa using Finset.mem_image_of_mem (·⁻¹) h)
  have ht'_inv : t'⁻¹ ∉ W := fun h => ht'W (by simpa using Finset.mem_image_of_mem (·⁻¹) h)
  refine hF t⁻¹ t'⁻¹ (inv_pos.mpr ht) (inv_pos.mpr ht') ht_inv ht'_inv fun w hw => ?_
  have hwinv : w⁻¹ ∈ W.image (·⁻¹) := Finset.mem_image_of_mem (·⁻¹) hw
  have hne : t ≠ w⁻¹ := fun h => htW (h ▸ hwinv)
  have hne' : t' ≠ w⁻¹ := fun h => ht'W (h ▸ hwinv)
  have hlt : t < w⁻¹ ↔ t' < w⁻¹ := hside w⁻¹ hwinv
  rw [inv_lt_comm₀ ht (hW w hw), inv_lt_comm₀ ht' (hW w hw)]
  constructor
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mpr (not_lt.mpr h.le))) hne'.symm
  · intro h
    exact lt_of_le_of_ne (le_of_not_gt (mt hlt.mp (not_lt.mpr h.le))) hne.symm

private theorem sum_inverseWallJumps {W S : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) (hS : S ⊆ W)
    {F : ℚ → KMuHatVar} (hF : ConstantOffWalls W F) :
    ∑ t ∈ S.image (·⁻¹), (F t⁻¹ - leftLimit (fun t => F t⁻¹) t) =
      ∑ w ∈ S, (F w - rightLimit F w) := by
  rw [Finset.sum_image inv_injective.injOn]
  exact Finset.sum_congr rfl fun w hw => by
    rw [inv_inv, leftLimit_comp_inv hW hF (hW w (hS hw))]

/-- **Lemma 2.5, first identity (tails).** For a positive integer `m`, a slope `q = p/r ∈ ℚ⁺`, and
a finite set `W ⊆ ℚ⁺` off which `A_G` is constant,
`𝒮_{G^m}([A^+_q]) = 𝒮_{G^m}([Z_F]) + ∑_{w > q} R_m J_G(w)`. -/
theorem lemma_2_5_g (m p r : ℕ+) {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (pairSliceG A G F)) :
    milnorOnSub A (powMap G m) (regionPlus A G F p r) (regionPlus_subset A G F p r) =
      milnorOpZero A (powMap G m) F +
        ∑ w ∈ W.filter (fun w => (p : ℚ) / r < w), Rm m (pairJumpG A G F w) := by
  have hconstS : ConstantOffWalls W (sliceG (setCToS0 A) (mapCToS0 G) (mapCToS0 F)) :=
    (constantOffWalls_congr_pos fun _ hs => pairSliceG_eq_sliceG A G F hs).mp hconst
  have hscale : scaleSet m (ratIoi (((p : ℚ) / r) / m)) = ratIoi ((p : ℚ) / r) := by
    rw [scaleSet_ratIoi, mul_div_cancel₀ _ (tailRatCast_pos m).ne']
  have hq_nonneg : 0 ≤ (p : ℚ) / r :=
    div_nonneg (tailRatCast_pos p).le (tailRatCast_pos r).le
  have hint := (proposition_5_1_b (setCToS0 A) (mapCToS0 G) (mapCToS0 F) W hW).1 hconstS
    (ratIoi ((p : ℚ) / r)) (isRationalPolyhedralSet_ratIoi _) (ratIoi_pos hq_nonneg)
  change milnorOnSub A (powMap G m) (regionLt A G F p r) (regionLt_subset A G F p r) = _
  rw [milnorOnSub_regionLt_eq_add A G F m p r, lemma_6_1_one,
    milnorOnValues_congr (isRationalPolyhedralSet_ratIoi _) hscale, hint,
    stepIntegral_ratIoi hW hconstS hq_nonneg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  exact congrArg (Rm m) (pairJumpG_eq_jumpG A G F (hW w (Finset.mem_filter.mp hw).1)).symm

/-- **Lemma 2.5, second identity (tails).** For a pair `(A, G, F)`, a positive integer `m`, a slope
`q = p/r ∈ ℚ⁺`, and a finite set `W ⊆ ℚ⁺` off which `A_F` is constant,
`𝒮_{F^m}([A^-_q]) = 𝒮_{F^m}([A]) − ∑_{w ≥ q} R_m J_F(w)`. -/
theorem lemma_2_5_f (hP : IsPair A G F) (m p r : ℕ+) {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (pairSliceF A G F)) :
    milnorOnSub A (powMap F m) (regionMinus A G F p r) (regionMinus_subset A G F p r) =
      milnorOpC A (powMap F m) -
        ∑ w ∈ W.filter (fun w => (p : ℚ) / r ≤ w), Rm m (pairJumpF A G F w) := by
  have hconstS : ConstantOffWalls W (sliceF (setCToS0 A) (mapCToS0 G) (mapCToS0 F)) :=
    (constantOffWalls_congr_pos fun _ hs => pairSliceF_eq_sliceF A G F hs).mp hconst
  have hsub : milnorOnSub A (powMap F m) (regionMinus A G F p r) (regionMinus_subset A G F p r) =
      milnorOpC A (powMap F m) -
        milnorOnValues (setCToS0 A) (mapCToS0 (powMap F m)) (mapCToS0 G)
          (ratIoc 0 (((r : ℚ) / p) / m)) (isRationalPolyhedralSet_ratIoc _ _) := by
    have hq_nonneg : 0 ≤ ((r : ℚ) / p) / m :=
      div_nonneg (div_nonneg (tailRatCast_pos r).le (tailRatCast_pos p).le) (tailRatCast_pos m).le
    change milnorOnSub A (powMap F m) (regionLt A F G r p) (regionLt_subset A F G r p) = _
    rw [milnorOnSub_regionLt_eq_add A F G m r p,
      milnorOpC_eq_zero_add_pos A (powMap F m) G hP.1,
      milnorOnValues_split_pos A (powMap F m) G _ hq_nonneg]
    abel
  have hscale : scaleSet m (ratIoc 0 (((r : ℚ) / p) / m)) = ratIoc 0 ((r : ℚ) / p) := by
    rw [scaleSet_ratIoc, mul_zero, mul_div_cancel₀ _ (tailRatCast_pos m).ne']
  have hpos : ∀ s ∈ ratIoc 0 ((r : ℚ) / p), 1 < s 0 := by
    intro s hs
    change ratVal 0 < s 0 ∧ s 0 ≤ ratVal ((r : ℚ) / p) at hs
    simpa only [tailRatVal_zero] using hs.1
  have hint := (proposition_5_1_b (setCToS0 A) (mapCToS0 G) (mapCToS0 F) W hW).2 hconstS
    (ratIoc 0 ((r : ℚ) / p)) (isRationalPolyhedralSet_ratIoc _ _) hpos
  have hfun := funext (sliceFTilde_eq_sliceF_inv (setCToS0 A) (mapCToS0 G) (mapCToS0 F))
  have hq := div_pos (tailRatCast_pos r) (tailRatCast_pos p)
  have hfilter : W.filter (fun w => w⁻¹ ≤ (r : ℚ) / p) =
      W.filter (fun w => (p : ℚ) / r ≤ w) := by
    ext w
    simp only [Finset.mem_filter]
    exact and_congr_right fun hw => by
      rw [inv_le_comm₀ (hW w hw) hq, inv_div]
  rw [hsub, lemma_6_1_one,
    milnorOnValues_congr (isRationalPolyhedralSet_ratIoc _ _) hscale, hint, hfun,
    stepIntegral_ratIoc (inverseWalls_pos hW) (constantOffInverseWalls hW hconstS) hq,
    Finset.filter_image, hfilter,
    sum_inverseWallJumps hW (Finset.filter_subset _ _) hconstS, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun w hw => ?_
  exact congrArg (Rm m) (pairJumpF_eq_jumpF A G F (hW w (Finset.mem_filter.mp hw).1)).symm

/-- **Lemma 2.5 (tails).** Suppose that `(A, G, F)` is a pair, `m` is a positive integer,
`q = p/r ∈ ℚ⁺`, and `W ⊆ ℚ⁺` is a finite set off which `A_G` and `A_F` are constant (for instance
`W_sl` of Lemma 2.3). Then

* `𝒮_{G^m}([A^+_q]) = 𝒮_{G^m}([Z_F]) + ∑_{w > q} R_m J_G(w)`,
* `𝒮_{F^m}([A^-_q]) = 𝒮_{F^m}([A]) − ∑_{w ≥ q} R_m J_F(w)`. -/
theorem lemma_2_5 (hP : IsPair A G F) (m p r : ℕ+) {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hG : ConstantOffWalls W (pairSliceG A G F)) (hF : ConstantOffWalls W (pairSliceF A G F)) :
    milnorOnSub A (powMap G m) (regionPlus A G F p r) (regionPlus_subset A G F p r) =
        milnorOpZero A (powMap G m) F +
          ∑ w ∈ W.filter (fun w => (p : ℚ) / r < w), Rm m (pairJumpG A G F w) ∧
      milnorOnSub A (powMap F m) (regionMinus A G F p r) (regionMinus_subset A G F p r) =
        milnorOpC A (powMap F m) -
          ∑ w ∈ W.filter (fun w => (p : ℚ) / r ≤ w), Rm m (pairJumpF A G F w) :=
  ⟨lemma_2_5_g A G F m p r hW hG, lemma_2_5_f A G F hP m p r hW hF⟩

end NewtonTree.Section2
