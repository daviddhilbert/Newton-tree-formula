import NewtonTreeSection2.Basic

/-! # Section 2: the slice functions of a pair, their jumps, and sets of walls

Throughout, `A ⊆ VF^n` is a set definable over `ℂ` and `G, F : A → VF` are maps definable over `ℂ`.

* Definition 2.2 (1), the two coordinate functions: `pairSliceG A G F = A_G = 𝒜^{(1, 0)}`,
  `pairSliceF A G F = A_F = 𝒜^{(0, 1)}`, and `pairSliceFTilde A G F t = Ã_F(t) = A_F(1/t)`.
* Definition 2.2 (2): cells, values on cells and the integrals `∫_I A(s) dχ_b(s)` are those of
  [TS] Section 5.1 (`ConstantOffWalls`, `cellReps`, `posCell`, `stepIntegral`); nothing new is
  defined for them.
* Definition 2.2 (3), the jumps: `pairJumpG A G F w = J_G(w) = A_G(w) − A_G(w⁻)` and
  `pairJumpF A G F w = J_F(w) = A_F(w) − A_F(w⁺)`, with the one-sided values `leftLimit`,
  `rightLimit` of [TS].
* The remark after Definition 2.2: on the Milnor fiber of `G` the value of `G` is `1`, so for `s > 0`
  the class `A_G(s)` is `𝒮_G([A ∩ {v(F) = s}])`, the slice function `sliceG` of [TS] for `A`, `G`, `F`
  regarded over `𝕊₀`; likewise `A_F(s) = 𝒮_F([A ∩ {v(G) = 1/s}])` is `sliceF`
  (`pairSliceG_eq_sliceG`, `pairSliceF_eq_sliceF`, `pairSliceFTilde_eq_sliceFTilde`), and the
  jumps are those of [TS] (`pairJumpG_eq_jumpG`, `pairJumpF_eq_jumpF`).
* `IsMonoWallSet A G F W`: `W` is a finite subset of `ℚ⁺` off which every monomial slice function
  `𝒜^{(i, j)}`, `(i, j) ≠ (0, 0)`, is constant (the property of the set `W_sl` in Lemma 2.3 (a)). -/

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

/-! ## Values of monomials -/

/-- The value of the monomial `G^i F^j` at a point of `A`. -/
theorem compMap_monomial_apply (i j : ℕ) (a : A) :
    (compMap (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) G F a).val 0 =
      (G a).val 0 ^ i * (F a).val 0 ^ j := by
  rw [compMap_apply, cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]

/-! ## Definition 2.2: the coordinate slice functions and the jumps -/

/-- **Definition 2.2 (1), `A_G`.** The slice function `A_G = 𝒜^{(1, 0)}` of `G`. -/
def pairSliceG (s : ℚ) : KMuHatVar := sliceMono A G F 1 0 s

/-- **Definition 2.2 (1), `A_F`.** The slice function `A_F = 𝒜^{(0, 1)}` of `F`. -/
def pairSliceF (s : ℚ) : KMuHatVar := sliceMono A G F 0 1 s

/-- **Definition 2.2 (1), `Ã_F`.** The function `Ã_F(t) = A_F(1/t)`. -/
def pairSliceFTilde (t : ℚ) : KMuHatVar := sliceMono A G F 0 1 t⁻¹

/-- **Definition 2.2 (3), `J_G`.** The jump `J_G(w) = A_G(w) − A_G(w⁻)` of `A_G` at `w`, where
`A_G(w⁻)` is the value of `A_G` on the open interval immediately to the left of `w`. -/
def pairJumpG (w : ℚ) : KMuHatVar := pairSliceG A G F w - leftLimit (pairSliceG A G F) w

/-- **Definition 2.2 (3), `J_F`.** The jump `J_F(w) = A_F(w) − A_F(w⁺)` of `A_F` at `w`, where
`A_F(w⁺)` is the value of `A_F` on the open interval immediately to the right of `w`. -/
def pairJumpF (w : ℚ) : KMuHatVar := pairSliceF A G F w - rightLimit (pairSliceF A G F) w

/-! ## Comparison with the slice functions of [TS] -/

private theorem milnorOp_eq_of_slice_carrier_eq
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    {h₁ : GammaGroundMap D₁ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    {h₂ : GammaGroundMap D₂ (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1))}
    (hslice : (milnorSlice D₁ h₁).carrier = (milnorSlice D₂ h₂).carrier) :
    milnorOp D₁ h₁ = milnorOp D₂ h₂ := by
  unfold milnorOp VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq hslice)

private theorem ratVal_one_val : (ratVal 1).val = Values.vfValueHom tElem := by
  rw [ratVal_one]
  exact DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient

open DiamondIntegral.Section8.GammaCells in
private theorem ratVal_pow (q : ℚ) (b : ℕ) :
    ratVal q ^ b = ratVal ((b : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem slopeRay_of_fst_eq_one {s : ℚ} (hs : 0 < s) (γ : GammaU) :
    γ ^ s.den = ratVal 1 ^ s.num.natAbs ↔ γ = ratVal s := by
  have hnum_int : (s.num.natAbs : ℤ) = s.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hs).le
  have hmul : (s.den : ℚ) * s = (s.num.natAbs : ℚ) := by
    have hnum_q : ((s.num.natAbs : ℕ) : ℚ) = (s.num : ℚ) := by
      rw [← Int.cast_natCast, hnum_int]
    have hden_ne : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
    calc (s.den : ℚ) * s
        = (s.den : ℚ) * ((s.num : ℚ) / (s.den : ℚ)) := by rw [Rat.num_div_den]
      _ = (s.num : ℚ) := mul_div_cancel₀ _ hden_ne
      _ = (s.num.natAbs : ℚ) := hnum_q.symm
  have hrhs : ratVal 1 ^ s.num.natAbs = ratVal s ^ s.den := by
    rw [ratVal_pow, mul_one, ratVal_pow, hmul]
  rw [hrhs]
  exact (pow_left_strictMono (M := GammaU) s.den_nz).injective.eq_iff

private theorem slopeRay_of_snd_eq_one {s : ℚ} (hs : 0 < s) (γ : GammaU) :
    ratVal 1 ^ s.den = γ ^ s.num.natAbs ↔ γ = ratVal s⁻¹ := by
  have hnum_pos : 0 < s.num := Rat.num_pos.mpr hs
  have hnum_ne : s.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnum_pos.ne'
  have hnum_int : (s.num.natAbs : ℤ) = s.num := Int.natAbs_of_nonneg hnum_pos.le
  have hmul : ((s.num.natAbs : ℕ) : ℚ) * s⁻¹ = (s.den : ℚ) := by
    have hnum_q : ((s.num.natAbs : ℕ) : ℚ) = (s.num : ℚ) := by
      rw [← Int.cast_natCast, hnum_int]
    have hnum_ne' : (s.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum_pos.ne'
    calc ((s.num.natAbs : ℕ) : ℚ) * s⁻¹
        = (s.num : ℚ) * ((s.num : ℚ) / (s.den : ℚ))⁻¹ := by rw [hnum_q, Rat.num_div_den]
      _ = (s.num : ℚ) * ((s.den : ℚ) / (s.num : ℚ)) := by rw [inv_div]
      _ = (s.den : ℚ) := mul_div_cancel₀ _ hnum_ne'
  have hlhs : ratVal 1 ^ s.den = ratVal s⁻¹ ^ s.num.natAbs := by
    rw [ratVal_pow, mul_one, ratVal_pow, hmul]
  rw [hlhs, eq_comm]
  exact (pow_left_strictMono (M := GammaU) hnum_ne).injective.eq_iff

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

private theorem mem_valueRestrictTuple_pair (s : ℚ) (a : A) :
    a.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (slopeRay s) (isRationalPolyhedralSet_slopeRay s)).carrier ↔
      ∃ t ∈ slopeRay s, (t 0).val = Values.vfValueHom ((G a).val 0) ∧
        (t 1).val = Values.vfValueHom ((F a).val 0) := by
  constructor
  · rintro ⟨b, hba, t, ht, hval⟩
    have hb : (⟨b.val, b.property⟩ : A) = a := Subtype.ext hba
    refine ⟨t, ht, ?_, ?_⟩
    · have h0 := hval 0
      change (t 0).val = Values.vfValueHom ((G ⟨b.val, b.property⟩).val 0) at h0
      exact hb ▸ h0
    · have h1 := hval 1
      change (t 1).val = Values.vfValueHom ((F ⟨b.val, b.property⟩).val 0) at h1
      exact hb ▸ h1
  · rintro ⟨t, ht, h0, h1⟩
    refine ⟨⟨a.val, a.property⟩, rfl, t, ht, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1

private theorem mem_valueRestrict_ratPoint
    (φ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (q : ℚ) (a : A) :
    a.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 φ)
      (ratPoint q) (isRationalPolyhedralSet_ratPoint q)).carrier ↔
      (ratVal q).val = Values.vfValueHom ((φ a).val 0) := by
  constructor
  · rintro ⟨b, hba, u, hu, hval⟩
    have hb : (⟨b.val, b.property⟩ : A) = a := Subtype.ext hba
    have hu0 : u 0 = ratVal q := hu
    rw [← hu0]
    exact hb ▸ hval
  · intro hval
    exact ⟨⟨a.val, a.property⟩, rfl, fun _ => ratVal q, rfl, hval⟩

/-- For `s > 0`, `A_G(s)` is the class of the part of the Milnor fiber of `G` on which
`v(F) = s` (the slice function `sliceG` of [TS], for `A`, `G`, `F` regarded over `𝕊₀`): on the
Milnor fiber of `G` the value of `G` is `1`. -/
theorem pairSliceG_eq_sliceG {s : ℚ} (hs : 0 < s) :
    pairSliceG A G F s = sliceG (setCToS0 A) (mapCToS0 G) (mapCToS0 F) s := by
  unfold pairSliceG sliceMono milnorOnValuesTuple sliceG milnorOnValues
  refine milnorOp_eq_of_slice_carrier_eq ?_
  ext x
  by_cases hx : x ∈ A.carrier
  · let a : A := ⟨x, hx⟩
    let aS : mixedToS (setCToS0 A) := ⟨x, hx⟩
    change aS.val ∈ _ ↔ aS.val ∈ _
    rw [mem_milnorSlice_restrict _ _ aS, mem_milnorSlice_restrict _ _ aS]
    have hval :
        (vfMapToS (mapCToS0 (compMap (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0) G F)) aS).val 0 =
          (G a).val 0 := by
      change (compMap (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 0) G F a).val 0 = (G a).val 0
      rw [compMap_monomial_apply, pow_one, pow_zero, mul_one]
    rw [hval]
    change (a.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
        (slopeRay s) (isRationalPolyhedralSet_slopeRay s)).carrier ∧
        Section2.rv 𝕌 ((G a).val 0) = Section2.rv 𝕌 tElem) ↔
      (a.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 F)
        (ratPoint s) (isRationalPolyhedralSet_ratPoint s)).carrier ∧
        Section2.rv 𝕌 ((G a).val 0) = Section2.rv 𝕌 tElem)
    rw [mem_valueRestrictTuple_pair A G F s a, mem_valueRestrict_ratPoint A F s a]
    constructor
    · rintro ⟨⟨t, ht, h0, h1⟩, hrv⟩
      refine ⟨?_, hrv⟩
      have hvG : Values.vfValueHom ((G a).val 0) = Values.vfValueHom tElem := congrArg Values.vrv hrv
      have ht0 : t 0 = ratVal 1 := Subtype.ext (h0.trans (hvG.trans ratVal_one_val.symm))
      have ht1 : t 1 = ratVal s := (slopeRay_of_fst_eq_one hs (t 1)).mp (ht0 ▸ ht)
      rw [← ht1]
      exact h1
    · rintro ⟨hF, hrv⟩
      refine ⟨⟨![ratVal 1, ratVal s], ?_, ?_, ?_⟩, hrv⟩
      · exact (slopeRay_of_fst_eq_one hs (ratVal s)).mpr rfl
      · have hvG : Values.vfValueHom ((G a).val 0) = Values.vfValueHom tElem := congrArg Values.vrv hrv
        exact ratVal_one_val.trans hvG.symm
      · exact hF
  · refine iff_of_false ?_ ?_
    · rintro ⟨d, rfl, _⟩
      exact hx (valueRestrictTuple_subset _ _ _ (isRationalPolyhedralSet_slopeRay s) d.property)
    · rintro ⟨d, rfl, _⟩
      exact hx (valueRestrict_subset _ _ _ (isRationalPolyhedralSet_ratPoint s) d.property)

/-- For `s > 0`, `A_F(s)` is the class of the part of the Milnor fiber of `F` on which
`v(G) = 1/s` (the slice function `sliceF` of [TS]): on the Milnor fiber of `F` the value of `F` is
`1`. -/
theorem pairSliceF_eq_sliceF {s : ℚ} (hs : 0 < s) :
    pairSliceF A G F s = sliceF (setCToS0 A) (mapCToS0 G) (mapCToS0 F) s := by
  unfold pairSliceF sliceMono milnorOnValuesTuple sliceF milnorOnValues
  refine milnorOp_eq_of_slice_carrier_eq ?_
  ext x
  by_cases hx : x ∈ A.carrier
  · let a : A := ⟨x, hx⟩
    let aS : mixedToS (setCToS0 A) := ⟨x, hx⟩
    change aS.val ∈ _ ↔ aS.val ∈ _
    rw [mem_milnorSlice_restrict _ _ aS, mem_milnorSlice_restrict _ _ aS]
    have hval :
        (vfMapToS (mapCToS0 (compMap (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1) G F)) aS).val 0 =
          (F a).val 0 := by
      change (compMap (MvPolynomial.X 0 ^ 0 * MvPolynomial.X 1 ^ 1) G F a).val 0 = (F a).val 0
      rw [compMap_monomial_apply, pow_zero, pow_one, one_mul]
    rw [hval]
    change (a.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
        (slopeRay s) (isRationalPolyhedralSet_slopeRay s)).carrier ∧
        Section2.rv 𝕌 ((F a).val 0) = Section2.rv 𝕌 tElem) ↔
      (a.val ∈ (valueRestrict (setCToS0 A) (mapCToS0 G)
        (ratPoint s⁻¹) (isRationalPolyhedralSet_ratPoint s⁻¹)).carrier ∧
        Section2.rv 𝕌 ((F a).val 0) = Section2.rv 𝕌 tElem)
    rw [mem_valueRestrictTuple_pair A G F s a, mem_valueRestrict_ratPoint A G s⁻¹ a]
    constructor
    · rintro ⟨⟨t, ht, h0, h1⟩, hrv⟩
      refine ⟨?_, hrv⟩
      have hvF : Values.vfValueHom ((F a).val 0) = Values.vfValueHom tElem := congrArg Values.vrv hrv
      have ht1 : t 1 = ratVal 1 := Subtype.ext (h1.trans (hvF.trans ratVal_one_val.symm))
      have ht0 : t 0 = ratVal s⁻¹ := (slopeRay_of_snd_eq_one hs (t 0)).mp (ht1 ▸ ht)
      rw [← ht0]
      exact h0
    · rintro ⟨hG, hrv⟩
      refine ⟨⟨![ratVal s⁻¹, ratVal 1], ?_, ?_, ?_⟩, hrv⟩
      · exact (slopeRay_of_snd_eq_one hs (ratVal s⁻¹)).mpr rfl
      · exact hG
      · have hvF : Values.vfValueHom ((F a).val 0) = Values.vfValueHom tElem := congrArg Values.vrv hrv
        exact ratVal_one_val.trans hvF.symm
  · refine iff_of_false ?_ ?_
    · rintro ⟨d, rfl, _⟩
      exact hx (valueRestrictTuple_subset _ _ _ (isRationalPolyhedralSet_slopeRay s) d.property)
    · rintro ⟨d, rfl, _⟩
      exact hx (valueRestrict_subset _ _ _ (isRationalPolyhedralSet_ratPoint s⁻¹) d.property)

/-- For `t > 0`, `Ã_F(t)` is the class of the part of the Milnor fiber of `F` on which `v(G) = t`
(the function `sliceFTilde` of [TS]). -/
theorem pairSliceFTilde_eq_sliceFTilde {t : ℚ} (ht : 0 < t) :
    pairSliceFTilde A G F t = sliceFTilde (setCToS0 A) (mapCToS0 G) (mapCToS0 F) t := by
  rw [sliceFTilde_eq_sliceF_inv]
  exact pairSliceF_eq_sliceF A G F (inv_pos.mpr ht)

private theorem leftLimit_congr_pos {f g : ℚ → KMuHatVar}
    (h : ∀ s : ℚ, 0 < s → f s = g s) {w : ℚ} (hw : 0 < w) :
    leftLimit f w = leftLimit g w := by
  have hiff :
      (∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w - ε < s → s < w → f s = c) ↔
        (∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w - ε < s → s < w → g s = c) := by
    constructor
    · rintro ⟨c, ε, hε, hf⟩
      refine ⟨c, min ε w, lt_min hε hw, fun s h1 h2 => ?_⟩
      have hmin_le_ε : min ε w ≤ ε := min_le_left _ _
      have hmin_le_w : min ε w ≤ w := min_le_right _ _
      rw [← h s (by linarith)]
      exact hf s (by linarith) h2
    · rintro ⟨c, ε, hε, hg⟩
      refine ⟨c, min ε w, lt_min hε hw, fun s h1 h2 => ?_⟩
      have hmin_le_ε : min ε w ≤ ε := min_le_left _ _
      have hmin_le_w : min ε w ≤ w := min_le_right _ _
      rw [h s (by linarith)]
      exact hg s (by linarith) h2
  unfold leftLimit
  by_cases hf : ∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w - ε < s → s < w → f s = c
  · have hg := hiff.mp hf
    rw [dite_eq_left hf, dite_eq_left hg]
    obtain ⟨ε₁, hε₁, hf₁⟩ := hf.choose_spec
    obtain ⟨ε₂, hε₂, hg₂⟩ := hg.choose_spec
    let δ := min (min ε₁ ε₂) w / 2
    have hmin_pos : 0 < min (min ε₁ ε₂) w := lt_min (lt_min hε₁ hε₂) hw
    have hmin_le_1 : min (min ε₁ ε₂) w ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hmin_le_2 : min (min ε₁ ε₂) w ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
    have hmin_le_w : min (min ε₁ ε₂) w ≤ w := min_le_right _ _
    have h1 := hf₁ (w - δ) (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    have h2 := hg₂ (w - δ) (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    have hfg := h (w - δ) (by dsimp only [δ]; linarith)
    exact h1.symm.trans (hfg.trans h2)
  · rw [dite_eq_right hf, dite_eq_right (mt hiff.mpr hf)]

private theorem rightLimit_congr_pos {f g : ℚ → KMuHatVar}
    (h : ∀ s : ℚ, 0 < s → f s = g s) {w : ℚ} (hw : 0 ≤ w) :
    rightLimit f w = rightLimit g w := by
  have hiff :
      (∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w < s → s < w + ε → f s = c) ↔
        (∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w < s → s < w + ε → g s = c) := by
    constructor
    · rintro ⟨c, ε, hε, hf⟩
      refine ⟨c, ε, hε, fun s h1 h2 => ?_⟩
      rw [← h s (lt_of_le_of_lt hw h1)]
      exact hf s h1 h2
    · rintro ⟨c, ε, hε, hg⟩
      refine ⟨c, ε, hε, fun s h1 h2 => ?_⟩
      rw [h s (lt_of_le_of_lt hw h1)]
      exact hg s h1 h2
  unfold rightLimit
  by_cases hf : ∃ c : KMuHatVar, ∃ ε : ℚ, 0 < ε ∧ ∀ s : ℚ, w < s → s < w + ε → f s = c
  · have hg := hiff.mp hf
    rw [dite_eq_left hf, dite_eq_left hg]
    obtain ⟨ε₁, hε₁, hf₁⟩ := hf.choose_spec
    obtain ⟨ε₂, hε₂, hg₂⟩ := hg.choose_spec
    let δ := min ε₁ ε₂ / 2
    have hmin_pos : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
    have hmin_le_1 : min ε₁ ε₂ ≤ ε₁ := min_le_left _ _
    have hmin_le_2 : min ε₁ ε₂ ≤ ε₂ := min_le_right _ _
    have h1 := hf₁ (w + δ) (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    have h2 := hg₂ (w + δ) (by dsimp only [δ]; linarith) (by dsimp only [δ]; linarith)
    have hfg := h (w + δ) (by dsimp only [δ]; linarith)
    exact h1.symm.trans (hfg.trans h2)
  · rw [dite_eq_right hf, dite_eq_right (mt hiff.mpr hf)]

/-- For `w > 0`, the jump `J_G(w)` is the jump `jumpG` of [TS]. -/
theorem pairJumpG_eq_jumpG {w : ℚ} (hw : 0 < w) :
    pairJumpG A G F w = jumpG (setCToS0 A) (mapCToS0 G) (mapCToS0 F) w := by
  unfold pairJumpG jumpG
  rw [pairSliceG_eq_sliceG A G F hw,
    leftLimit_congr_pos (fun _ hs => pairSliceG_eq_sliceG A G F hs) hw]

/-- For `w > 0`, the jump `J_F(w)` is the jump `jumpF` of [TS]. -/
theorem pairJumpF_eq_jumpF {w : ℚ} (hw : 0 < w) :
    pairJumpF A G F w = jumpF (setCToS0 A) (mapCToS0 G) (mapCToS0 F) w := by
  unfold pairJumpF jumpF
  rw [pairSliceF_eq_sliceF A G F hw,
    rightLimit_congr_pos (fun _ hs => pairSliceF_eq_sliceF A G F hs) hw.le]

/-! ## Sets of walls -/

/-- Constancy off a set of walls only depends on the values at positive rationals. -/
theorem constantOffWalls_congr_pos {X : Type*} {W : Finset ℚ} {f g : ℚ → X}
    (h : ∀ s : ℚ, 0 < s → f s = g s) : ConstantOffWalls W f ↔ ConstantOffWalls W g := by
  constructor
  · intro hf s s' hs hs' hsW hs'W hside
    rw [← h s hs, ← h s' hs']
    exact hf s s' hs hs' hsW hs'W hside
  · intro hg s s' hs hs' hsW hs'W hside
    rw [h s hs, h s' hs']
    exact hg s s' hs hs' hsW hs'W hside

/-- `W` is a set of walls of all the monomial slice functions: a finite subset of `ℚ⁺` such that, for
every `(i, j) ∈ ℕ² ∖ {(0, 0)}`, the function `𝒜^{(i, j)}` is constant on the rational points of each
open interval between consecutive points of `{0} ∪ W ∪ {∞}` (the property of `W_sl` in
Lemma 2.3 (a)). -/
def IsMonoWallSet (W : Finset ℚ) : Prop :=
  (∀ w ∈ W, 0 < w) ∧ ∀ i j : ℕ, (i, j) ≠ (0, 0) → ConstantOffWalls W (sliceMono A G F i j)

/-- A set of walls of all the monomial slice functions is a set of walls of the slice functions of
[TS] for `A`, `G`, `F` regarded over `𝕊₀` (Proposition 5.1 (a) of [TS]). -/
theorem IsMonoWallSet.isSliceWallSet {W : Finset ℚ} (hW : IsMonoWallSet A G F W) :
    IsSliceWallSet (setCToS0 A) (mapCToS0 G) (mapCToS0 F) W := by
  refine ⟨hW.1, ?_, ?_⟩
  · exact (constantOffWalls_congr_pos fun _ hs => pairSliceG_eq_sliceG A G F hs).mp
      (hW.2 1 0 (by simp))
  · exact (constantOffWalls_congr_pos fun _ hs => pairSliceF_eq_sliceF A G F hs).mp
      (hW.2 0 1 (by simp))

private theorem exists_nhd_const_of_not_mem {W : Finset ℚ} {w : ℚ} (hw : 0 < w) (hwW : w ∉ W) :
    ∃ ε : ℚ, 0 < ε ∧ ε < w ∧ (∀ v ∈ W, ε < |v - w|) ∧
      (∀ {X : Type*} {F : ℚ → X}, ConstantOffWalls W F → ∀ s : ℚ, |s - w| ≤ ε → F s = F w) := by
  let D : Finset ℚ := insert w (W.image (fun v => |v - w|))
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  have hDpos : ∀ d ∈ D, 0 < d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd'
    · exact hw
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hd'
      have hne : v ≠ w := fun h => hwW (h ▸ hv)
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
  let m := D.min' hDne
  have hm_pos : 0 < m := hDpos m (Finset.min'_mem D hDne)
  have hm_le_w : m ≤ w := Finset.min'_le D w (Finset.mem_insert_self _ _)
  refine ⟨m / 2, by linarith, by linarith, ?_, ?_⟩
  · intro v hv
    have hm_le : m ≤ |v - w| :=
      Finset.min'_le D |v - w| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
    linarith
  · intro X F hF s hs
    have hsw : |s - w| < w := by linarith
    have hspos : 0 < s := by
      have := (abs_lt.mp hsw).1
      linarith
    have hsW : s ∉ W := by
      intro hmem
      have hm_le : m ≤ |s - w| :=
        Finset.min'_le D |s - w| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hmem))
      linarith
    refine hF s w hspos hw hsW hwW fun v hv => ?_
    have hm_le : m ≤ |v - w| :=
      Finset.min'_le D |v - w| (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
    have hlt_abs : |s - w| < |v - w| := by linarith
    have hne : v ≠ w := fun h => hwW (h ▸ hv)
    rcases lt_or_gt_of_ne hne with hvw | hwv
    · have habs : |v - w| = w - v := by
        rw [abs_of_neg (sub_neg.mpr hvw), neg_sub]
      have hs1 := (abs_lt.mp (habs ▸ hlt_abs)).1
      have hvs : v < s := by linarith
      simp [not_lt.mpr hvs.le, not_lt.mpr hvw.le]
    · have habs : |v - w| = v - w := abs_of_pos (sub_pos.mpr hwv)
      have hs2 := (abs_lt.mp (habs ▸ hlt_abs)).2
      have hsv : s < v := by linarith
      simp [hsv, hwv]

/-- The jump `J_G(w)` vanishes at every `w > 0` off a set of walls of `A_G`. -/
theorem pairJumpG_eq_zero_of_not_mem {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (pairSliceG A G F)) {w : ℚ} (hw : 0 < w) (hwW : w ∉ W) :
    pairJumpG A G F w = 0 := by
  have _ := hW
  obtain ⟨ε, hε0, hεw, hgap, hnhd⟩ := exists_nhd_const_of_not_mem hw hwW
  unfold pairJumpG
  have hlim : leftLimit (pairSliceG A G F) w = pairSliceG A G F (w - ε) := by
    refine leftLimit_eq hconst (by linarith) (by linarith) fun v hv h => ?_
    have hlt := hgap v hv
    have habs : |v - w| = w - v := by
      rw [abs_of_neg (sub_neg.mpr h.2), neg_sub]
    linarith
  rw [hlim, hnhd hconst (w - ε) (by simp [abs_of_pos hε0]), sub_self]

/-- The jump `J_F(w)` vanishes at every `w > 0` off a set of walls of `A_F`. -/
theorem pairJumpF_eq_zero_of_not_mem {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (pairSliceF A G F)) {w : ℚ} (hw : 0 < w) (hwW : w ∉ W) :
    pairJumpF A G F w = 0 := by
  have _ := hW
  obtain ⟨ε, hε0, _, hgap, hnhd⟩ := exists_nhd_const_of_not_mem hw hwW
  unfold pairJumpF
  have hlim : rightLimit (pairSliceF A G F) w = pairSliceF A G F (w + ε) := by
    refine rightLimit_eq hconst hw.le (by linarith) fun v hv h => ?_
    have hlt := hgap v hv
    have habs : |v - w| = v - w := abs_of_pos (sub_pos.mpr h.1)
    linarith
  rw [hlim, hnhd hconst (w + ε) (by simp [abs_of_pos hε0]), sub_self]

end NewtonTree.Section2
