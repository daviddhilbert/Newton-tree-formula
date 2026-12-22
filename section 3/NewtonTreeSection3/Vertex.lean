import NewtonTreeSection3.Terms
import NewtonTreeSection3.NewtonData

/-! # Section 3: the vertex terms (Theorem 3.2 (c))

The vertex terms of a pair `(A, G, F)` and a polynomial `P` are given by the slice functions of the
pair. The paper states (c) with the set `W_sl(A, G, F)` of Lemma 2.3; here, as in Section 2, every
statement holds for any finite set `W ⊆ ℚ⁺` off which the relevant slice function is constant (for
instance `W_sl`), which is stronger. The jumps vanish off such a set, so the sums over all `w > q_1`
and all `w ≥ q_{h_P}` of the paper are sums over `W`.

* `theorem_3_2_c_top`: if `h_P ≥ 1` and `j_0 = 0`, then
  `T_0 = 𝒮_{G^{i_0}}([Z_F]) + ∑_{w > q_1} R_{i_0} J_G(w)`;
* `theorem_3_2_c_bottom`: if `h_P ≥ 1` and `i_{h_P} = 0`, then
  `T_{h_P} = 𝒮_{F^{j_{h_P}}}([A]) − ∑_{w ≥ q_{h_P}} R_{j_{h_P}} J_F(w)`;
* `theorem_3_2_c_axis`: if `h_P = 0` and `V_0` lies on an axis, then `T_0` is `𝒮_{G^{i_0}}([A])` or
  `𝒮_{F^{j_0}}([A])`;
* `theorem_3_2_c_mixed`: if `i_κ, j_κ > 0`, then
  `T_κ = ∑_{l=1}^n 𝒜^{V_κ}(w_l) − ∑_{l=0}^n 𝒜^{V_κ}(C_l)`, with the walls `w_1 < ⋯ < w_n` in
  `(q_{κ+1}, q_κ)` and the open cells `C_0, …, C_n` they cut out (as in Lemma 2.4).

In the slope indexing, `T_0` is the vertex term of the slope interval with lower end
`q_1 = max (edgeSlopes P)` (or `0` when there is no edge), and `T_{h_P}` that of the interval with
lower end `0`. -/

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
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
  (P : MvPolynomial (Fin 2) ℂ)

/-! ## Slice congruences and slope-interval helpers -/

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

private theorem mem_milnorSlice
    {B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (a : B) :
    a.val ∈ (milnorSlice B h).carrier ↔
      Section2.rv 𝕌 ((h a).val 0) = Section2.rv 𝕌 tElem := by
  constructor
  · rintro ⟨d, hda, hrv⟩
    have he : d = a := Subtype.ext hda
    exact he ▸ hrv
  · intro hrv
    exact ⟨a, rfl, hrv⟩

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

private theorem milnorOnSub_congr
    {h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}
    {D₁ D₂ : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    {hD₁ : D₁.carrier ⊆ A.carrier} {hD₂ : D₂.carrier ⊆ A.carrier}
    (hfun : ∀ a : A, (h₁ a).val 0 = (h₂ a).val 0)
    (hdom : ∀ a : A, Section2.rv 𝕌 ((h₂ a).val 0) = Section2.rv 𝕌 tElem →
      (a.val ∈ D₁.carrier ↔ a.val ∈ D₂.carrier)) :
    milnorOnSub A h₁ D₁ hD₁ = milnorOnSub A h₂ D₂ hD₂ := by
  unfold milnorOnSub
  refine milnorOp_eq_of_slice_carrier_eq ?_
  ext x
  by_cases hx : x ∈ A.carrier
  · let a : A := ⟨x, hx⟩
    let aS : mixedToS (setCToS0 A) := ⟨x, hx⟩
    change aS.val ∈ _ ↔ aS.val ∈ _
    rw [mem_milnorSlice_restrict _ _ aS, mem_milnorSlice_restrict _ _ aS]
    change (a.val ∈ D₁.carrier ∧ Section2.rv 𝕌 ((h₁ a).val 0) = Section2.rv 𝕌 tElem) ↔
      (a.val ∈ D₂.carrier ∧ Section2.rv 𝕌 ((h₂ a).val 0) = Section2.rv 𝕌 tElem)
    rw [hfun a]
    exact and_congr_left (hdom a)
  · refine iff_of_false ?_ ?_
    · rintro ⟨d, rfl, _⟩
      exact hx (hD₁ d.property)
    · rintro ⟨d, rfl, _⟩
      exact hx (hD₂ d.property)

private theorem milnorOnSub_eq_milnorOpC
    {h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    {hD : D.carrier ⊆ A.carrier}
    (hfun : ∀ a : A, (h₁ a).val 0 = (h₂ a).val 0)
    (hdom : ∀ a : A, Section2.rv 𝕌 ((h₂ a).val 0) = Section2.rv 𝕌 tElem → a.val ∈ D.carrier) :
    milnorOnSub A h₁ D hD = milnorOpC A h₂ := by
  unfold milnorOnSub milnorOpC
  refine milnorOp_eq_of_slice_carrier_eq ?_
  ext x
  by_cases hx : x ∈ A.carrier
  · let a : A := ⟨x, hx⟩
    let aS : mixedToS (setCToS0 A) := ⟨x, hx⟩
    change aS.val ∈ _ ↔ aS.val ∈ _
    rw [mem_milnorSlice_restrict _ _ aS, mem_milnorSlice _ aS]
    change (a.val ∈ D.carrier ∧ Section2.rv 𝕌 ((h₁ a).val 0) = Section2.rv 𝕌 tElem) ↔
      Section2.rv 𝕌 ((h₂ a).val 0) = Section2.rv 𝕌 tElem
    rw [hfun a]
    exact ⟨fun h => h.2, fun h => ⟨hdom a h, h⟩⟩
  · refine iff_of_false ?_ ?_
    · rintro ⟨d, rfl, _⟩
      exact hx (hD d.property)
    · rintro ⟨d, rfl, _⟩
      exact hx d.property

private theorem ne_zero_of_rv_eq_tElem {x : VFU} (hrv : Section2.rv 𝕌 x = Section2.rv 𝕌 tElem) :
    x ≠ 0 := by
  intro hx
  have hv : Values.vfValueHom x = Values.vfValueHom tElem := congrArg Values.vrv hrv
  rw [hx, map_zero, ← Values.infinity_eq_zero] at hv
  exact tVal.property hv.symm

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private theorem ne_zero_of_pow_value_lt {x y : VFU} {p q : ℕ} (hp : p ≠ 0)
    (hlt : Values.vfValueHom (x ^ p) < Values.vfValueHom (y ^ q)) : x ≠ 0 := by
  intro hx
  rw [hx, zero_pow hp, map_zero, ← Values.infinity_eq_zero] at hlt
  exact not_lt_of_ge (Values.le_infinity _) hlt

private theorem rat_pos_num_natAbs_div_den {q : ℚ} (hq : 0 < q) :
    ((q.num.natAbs : ℕ) : ℚ) / (q.den : ℚ) = q := by
  have h : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le
  rw [← Int.cast_natCast, h, Rat.num_div_den]

private theorem mem_newtonRegion (a : ℚ) (b : WithTop ℚ) (y : A) :
    y.val ∈ (newtonRegion A G F a b).carrier ↔
      ¬((G y).val 0 = 0 ∧ (F y).val 0 = 0) ∧
        (a = 0 ∨ Values.vfValueHom ((G y).val 0 ^ a.num.natAbs) <
          Values.vfValueHom ((F y).val 0 ^ a.den)) ∧
        ∀ r : ℚ, b = r → Values.vfValueHom ((F y).val 0 ^ r.den) <
          Values.vfValueHom ((G y).val 0 ^ r.num.natAbs) := by
  constructor
  · rintro ⟨z, hzy, h⟩
    have hz : z = y := Subtype.ext hzy
    exact hz ▸ h
  · intro h
    exact ⟨y, rfl, h⟩

private theorem mem_regionLt
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (p r : ℕ+) (y : A) :
    y.val ∈ (regionLt A h₁ h₂ p r).carrier ↔
      Values.vfValueHom ((h₁ y).val 0 ^ (p : ℕ)) < Values.vfValueHom ((h₂ y).val 0 ^ (r : ℕ)) := by
  constructor
  · rintro ⟨z, hzy, h⟩
    have hz : z = y := Subtype.ext hzy
    exact hz ▸ h
  · intro h
    exact ⟨y, rfl, h⟩

private theorem mem_valueRestrictTuple_slopeBand (a : ℚ) (b : WithTop ℚ) (y : A) :
    y.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (slopeBand a b) (isRationalPolyhedralSet_slopeBand a b)).carrier ↔
      ∃ t ∈ slopeBand a b, (t 0).val = Values.vfValueHom ((G y).val 0) ∧
        (t 1).val = Values.vfValueHom ((F y).val 0) := by
  constructor
  · rintro ⟨z, hzy, t, ht, hval⟩
    have hz : (⟨z.val, z.property⟩ : A) = y := Subtype.ext hzy
    refine ⟨t, ht, ?_, ?_⟩
    · have h0 := hval 0
      change (t 0).val = Values.vfValueHom ((G ⟨z.val, z.property⟩).val 0) at h0
      exact hz ▸ h0
    · have h1 := hval 1
      change (t 1).val = Values.vfValueHom ((F ⟨z.val, z.property⟩).val 0) at h1
      exact hz ▸ h1
  · rintro ⟨t, ht, h0, h1⟩
    refine ⟨⟨y.val, y.property⟩, rfl, t, ht, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1

private theorem upperSlope_max' (hE : (edgeSlopes P).Nonempty) :
    upperSlope P ((edgeSlopes P).max' hE) = ⊤ :=
  Finset.min_eq_top.mpr (Finset.filter_eq_empty_iff.mpr fun _ hq =>
    not_lt_of_ge (Finset.le_max' _ _ hq))

private theorem upperSlope_zero_eq_min' (hE : (edgeSlopes P).Nonempty) :
    upperSlope P 0 = ((edgeSlopes P).min' hE : WithTop ℚ) := by
  apply le_antisymm
  · exact upperSlope_le P (Finset.min'_mem _ hE) (edgeSlopes_pos P (Finset.min'_mem _ hE))
  · exact Finset.le_min fun q hq =>
      WithTop.coe_le_coe.mpr (Finset.min'_le _ _ (Finset.mem_filter.mp hq).1)

private theorem upperSlope_zero_of_empty (hE : edgeSlopes P = ∅) :
    upperSlope P 0 = ⊤ := by
  simp [upperSlope, hE]

/-! ## Theorem 3.2 (c) -/

/-- **Theorem 3.2 (c), the first vertex on the horizontal axis.** If `P` has an edge (`h_P ≥ 1`) and
the first vertex `V_0 = faceBase P q_1`, `q_1 = max (edgeSlopes P)`, is `(m, 0)`, then for every finite
`W ⊆ ℚ⁺` off which `A_G` is constant,
`T_0 = 𝒮_{G^m}([Z_F]) + ∑_{w ∈ W, w > q_1} R_m J_G(w)`. -/
theorem theorem_3_2_c_top (hE : (edgeSlopes P).Nonempty)
    (hj : faceBase P ((edgeSlopes P).max' hE) 1 = 0) (m : ℕ+)
    (hm : faceBase P ((edgeSlopes P).max' hE) 0 = m)
    {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) (hconst : ConstantOffWalls W (pairSliceG A G F)) :
    vertexTerm A G F P ((edgeSlopes P).max' hE) =
      milnorOpZero A (powMap G m) F +
        ∑ w ∈ W.filter (fun w => (edgeSlopes P).max' hE < w), Rm m (pairJumpG A G F w) := by
  set q₁ := (edgeSlopes P).max' hE
  have hq₁_pos : 0 < q₁ := edgeSlopes_pos P (Finset.max'_mem _ hE)
  have htop : upperSlope P q₁ = ⊤ := upperSlope_max' P hE
  let p : ℕ+ := ⟨q₁.num.natAbs, Int.natAbs_pos.mpr (Rat.num_pos.mpr hq₁_pos).ne'⟩
  let r : ℕ+ := ⟨q₁.den, q₁.pos⟩
  have hdiv : (p : ℚ) / r = q₁ := rat_pos_num_natAbs_div_den hq₁_pos
  have hlem := lemma_2_5_g A G F m p r hW hconst
  rw [hdiv] at hlem
  rw [← hlem]
  unfold vertexTerm
  refine milnorOnSub_congr A ?_ ?_
  · intro a
    change (compMap (monoPoly (faceBase P q₁)) G F a).val 0 = (G a).val 0 ^ (m : ℕ)
    rw [monoPoly, compMap_monomial_apply, hm, hj, pow_zero, mul_one]
  · intro a _
    change a.val ∈ (newtonRegion A G F q₁ (upperSlope P q₁)).carrier ↔
      a.val ∈ (regionLt A G F p r).carrier
    rw [mem_newtonRegion, mem_regionLt, htop]
    constructor
    · rintro ⟨_, h0 | hlt, _⟩
      · exact absurd h0 hq₁_pos.ne'
      · exact hlt
    · intro hlt
      refine ⟨fun h => ne_zero_of_pow_value_lt p.ne_zero hlt h.1, Or.inr hlt, ?_⟩
      intro _ hr
      exact absurd hr WithTop.top_ne_coe

/-- **Theorem 3.2 (c), the last vertex on the vertical axis.** Let `(A, G, F)` be a pair. If `P` has
an edge (`h_P ≥ 1`) and the last vertex `V_{h_P} = faceBase P 0` is `(0, m)`, then for every finite
`W ⊆ ℚ⁺` off which `A_F` is constant, with `q_{h_P} = min (edgeSlopes P)`,
`T_{h_P} = 𝒮_{F^m}([A]) − ∑_{w ∈ W, w ≥ q_{h_P}} R_m J_F(w)`. -/
theorem theorem_3_2_c_bottom (hpair : IsPair A G F) (hE : (edgeSlopes P).Nonempty)
    (hi : faceBase P 0 0 = 0) (m : ℕ+) (hm : faceBase P 0 1 = m)
    {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w) (hconst : ConstantOffWalls W (pairSliceF A G F)) :
    vertexTerm A G F P 0 =
      milnorOpC A (powMap F m) -
        ∑ w ∈ W.filter (fun w => (edgeSlopes P).min' hE ≤ w), Rm m (pairJumpF A G F w) := by
  set q₀ := (edgeSlopes P).min' hE
  have hq₀_pos : 0 < q₀ := edgeSlopes_pos P (Finset.min'_mem _ hE)
  have hup : upperSlope P 0 = (q₀ : WithTop ℚ) := upperSlope_zero_eq_min' P hE
  let p : ℕ+ := ⟨q₀.num.natAbs, Int.natAbs_pos.mpr (Rat.num_pos.mpr hq₀_pos).ne'⟩
  let r : ℕ+ := ⟨q₀.den, q₀.pos⟩
  have hdiv : (p : ℚ) / r = q₀ := rat_pos_num_natAbs_div_den hq₀_pos
  have hlem := lemma_2_5_f A G F hpair m p r hW hconst
  rw [hdiv] at hlem
  rw [← hlem]
  unfold vertexTerm
  refine milnorOnSub_congr A ?_ ?_
  · intro a
    change (compMap (monoPoly (faceBase P 0)) G F a).val 0 = (F a).val 0 ^ (m : ℕ)
    rw [monoPoly, compMap_monomial_apply, hi, hm, pow_zero, one_mul]
  · intro a _
    change a.val ∈ (newtonRegion A G F 0 (upperSlope P 0)).carrier ↔
      a.val ∈ (regionLt A F G r p).carrier
    rw [mem_newtonRegion, mem_regionLt, hup]
    constructor
    · rintro ⟨_, _, hhi⟩
      exact hhi q₀ rfl
    · intro hlt
      refine ⟨fun h => ne_zero_of_pow_value_lt r.ne_zero hlt h.2, Or.inl rfl, ?_⟩
      intro r' hr'
      have heq : q₀ = r' := WithTop.coe_eq_coe.mp hr'
      exact heq ▸ hlt

/-- **Theorem 3.2 (c), no edge.** If `P` has no edge (`h_P = 0`), the only slope interval is
`(0, ∞)`, with the vertex `V_0 = faceBase P 0`; if `V_0 = (m, 0)` then `T_0 = 𝒮_{G^m}([A])`, and if
`V_0 = (0, m)` then `T_0 = 𝒮_{F^m}([A])`. -/
theorem theorem_3_2_c_axis (hE : edgeSlopes P = ∅) (m : ℕ+) :
    (faceBase P 0 = expPt m 0 → vertexTerm A G F P 0 = milnorOpC A (powMap G m)) ∧
      (faceBase P 0 = expPt 0 m → vertexTerm A G F P 0 = milnorOpC A (powMap F m)) := by
  have hup : upperSlope P 0 = ⊤ := upperSlope_zero_of_empty P hE
  constructor
  · intro hV
    unfold vertexTerm
    refine milnorOnSub_eq_milnorOpC A ?_ ?_
    · intro a
      change (compMap (monoPoly (faceBase P 0)) G F a).val 0 = (G a).val 0 ^ (m : ℕ)
      rw [monoPoly, compMap_monomial_apply, hV, expPt_zero, expPt_one, pow_zero, mul_one]
    · intro a hrv
      rw [mem_newtonRegion, hup]
      have hG : (G a).val 0 ≠ 0 := by
        intro h0
        apply ne_zero_of_rv_eq_tElem hrv
        change (G a).val 0 ^ (m : ℕ) = 0
        rw [h0, zero_pow m.ne_zero]
      exact ⟨fun h => hG h.1, Or.inl rfl, fun _ hr => absurd hr WithTop.top_ne_coe⟩
  · intro hV
    unfold vertexTerm
    refine milnorOnSub_eq_milnorOpC A ?_ ?_
    · intro a
      change (compMap (monoPoly (faceBase P 0)) G F a).val 0 = (F a).val 0 ^ (m : ℕ)
      rw [monoPoly, compMap_monomial_apply, hV, expPt_zero, expPt_one, pow_zero, one_mul]
    · intro a hrv
      rw [mem_newtonRegion, hup]
      have hF : (F a).val 0 ≠ 0 := by
        intro h0
        apply ne_zero_of_rv_eq_tElem hrv
        change (F a).val 0 ^ (m : ℕ) = 0
        rw [h0, zero_pow m.ne_zero]
      exact ⟨fun h => hF h.2, Or.inl rfl, fun _ hr => absurd hr WithTop.top_ne_coe⟩

/-- **Theorem 3.2 (c), a vertex off the axes.** Let `(A, G, F)` be a pair, `a` the lower end of a
slope interval of `P`, `b = upperSlope P a` its upper end, and suppose that its vertex
`V = faceBase P a = (i, j)` has `i, j > 0`. For every finite `W ⊆ ℚ⁺` off which `𝒜^{(i, j)}` is
constant, with the points `w_1 < ⋯ < w_n` of `W` in `(a, b)` and the open cells `C_0, …, C_n` into
which they cut `(a, b)`,
`T = ∑_{l=1}^n 𝒜^{(i,j)}(w_l) − ∑_{l=0}^n 𝒜^{(i,j)}(C_l)`;
the cell `C_l` starts at `w_l` (`w_0 = a`), and `𝒜^{(i,j)}(C_l)` is the value at the point
`bandCellRep W a b w_l` of `C_l`. -/
theorem theorem_3_2_c_mixed (hpair : IsPair A G F) {a : ℚ} (ha : a ∈ regionLowers P)
    (hi : 0 < faceBase P a 0) (hj : 0 < faceBase P a 1)
    {W : Finset ℚ} (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (sliceMono A G F (faceBase P a 0) (faceBase P a 1))) :
    vertexTerm A G F P a =
      ∑ w ∈ bandWalls W a (upperSlope P a), sliceMono A G F (faceBase P a 0) (faceBase P a 1) w -
        ∑ w ∈ insert a (bandWalls W a (upperSlope P a)),
          sliceMono A G F (faceBase P a 0) (faceBase P a 1) (bandCellRep W a (upperSlope P a) w) := by
  set b := upperSlope P a
  have ha0 : 0 ≤ a := regionLowers_nonneg P ha
  have hab : (a : WithTop ℚ) < b := lt_upperSlope P a
  rw [← lemma_2_4 A G F hpair hi hj ha0 hab hW hconst]
  unfold vertexTerm milnorOnSub milnorOnValuesTuple monoPoly
  refine milnorOp_eq_of_slice_carrier_eq ?_
  ext x
  by_cases hx : x ∈ A.carrier
  · let pt : A := ⟨x, hx⟩
    let ptS : mixedToS (setCToS0 A) := ⟨x, hx⟩
    change ptS.val ∈ _ ↔ ptS.val ∈ _
    rw [mem_milnorSlice_restrict _ _ ptS, mem_milnorSlice_restrict _ _ ptS]
    change (pt.val ∈ (newtonRegion A G F a b).carrier ∧
        Section2.rv 𝕌
          ((compMap (MvPolynomial.X 0 ^ faceBase P a 0 * MvPolynomial.X 1 ^ faceBase P a 1)
            G F pt).val 0) = Section2.rv 𝕌 tElem) ↔
      (pt.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
        (slopeBand a b) (isRationalPolyhedralSet_slopeBand a b)).carrier ∧
        Section2.rv 𝕌
          ((compMap (MvPolynomial.X 0 ^ faceBase P a 0 * MvPolynomial.X 1 ^ faceBase P a 1)
            G F pt).val 0) = Section2.rv 𝕌 tElem)
    refine and_congr_left fun hrv => ?_
    rw [compMap_monomial_apply] at hrv
    have hmul_ne : (G pt).val 0 ^ faceBase P a 0 * (F pt).val 0 ^ faceBase P a 1 ≠ 0 :=
      ne_zero_of_rv_eq_tElem hrv
    have hG : (G pt).val 0 ≠ 0 := fun h0 =>
      left_ne_zero_of_mul hmul_ne (by rw [h0, zero_pow hi.ne'])
    have hF : (F pt).val 0 ≠ 0 := fun h0 =>
      right_ne_zero_of_mul hmul_ne (by rw [h0, zero_pow hj.ne'])
    let γG : GammaU := ⟨Values.vfValueHom ((G pt).val 0), vfValueHom_ne_infinity hG⟩
    let γF : GammaU := ⟨Values.vfValueHom ((F pt).val 0), vfValueHom_ne_infinity hF⟩
    have hpowG : ∀ k : ℕ, (γG ^ k).val = Values.vfValueHom ((G pt).val 0 ^ k) := fun k =>
      (map_pow Values.gammaValHom γG k).trans (map_pow Values.vfValueHom ((G pt).val 0) k).symm
    have hpowF : ∀ k : ℕ, (γF ^ k).val = Values.vfValueHom ((F pt).val 0 ^ k) := fun k =>
      (map_pow Values.gammaValHom γF k).trans (map_pow Values.vfValueHom ((F pt).val 0) k).symm
    rw [mem_newtonRegion, mem_valueRestrictTuple_slopeBand]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨![γG, γF], ⟨?_, ?_⟩, rfl, rfl⟩
      · rcases hlo with rfl | hlt
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Rat.num_zero, Int.natAbs_zero,
            pow_zero, Rat.den_zero, pow_one]
          exact hpair.2 pt
        · rw [← hpowG, ← hpowF] at hlt
          exact hlt
      · intro r hr
        have hlt := hhi r hr
        rw [← hpowF, ← hpowG] at hlt
        exact hlt
    · rintro ⟨t, ht, ht0, ht1⟩
      have h0eq : t 0 = γG := Subtype.ext ht0
      have h1eq : t 1 = γF := Subtype.ext ht1
      refine ⟨fun h => hG h.1, Or.inr ?_, ?_⟩
      · rw [← hpowG, ← hpowF]
        have hlt := ht.1
        rw [h0eq, h1eq] at hlt
        exact hlt
      · intro r hr
        rw [← hpowF, ← hpowG]
        have hlt := ht.2 r hr
        rw [h0eq, h1eq] at hlt
        exact hlt
  · refine iff_of_false ?_ ?_
    · rintro ⟨d, rfl, _⟩
      exact hx (newtonRegion_subset A G F a b d.property)
    · rintro ⟨d, rfl, _⟩
      exact hx (valueRestrictTuple_subset _ _ _ (isRationalPolyhedralSet_slopeBand a b) d.property)

end NewtonTree.Section3
