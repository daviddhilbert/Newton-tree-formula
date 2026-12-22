import NewtonTreeSection2.Slices

/-! # Section 2: integrals of the slice functions (Lemma 2.3 (b))

For a pair `(A, G, F)` and a rational polyhedral set `I ⊆ Γ_{>0}`, the parts of the Milnor fibers of
`G` and `F` on which the value of the other function lies in `I` are the integrals of the slice
functions `A_G` and `Ã_F` over `I`, the integrals being those of [TS] Section 5.1 (`stepIntegral`)
computed with any finite set of walls off which the slice function is constant. Since the set of
walls is arbitrary here, the statements are slightly stronger than Lemma 2.3 (b), which uses the
set `W_sl` of Lemma 2.3 (a). -/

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

/-! ## Step integrals only see positive slopes -/

private theorem cellMid_gt' (W : Finset ℚ) (w : ℚ) : w < cellMid W w := by
  unfold cellMid
  split_ifs with h
  · have hm : w < (W.filter (fun x => w < x)).min' h :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    linarith
  · linarith

private theorem cellReps_pos' {W : Finset ℚ} {r : ℚ} (hr : r ∈ cellReps W) : 0 < r := by
  unfold cellReps at hr
  rcases Finset.mem_union.mp hr with hrW | hrI
  · exact (Finset.mem_filter.mp hrW).2
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hrI
    have hw0 : 0 ≤ w := by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact le_rfl
      · exact (Finset.mem_filter.mp hw').2.le
    exact lt_of_le_of_lt hw0 (cellMid_gt' _ w)

/-- The integral `∫_I f dχ_b` computed with the walls `W` only depends on the values of `f` at
positive rationals. -/
theorem stepIntegral_congr_pos {W : Finset ℚ} {f g : ℚ → KMuHatVar}
    (h : ∀ s : ℚ, 0 < s → f s = g s) (I : Set (Fin 1 → GammaU)) :
    stepIntegral W f I = stepIntegral W g I := by
  unfold stepIntegral
  exact Finset.sum_congr rfl fun r hr => by rw [h r (cellReps_pos' hr)]

/-- **Lemma 2.3 (b), first identity (integrals of slice functions).** Let `W ⊆ ℚ⁺` be finite with
`A_G` constant off `W`. For every rational polyhedral set `I ⊆ Γ_{>0}`, the class
`𝒮_G([A ∩ {F ≠ 0, v(F) ∈ I}])` is the integral `∫_I A_G(s) dχ_b(s)`, computed with `W`. -/
theorem lemma_2_3_b_g (W : Finset ℚ) (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (pairSliceG A G F))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (hIpos : ∀ s ∈ I, 1 < s 0) :
    milnorOnValues (setCToS0 A) (mapCToS0 G) (mapCToS0 F) I hI =
      stepIntegral W (pairSliceG A G F) I := by
  have hpos : ∀ s : ℚ, 0 < s → pairSliceG A G F s = sliceG (setCToS0 A) (mapCToS0 G) (mapCToS0 F) s :=
    fun s hs => pairSliceG_eq_sliceG A G F hs
  rw [(proposition_5_1_b (setCToS0 A) (mapCToS0 G) (mapCToS0 F) W hW).1
      ((constantOffWalls_congr_pos hpos).mp hconst) I hI hIpos,
    stepIntegral_congr_pos (fun s hs => (hpos s hs).symm) I]

/-- **Lemma 2.3 (b), second identity (integrals of slice functions).** Let `W ⊆ ℚ⁺` be finite with
`A_F` constant off `W`. For every rational polyhedral set `I ⊆ Γ_{>0}`, the class
`𝒮_F([A ∩ {G ≠ 0, v(G) ∈ I}])` is the integral `∫_I Ã_F(t') dχ_b(t')`, computed with
`W⁻¹ = {1/w : w ∈ W}`, off which `Ã_F` is constant. -/
theorem lemma_2_3_b_f (W : Finset ℚ) (hW : ∀ w ∈ W, 0 < w)
    (hconst : ConstantOffWalls W (pairSliceF A G F))
    (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I) (hIpos : ∀ s ∈ I, 1 < s 0) :
    milnorOnValues (setCToS0 A) (mapCToS0 F) (mapCToS0 G) I hI =
      stepIntegral (W.image (·⁻¹)) (pairSliceFTilde A G F) I := by
  have hpos : ∀ s : ℚ, 0 < s → pairSliceF A G F s = sliceF (setCToS0 A) (mapCToS0 G) (mapCToS0 F) s :=
    fun s hs => pairSliceF_eq_sliceF A G F hs
  rw [(proposition_5_1_b (setCToS0 A) (mapCToS0 G) (mapCToS0 F) W hW).2
      ((constantOffWalls_congr_pos hpos).mp hconst) I hI hIpos,
    stepIntegral_congr_pos (fun t ht => (pairSliceFTilde_eq_sliceFTilde A G F ht).symm) I]

end NewtonTree.Section2
