import NewtonTreeSection2.Integrals
import NewtonTreeSection2.ChartFormula
import NewtonTreeSection2.ConeSlices

/-! # Section 2: the walls of the slice functions (Lemma 2.3)

For a pair `(A, G, F)` there is one finite set `W_sl ⊆ ℚ⁺` off which all the monomial slice
functions `𝒜^{(i, j)}`, `(i, j) ≠ (0, 0)`, are constant (Lemma 2.3 (a), `lemma_2_3_a`), and with it
the integrals of Lemma 2.3 (b) hold (`lemma_2_3`). No positivity of `G`, `F` is needed.

The proof of (a) is the paper's: by the chart formula (`sliceMono_chart_formula`) every `𝒜^{(i, j)}`
is a combination, with coefficients independent of `s`, of the functions
`s ↦ χ_b(coneRaySlice D_ν a_ν b_ν (i a_ν + j b_ν) s)`; these equal
`s ↦ χ_b(coneSlice D_ν a_ν b_ν s)` (`chiOf_coneRaySlice`), which do not depend on `(i, j)` and are
constant off finitely many walls (`exists_walls_coneSlice`). -/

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
open AllExponent.Section7

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- **Lemma 2.3 (a) (walls).** There is a finite set `W_sl ⊆ ℚ⁺` such that, for every
`(i, j) ∈ ℕ² ∖ {(0, 0)}`, the slice function `𝒜^{(i, j)}` of the monomial `G^i F^j` is constant on
the rational points of each open interval between consecutive points of `{0} ∪ W_sl ∪ {∞}`. One set
serves for all monomials. -/
theorem lemma_2_3_a : ∃ W : Finset ℚ, IsMonoWallSet A G F W := by
  obtain ⟨N, k, D, a, b, hD, hchart⟩ := sliceMono_chart_formula A G F
  choose Wν hWν_pos hWν_const using fun ν => exists_walls_coneSlice (hD ν) (a ν) (b ν)
  refine ⟨Finset.univ.biUnion Wν, fun w hw => ?_, fun i j hij => ?_⟩
  · obtain ⟨ν, -, hwν⟩ := Finset.mem_biUnion.mp hw
    exact hWν_pos ν w hwν
  · obtain ⟨κ, hκ⟩ := hchart i j hij
    intro s s' hs hs' hsW hs'W hside
    rw [hκ s hs, hκ s' hs']
    refine Finset.sum_congr rfl fun ν _ => ?_
    have hsub : Wν ν ⊆ Finset.univ.biUnion Wν :=
      fun w hw => Finset.mem_biUnion.mpr ⟨ν, Finset.mem_univ _, hw⟩
    have hc : chiOf S_base (coneSlice (D ν) (a ν) (b ν) s) =
        chiOf S_base (coneSlice (D ν) (a ν) (b ν) s') :=
      hWν_const ν s s' hs hs' (fun h => hsW (hsub h)) (fun h => hs'W (hsub h))
        (fun w hw => hside w (hsub hw))
    rw [chiOf_coneRaySlice (hD ν) (a ν) (b ν) hij hs,
      chiOf_coneRaySlice (hD ν) (a ν) (b ν) hij hs', hc]

/-- **Lemma 2.3 (walls).** There is a finite set `W_sl ⊆ ℚ⁺` such that

* (a) for every `(i, j) ∈ ℕ² ∖ {(0, 0)}`, `𝒜^{(i, j)}` is constant on the rational points of each
  open interval between consecutive points of `{0} ∪ W_sl ∪ {∞}`;
* (b) for every rational polyhedral set `I ⊆ Γ_{>0}`,
  `𝒮_G([A ∩ {F ≠ 0, v(F) ∈ I}]) = ∫_I A_G(s) dχ_b(s)` and
  `𝒮_F([A ∩ {G ≠ 0, v(G) ∈ I}]) = ∫_I Ã_F(t') dχ_b(t')`, the integrals computed with `W_sl` and
  `W_sl⁻¹`. -/
theorem lemma_2_3 : ∃ W : Finset ℚ, IsMonoWallSet A G F W ∧
    ∀ (I : Set (Fin 1 → GammaU)) (hI : IsRationalPolyhedralSet I), (∀ s ∈ I, 1 < s 0) →
      milnorOnValues (setCToS0 A) (mapCToS0 G) (mapCToS0 F) I hI =
          stepIntegral W (pairSliceG A G F) I ∧
        milnorOnValues (setCToS0 A) (mapCToS0 F) (mapCToS0 G) I hI =
          stepIntegral (W.image (·⁻¹)) (pairSliceFTilde A G F) I := by
  obtain ⟨W, hW⟩ := lemma_2_3_a A G F
  refine ⟨W, hW, fun I hI hIpos => ⟨?_, ?_⟩⟩
  · exact lemma_2_3_b_g A G F W hW.1 (hW.2 1 0 (by simp)) I hI hIpos
  · exact lemma_2_3_b_f A G F W hW.1 (hW.2 0 1 (by simp)) I hI hIpos

end NewtonTree.Section2
