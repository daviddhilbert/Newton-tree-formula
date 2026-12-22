import NewtonTreeSection3.Vertex
import NewtonTreeSection3.Contact

/-! # Section 3: walls and exceptional pairs do not depend on `P` (Theorem 3.2 (e))

**Theorem 3.2 (e)** (`theorem_3_2_e`) is stated as an order of quantifiers: for a pair `(A, G, F)`
there are a finite set of walls `W` as in Lemma 2.3 (a) (`IsMonoWallSet`) and a finite set `E` as in
Lemma 2.7, chosen before any polynomial, such that the formulas of (c) hold with `W` and the
cancellation (d) holds off `E`, for every nonzero `P` with `P(0, 0) = 0`. -/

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

/-- **Theorem 3.2 (e) (independence of `P`).** For a pair `(A, G, F)` there are finite sets
`W = W_sl(A, G, F) ⊆ ℚ⁺` (Lemma 2.3 (a): every monomial slice function is constant off `W`) and
`E = E(A, G, F) ⊆ ℚ⁺ × ℂ^×` (Lemma 2.7: a uniform exact presentation on `Ω_{q,c}` for `(q, c) ∉ E`),
depending only on the pair, such that for every nonzero complex polynomial `P` with `P(0, 0) = 0`:

* the vertex terms of `P` off the axes, of the first vertex `(m, 0)` and of the last vertex
  `(0, m)` are given by the formulas of (c) with the walls `W`;
* `K_κ(c) = 0` for every edge slope `q_κ` of `P` and every simple root `c` of `Q_κ` with
  `(q_κ, c) ∉ E`. -/
theorem theorem_3_2_e (hpair : IsPair A G F) :
    ∃ (W : Finset ℚ) (E : Finset (ℚ × ℂ)),
      IsMonoWallSet A G F W ∧ (∀ e ∈ E, 0 < e.1 ∧ e.2 ≠ 0) ∧
      (∀ (q : ℚ) (c : ℂ), 0 < q → (q, c) ∉ E →
        AdmitsUniformExactPresentation A G F (omegaSetDef q c)) ∧
      ∀ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 → MvPolynomial.constantCoeff P = 0 →
        (∀ a ∈ regionLowers P, 0 < faceBase P a 0 → 0 < faceBase P a 1 →
          vertexTerm A G F P a =
            ∑ w ∈ bandWalls W a (upperSlope P a),
                sliceMono A G F (faceBase P a 0) (faceBase P a 1) w -
              ∑ w ∈ insert a (bandWalls W a (upperSlope P a)),
                sliceMono A G F (faceBase P a 0) (faceBase P a 1)
                  (bandCellRep W a (upperSlope P a) w)) ∧
        (∀ (hE : (edgeSlopes P).Nonempty) (m : ℕ+),
          faceBase P ((edgeSlopes P).max' hE) 1 = 0 →
          faceBase P ((edgeSlopes P).max' hE) 0 = m →
          vertexTerm A G F P ((edgeSlopes P).max' hE) =
            milnorOpZero A (powMap G m) F +
              ∑ w ∈ W.filter (fun w => (edgeSlopes P).max' hE < w), Rm m (pairJumpG A G F w)) ∧
        (∀ (hE : (edgeSlopes P).Nonempty) (m : ℕ+),
          faceBase P 0 0 = 0 → faceBase P 0 1 = m →
          vertexTerm A G F P 0 =
            milnorOpC A (powMap F m) -
              ∑ w ∈ W.filter (fun w => (edgeSlopes P).min' hE ≤ w), Rm m (pairJumpF A G F w)) ∧
        ∀ q ∈ edgeSlopes P, ∀ c : ℂ, (edgePoly P q).rootMultiplicity c = 1 → (q, c) ∉ E →
          edgeContactTerm A G F P q c = 0 := by
  obtain ⟨W, hW⟩ := lemma_2_3_a A G F
  obtain ⟨E, hEpos, hEpres⟩ := lemma_2_7 A G F
  refine ⟨W, E, hW, hEpos, hEpres, fun P _ _ => ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun a ha hi hj =>
      theorem_3_2_c_mixed A G F P hpair ha hi hj hW.1
        (hW.2 _ _ fun h => hi.ne' (congrArg Prod.fst h))
  · exact fun hE m hj hm =>
      theorem_3_2_c_top A G F P hE hj m hm hW.1
        (hW.2 1 0 fun h => one_ne_zero (congrArg Prod.fst h))
  · exact fun hE m hi hm =>
      theorem_3_2_c_bottom A G F P hpair hE hi m hm hW.1
        (hW.2 0 1 fun h => one_ne_zero (congrArg Prod.snd h))
  · exact fun _ hq _ hc hqc =>
      theorem_3_2_d_exceptional P A G F hpair hEpres hq hc hqc

end NewtonTree.Section3
