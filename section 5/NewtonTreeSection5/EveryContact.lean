import NewtonTreeSection5.Every
import NewtonTreeSection5.ContactMult

/-! # Section 5: the vanishing of the contact terms (Theorem 5.4 (b))

In the setting of `Every`: at a node `v` of `𝒯_red`, `K^v_q(c) = 0` for a root `c` that is simple for
`(P_red)_v` unless `(q, c)` lies in a set `E` with the property of Lemma 2.7 for the pair of `v`
(`theorem_5_4_b`), by Theorem 5.2 (b) applied with `P' = (P_l)_v`, `μ = μ_l` and `P'' = P''_{v,q,c}`.
At an exceptional `(q, c)` the identity of Theorem 5.4 (a) keeps the contact class
`C^v_q(c) = −D^{A_v, μ}_q(c; P'') + K^v_q(c)` itself: this is the definition of `K^v_q(c)`. -/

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

variable {n : ℕ} (D : PairData n) {P : MvPolynomial (Fin 2) ℂ} (Φ : Factorization P)

/-- **Theorem 5.4 (b) (the vanishing of the contact terms).** Let `(A, G, F)` be a pair and `P` a
nonzero complex polynomial with `P(0, 0) = 0`, with a factorization as in Theorem 5.4. Let `v` be a node
of `𝒯_red` and `E` a set as in Lemma 2.7 for the pair `(A_v, G_v, F_v)` (the pair admits a uniform exact
presentation on `Ω_{q,c}` for every `q > 0` and `(q, c) ∉ E`). For every edge slope `q` of `P_v` and
every root `c` of its edge polynomial that is simple for `(P_red)_v` with `(q, c) ∉ E`,
`K^v_q(c) = 0`. -/
theorem theorem_5_4_b (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree Φ.red)
    {E : Finset (ℚ × ℂ)}
    (hE : ∀ (q : ℚ) (c : ℂ), 0 < q → (q, c) ∉ E →
      AdmitsUniformExactPresentation (nodePair D v).A (nodePair D v).G (nodePair D v).F
        (omegaSetDef q c))
    {q : ℚ} (hq : q ∈ edgeSlopes (nodePoly Φ.main v)) {c : ℂ}
    (hc : c ∈ simpleRoots (nodePoly Φ.red v) q) (hqc : (q, c) ∉ E) :
    multContactTerm D Φ v q c = 0 := by
  -- The factorization supplies the local hypotheses for the contact formula.
  have _ := hP
  have _ := h0
  obtain ⟨l, hl, _⟩ := theorem_5_4_a_factor Φ hv hq hc
  obtain ⟨hFactor, hFactorZero, hSimple, hMult, hCofactor, hEval, hProduct⟩ :=
    theorem_5_4_a_factor_simple Φ hv hq hc hl
  have hqPos := edgeSlopes_pos _ hq
  have hContact := theorem_5_2_b (nodePair D v).A (nodePair D v).G (nodePair D v).F
    (isPair_nodePair hD hv) hqPos (Φ.mult_pos l) hFactor hCofactor hFactorZero hSimple hEval
    (hE q c hqPos hqc)
  rw [multContactTerm, hProduct, hMult, hContact, neg_add_cancel]

end NewtonTree.Section5
