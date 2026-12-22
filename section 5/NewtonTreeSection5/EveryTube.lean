import NewtonTreeSection5.Every
import NewtonTreeSection2.Tube

/-! # Section 5: the formula on the tube (Theorem 5.4 (c))

As [TS] states its Main Theorem: `X = V(F_1, …, F_k) ⊆ 𝔸^n` is the affine variety of complex
polynomials `Fs = (F_1, …, F_k)`, `o` the origin, `𝒳 = X(𝔪)` its tube ([TS] `tubeC`), and `g`, `f`
complex polynomials vanishing at `o`, regarded as maps `𝒳 → VF` ([TS] `polyMapC`); `(𝒳, g, f)` is a
pair (Section 2, `isPair_tube`), `tubePair Fs g f`.

**Theorem 5.4 (c)** (`theorem_5_4_c`, `theorem_5_4_c_vanishing`): the left side `𝒮_{P(G, F)}([A])` of
the identity of Theorem 5.4 (a) for the pair `(𝒳, g, f)` is [TS] Section 2's `milnorOp` of the
polynomial `P(g, f)` on `𝒳` (through [TS] `milnorOpC_tubeC`), whose image in `K^μ̂ Var_ℂ[𝕃^{-1}]` is
the motivic Milnor fiber of `P(g, f)` at `o` ([TS] Section 2: `milnorOp_variety_eq_exact_fiber`,
`milnorOp_smooth_hasLimit`, `milnorOp_affine_eq_milnorClass`); so the identity of (a) computes it. If
`P(g, f)` vanishes identically near `o` (stated algebraically, as in [TS]: `(Q P(g, f))^e` lies in the
ideal of `X` for a polynomial `Q` with `Q(o) ≠ 0` and some `e`), both sides of (a) are `0`. -/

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
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7 AllExponent.Section8
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2 NewtonTree.Section3 NewtonTree.Section4

variable {n : ℕ}

/-- The pair `(𝒳, g, f)` of two complex polynomials on the tube `𝒳` of the origin of
`X = V(F_1, …, F_k) ⊆ 𝔸^n`. -/
def tubePair {k : ℕ} (Fs : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ) :
    PairData n where
  A := tubeC Fs
  G := polyMapC (tubeC Fs) g
  F := polyMapC (tubeC Fs) f

/-- Evaluating `P` on the polynomial maps of `g` and `f` gives the map of `P(g, f)`. -/
private theorem compMap_polyMapC
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (P : MvPolynomial (Fin 2) ℂ) (g f : MvPolynomial (Fin n) ℂ) :
    compMap P (polyMapC A g) (polyMapC A f) = polyMapC A (MvPolynomial.aeval ![g, f] P) := by
  apply GammaGroundMap.ext
  intro x
  apply Subtype.ext
  funext _
  let ι := DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e
  let φ := MvPolynomial.eval₂Hom ι x.val.1
  change cEval P ![MvPolynomial.eval x.val.1 (DiamondIntegral.Section8.Milnor.fN ambient g),
    MvPolynomial.eval x.val.1 (DiamondIntegral.Section8.Milnor.fN ambient f)] =
    MvPolynomial.eval x.val.1 (DiamondIntegral.Section8.Milnor.fN ambient
      (MvPolynomial.aeval ![g, f] P))
  simp only [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map]
  change MvPolynomial.eval₂ ι ![φ g, φ f] P = φ (MvPolynomial.aeval ![g, f] P)
  have hcoeff : φ.comp (algebraMap ℂ (MvPolynomial (Fin n) ℂ)) = ι := by
    apply RingHom.ext
    intro c
    simp [φ, MvPolynomial.algebraMap_eq]
  have hargs : (fun i => φ (![g, f] i)) = ![φ g, φ f] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.map_aeval ![g, f] φ P, hcoeff, hargs]
  rfl

/-- **Theorem 5.4 (c).** Let `X = V(F_1, …, F_k) ⊆ 𝔸^n`, `g`, `f` complex polynomials vanishing at the
origin `o`, and `P` a nonzero complex polynomial with `P(0, 0) = 0`, with a factorization as in
Theorem 5.4. On the tube `𝒳` of `o`, the left side `𝒮_{P(g, f)}([𝒳])` of the identity of
Theorem 5.4 (a) is [TS]'s `milnorOp` of the polynomial `P(g, f)` on `𝒳` (the motivic Milnor fiber of
`P(g, f)` at `o`, after the comparison of [TS] Section 2), and so the identity of (a) computes it:
`𝒮_{P(g, f)}([𝒳]) = ∑_{v ∈ 𝒯_red} (∑_κ T^v_κ + ∑_κ Ψ̇^v_κ + ∑_κ ∑_c (−D^{A_v, μ}_{q^v_κ}(c; P'')
+ K^v_κ(c)))`. -/
theorem theorem_5_4_c {k : ℕ} (Fs : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ)
    (hg : MvPolynomial.constantCoeff g = 0) (hf : MvPolynomial.constantCoeff f = 0)
    {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (h0 : MvPolynomial.constantCoeff P = 0)
    (Φ : Factorization P) :
    milnorOpC (tubeC Fs) (compMap P (polyMapC (tubeC Fs) g) (polyMapC (tubeC Fs) f)) =
        milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) Fs)
          (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) Fs)
            (MvPolynomial.aeval ![g, f] P)) ∧
      milnorOp (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) Fs)
          (polyMapOn (varietyTube S_base (DiamondIntegral.Section8.Remark815.CC_sub_real ambient) Fs)
            (MvPolynomial.aeval ![g, f] P)) =
        ∑ v ∈ Φ.tree, multNodeTerm (tubePair Fs g f) Φ v := by
  constructor
  · rw [compMap_polyMapC, milnorOpC_tubeC]
  · rw [← milnorOpC_tubeC, ← compMap_polyMapC]
    exact theorem_5_4_a (tubePair Fs g f) Φ (isPair_tube Fs g f hg hf) hP h0

/-- **Theorem 5.4 (c), the vanishing case.** In the situation of `theorem_5_4_c`, if `P(g, f)`
vanishes identically near `o` (`(Q P(g, f))^e` lies in the ideal generated by `F_1, …, F_k` for a
polynomial `Q` with `Q(o) ≠ 0` and some `e ∈ ℕ`), then both sides of the identity of Theorem 5.4 (a)
are `0`. -/
theorem theorem_5_4_c_vanishing {k : ℕ} (Fs : Fin k → MvPolynomial (Fin n) ℂ)
    (g f : MvPolynomial (Fin n) ℂ)
    (hg : MvPolynomial.constantCoeff g = 0) (hf : MvPolynomial.constantCoeff f = 0)
    {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (h0 : MvPolynomial.constantCoeff P = 0)
    (Φ : Factorization P)
    (hvan : ∃ (Q : MvPolynomial (Fin n) ℂ) (e : ℕ), MvPolynomial.constantCoeff Q ≠ 0 ∧
      (Q * MvPolynomial.aeval ![g, f] P) ^ e ∈ Ideal.span (Set.range Fs)) :
    milnorOpC (tubeC Fs) (compMap P (polyMapC (tubeC Fs) g) (polyMapC (tubeC Fs) f)) = 0 ∧
      ∑ v ∈ Φ.tree, multNodeTerm (tubePair Fs g f) Φ v = 0 := by
  have hleft : milnorOpC (tubeC Fs)
      (compMap P (polyMapC (tubeC Fs) g) (polyMapC (tubeC Fs) f)) = 0 := by
    rw [compMap_polyMapC]
    exact (milnorOp_tubeC_eq_zero_of_vanishing Fs (MvPolynomial.aeval ![g, f] P) hvan).1
  have hformula := theorem_5_4_a (tubePair Fs g f) Φ (isPair_tube Fs g f hg hf) hP h0
  exact ⟨hleft, hformula.symm.trans hleft⟩

end NewtonTree.Section5
