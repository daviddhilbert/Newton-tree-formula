import NewtonTreeSection2.Basic
import AllExponentSection8.Tube

/-! # Section 2: the pair of two functions on the tube

The example after Definition 2.1: if `g`, `f` are polynomial functions on the affine variety
`X = V(F_1, …, F_k) ⊆ 𝔸^n` over `ℂ` that vanish at the origin `o`, then `(𝒳, g, f)` is a pair, where
`𝒳 = X(𝔪)` is the tube of `o` ([TS] `tubeC`) and `g`, `f` are regarded as maps `𝒳 → VF` definable
over `ℂ` ([TS] `polyMapC`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section2

open AllExponent.Section8

variable {n : ℕ}

/-- **The tube gives a pair (after Definition 2.1).** Two complex polynomials `g`, `f` without
constant term define a pair `(𝒳, g, f)` on the tube `𝒳` of the origin of `V(F_1, …, F_k)`. -/
theorem isPair_tube {k : ℕ} (Fs : Fin k → MvPolynomial (Fin n) ℂ) (g f : MvPolynomial (Fin n) ℂ)
    (hg : MvPolynomial.constantCoeff g = 0) (hf : MvPolynomial.constantCoeff f = 0) :
    IsPair (tubeC Fs) (polyMapC (tubeC Fs) g) (polyMapC (tubeC Fs) f) :=
  ⟨fun x => polyMapC_value_pos Fs g hg x, fun x => polyMapC_value_pos Fs f hf x⟩

end NewtonTree.Section2
