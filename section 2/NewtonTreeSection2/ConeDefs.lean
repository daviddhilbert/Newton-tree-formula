import NewtonTreeSection2.Basic

/-! # Section 2: slices of rational cones (definitions)

For `D ⊆ Γ^k` and integral vectors `a, b, e ∈ ℤ^k`, written multiplicatively (`a · γ` is
`monomial γ a`, and the value `q ∈ ℚ` is `ratVal q`):

* `coneSlice D a b s = {γ ∈ D : a · γ = 1, b · γ = s}`;
* `coneRaySlice D a b e s = {γ ∈ D : b · γ = s (a · γ), e · γ = 1}`, the ray condition written with
  integer coefficients `den(s) (b · γ) = |num(s)| (a · γ)`.

They are used in the proof of Lemma 2.3 (a) (`ConeSlices`, `ChartFormula`, `Walls`). -/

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

/-- The slice `{γ ∈ D : a · γ = 1, b · γ = s}` of `D ⊆ Γ^k`. -/
def coneSlice {k : ℕ} (D : Set (Fin k → GammaU)) (a b : Fin k → ℤ) (s : ℚ) :
    Set (Fin k → GammaU) :=
  {γ | γ ∈ D ∧ monomial γ a = ratVal 1 ∧ monomial γ b = ratVal s}

/-- The slice `{γ ∈ D : b · γ = s (a · γ), e · γ = 1}` of `D ⊆ Γ^k`, the ray condition being written
`den(s) (b · γ) = |num(s)| (a · γ)`. -/
def coneRaySlice {k : ℕ} (D : Set (Fin k → GammaU)) (a b e : Fin k → ℤ) (s : ℚ) :
    Set (Fin k → GammaU) :=
  {γ | γ ∈ D ∧ monomial γ b ^ s.den = monomial γ a ^ s.num.natAbs ∧ monomial γ e = ratVal 1}

end NewtonTree.Section2
