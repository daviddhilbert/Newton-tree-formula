import NewtonTreeSection4.Tree

/-! # Section 4: the multiplicities along a path (Proposition 4.5 (a))

`creationMult P v` is the multiplicity of the root at which the node `v ≠ []` is created: for
`v = (q, c) :: w`, the multiplicity of `c` as a root of the edge polynomial of slope `q` of the
polynomial `P_w` of the parent (it is `0` for the root `[]`, which is not created at a root).

**Proposition 4.5 (a)** (`proposition_4_5_a`): along a path of the Newton tree, the multiplicities of
the roots at which the successive nodes are created do not increase. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section4

open Classical
open NewtonTree.Section3

/-- The multiplicity of the root at which the node `v` is created (`0` for the root). -/
def creationMult (P : MvPolynomial (Fin 2) ℂ) : List (ℚ × ℂ) → ℕ
  | [] => 0
  | s :: w => (edgePoly (nodePoly P w) s.1).rootMultiplicity s.2

/-- **Proposition 4.5 (a) (the multiplicities do not increase).** For a node `s₂ :: s₁ :: v` of the
Newton tree of `P`, the multiplicity of the root at which it is created is at most the multiplicity of
the root at which its parent `s₁ :: v` is created. -/
theorem proposition_4_5_a {P : MvPolynomial (Fin 2) ℂ} {s₁ s₂ : ℚ × ℂ} {v : List (ℚ × ℂ)}
    (h : s₂ :: s₁ :: v ∈ newtonTree P) :
    creationMult P (s₂ :: s₁ :: v) ≤ creationMult P (s₁ :: v) := by
  obtain ⟨⟨_, hs₁⟩, hs₂⟩ := h
  obtain ⟨hq₁, hc₁⟩ := mem_childIndex.mp hs₁
  exact lemma_4_2_c_mult (nodePoly P v) hq₁ (isRoot_of_mem_multipleRoots hc₁)
    (mem_childIndex.mp hs₂).1 s₂.2

end NewtonTree.Section4
