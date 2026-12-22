import NewtonTreeSection4.Substitution
import NewtonTreeSection4.ChildNewton

/-! # Section 4: the Newton tree (Definition 4.3)

A node of the Newton tree of `P` is described by the path from the root to it: the list of the choices
`(q, c)` (an edge slope and a root of the edge polynomial of multiplicity at least `2`) made along the
path, **the last choice first**. So the root is `[]`, the children of a node `v` are the lists `s :: v`
with `s` in `childIndex` of the polynomial of `v`, and the parent of `s :: v` is `v`.

* `simpleRoots P q`, `multipleRoots P q`: the distinct roots of the edge polynomial of slope `q` of
  multiplicity `1`, resp. at least `2`; `childIndex P`: the pairs `(q, c)` with `q` an edge slope of `P`
  and `c` a multiple root of its edge polynomial, one for each child of a node with polynomial `P`.
* `nodePoly P v = P_v`: the polynomial of the node `v`, by recursion along the path with the polynomial
  `P_1` of Lemma 4.2 (`childPoly`).
* `newtonTree P`: the set of nodes, the paths whose every step is in `childIndex` of the polynomial of
  the node it starts from. It depends on `P` alone, and so do the polynomials `nodePoly P v`.
* `PairData n`: a pair `(A, G, F)` (a set and two functions, definable over `ℂ`, without the positivity
  condition); `PairData.child D q c = (A_1, G_1, F_1)`, the pair of Lemma 4.2; `nodePair D v`: the pair
  `(A_v, G_v, F_v)` of the node `v`, by recursion along the path from the pair `D` of the root.

Facts used later: the nodes of `newtonTree P` other than the root have a polynomial `P_v ≠ 0` without
constant term (`nodePoly_ne_zero`, `nodePoly_constantCoeff`), and their pairs are pairs
(`isPair_nodePair`). -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section4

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
open NewtonTree.Section2 NewtonTree.Section3

/-! ## The children of a node, and the polynomials of the nodes -/

/-- The distinct simple roots of the edge polynomial of slope `q`. -/
def simpleRoots (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) : Finset ℂ :=
  (edgePoly P q).roots.toFinset.filter (fun c => (edgePoly P q).rootMultiplicity c = 1)

/-- The distinct roots of multiplicity at least `2` of the edge polynomial of slope `q`. -/
def multipleRoots (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) : Finset ℂ :=
  (edgePoly P q).roots.toFinset.filter (fun c => 2 ≤ (edgePoly P q).rootMultiplicity c)

/-- The pairs `(q, c)` of an edge slope `q` of `P` and a root `c` of multiplicity at least `2` of its
edge polynomial: one for each child of a node with polynomial `P`. -/
def childIndex (P : MvPolynomial (Fin 2) ℂ) : Finset (ℚ × ℂ) :=
  (edgeSlopes P).biUnion (fun q => (multipleRoots P q).image (fun c => (q, c)))

theorem mem_childIndex {P : MvPolynomial (Fin 2) ℂ} {s : ℚ × ℂ} :
    s ∈ childIndex P ↔ s.1 ∈ edgeSlopes P ∧ s.2 ∈ multipleRoots P s.1 := by
  unfold childIndex
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨q, hq, c, hc, rfl⟩
    exact ⟨hq, hc⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s.1, h1, s.2, h2, rfl⟩

/-- A multiple root of an edge polynomial is a root. -/
theorem isRoot_of_mem_multipleRoots {P : MvPolynomial (Fin 2) ℂ} {q : ℚ} {c : ℂ}
    (hc : c ∈ multipleRoots P q) : (edgePoly P q).IsRoot c :=
  (Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc).1)).2

/-- A multiple root has multiplicity at least `2`. -/
theorem two_le_of_mem_multipleRoots {P : MvPolynomial (Fin 2) ℂ} {q : ℚ} {c : ℂ}
    (hc : c ∈ multipleRoots P q) : 2 ≤ (edgePoly P q).rootMultiplicity c :=
  (Finset.mem_filter.mp hc).2

/-- Every distinct root of an edge polynomial is either simple or multiple. -/
theorem roots_toFinset_eq_union (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) :
    (edgePoly P q).roots.toFinset = simpleRoots P q ∪ multipleRoots P q ∧
      Disjoint (simpleRoots P q) (multipleRoots P q) := by
  constructor
  · ext c
    simp only [simpleRoots, multipleRoots, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hc
      obtain ⟨hQ, hroot⟩ := Polynomial.mem_roots'.mp (Multiset.mem_toFinset.mp hc)
      have hpos : 0 < (edgePoly P q).rootMultiplicity c :=
        (Polynomial.rootMultiplicity_pos hQ).mpr hroot
      rcases Nat.lt_or_ge 1 ((edgePoly P q).rootMultiplicity c) with h | h
      · exact Or.inr ⟨hc, h⟩
      · exact Or.inl ⟨hc, by omega⟩
    · rintro (⟨hc, _⟩ | ⟨hc, _⟩) <;> exact hc
  · rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [simpleRoots, multipleRoots, Finset.mem_filter] at h1 h2
    omega

/-- The polynomial `P_v` of the node `v` (a path, the last step first): `P` at the root, and the
polynomial `P_1` of Lemma 4.2, formed with the polynomial of the parent, the edge slope and the root of
the last step, at a child. -/
def nodePoly (P : MvPolynomial (Fin 2) ℂ) : List (ℚ × ℂ) → MvPolynomial (Fin 2) ℂ
  | [] => P
  | s :: v => childPoly (nodePoly P v) s.1 s.2

/-- A path `v` (the last step first) is a node of the Newton tree of `P`: every step `s` is in
`childIndex` of the polynomial of the node it starts from. -/
def IsNode (P : MvPolynomial (Fin 2) ℂ) : List (ℚ × ℂ) → Prop
  | [] => True
  | s :: v => IsNode P v ∧ s ∈ childIndex (nodePoly P v)

/-- **Definition 4.3 (the Newton tree), its nodes.** The set of nodes of the Newton tree `𝒯(P)`: the
root `[]`, and with each node `v` its children `s :: v`, one for each edge slope `q` of `P_v` and each
root `c` of multiplicity at least `2` of its edge polynomial (`s = (q, c)`). It depends only on `P`. -/
def newtonTree (P : MvPolynomial (Fin 2) ℂ) : Set (List (ℚ × ℂ)) := {v | IsNode P v}

theorem nil_mem_newtonTree (P : MvPolynomial (Fin 2) ℂ) : [] ∈ newtonTree P := trivial

/-- The children of a node are its extensions by one element of `childIndex` of its polynomial. -/
theorem cons_mem_newtonTree {P : MvPolynomial (Fin 2) ℂ} {s : ℚ × ℂ} {v : List (ℚ × ℂ)} :
    s :: v ∈ newtonTree P ↔ v ∈ newtonTree P ∧ s ∈ childIndex (nodePoly P v) := Iff.rfl

/-! ## The pairs of the nodes -/

/-- A set `A ⊆ VF^n` and two functions `G, F : A → VF`, all definable over `ℂ` (a pair, without the
positivity condition, which is `IsPair A G F`). -/
structure PairData (n : ℕ) where
  /-- The set. -/
  A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
  /-- The first function. -/
  G : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
  /-- The second function. -/
  F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))

/-- The pair `(A_1, G_1, F_1)` of Lemma 4.2 for the slope `q` and `c`: `A_1 = contactSet A G F q c`,
`G_1 = U − c`, `F_1 = G^{a_0} F^{b_0}`. -/
def PairData.child {n : ℕ} (D : PairData n) (q : ℚ) (c : ℂ) : PairData n where
  A := contactSet D.A D.G D.F q c
  G := childG D.A D.G D.F q c
  F := childF D.A D.G D.F q c

/-- **Definition 4.3 (the Newton tree), the pairs of the nodes.** The pair `(A_v, G_v, F_v)` of the
node `v` (a path, the last step first), from the pair `D` of the root: `D` at the root, and the pair of
Lemma 4.2 formed with the pair of the parent, the edge slope and the root of the last step, at a child.
Together with `nodePoly P v` it is the quadruple `(A_v, G_v, F_v, P_v)` of the node. -/
def nodePair {n : ℕ} (D : PairData n) : List (ℚ × ℂ) → PairData n
  | [] => D
  | s :: v => (nodePair D v).child s.1 s.2

/-! ## Facts on the nodes -/

/-- Every node of the Newton tree of a nonzero polynomial without constant term has a nonzero
polynomial without constant term. -/
theorem nodePoly_ne_zero {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree P) : nodePoly P v ≠ 0 := by
  cases v with
  | nil => exact hP
  | cons s v =>
    obtain ⟨hq, hc⟩ := mem_childIndex.mp hv.2
    exact lemma_4_2_c_ne_zero (nodePoly P v) hq (isRoot_of_mem_multipleRoots hc)

/-- Every node of the Newton tree of a polynomial without constant term has a polynomial without
constant term. -/
theorem nodePoly_constantCoeff {P : MvPolynomial (Fin 2) ℂ}
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree P) :
    MvPolynomial.constantCoeff (nodePoly P v) = 0 := by
  cases v with
  | nil => exact h0
  | cons s v =>
    exact lemma_4_2_c_constantCoeff (nodePoly P v) (mem_childIndex.mp hv.2).1 s.2

/-- If the pair of the root is a pair (positive values), so is the pair of every node. -/
theorem isPair_nodePair {n : ℕ} {D : PairData n} (hD : IsPair D.A D.G D.F)
    {P : MvPolynomial (Fin 2) ℂ} {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree P) :
    IsPair (nodePair D v).A (nodePair D v).G (nodePair D v).F := by
  induction v with
  | nil => exact hD
  | cons s v ih =>
    obtain ⟨hq, hc⟩ := mem_childIndex.mp hv.2
    have hc0 : s.2 ≠ 0 :=
      edgePoly_root_ne_zero (nodePoly P v) s.1
        (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc).1)
    exact (lemma_4_2_a (nodePair D v).A (nodePair D v).G (nodePair D v).F (ih hv.1)
      (edgeSlopes_pos (nodePoly P v) hq) hc0).1

/-- Every step `(q, c)` of a node has a positive slope `q` and a nonzero root `c`. -/
theorem step_pos_of_mem_newtonTree {P : MvPolynomial (Fin 2) ℂ} {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree P) : ∀ s ∈ v, 0 < s.1 ∧ s.2 ≠ 0 := by
  induction v with
  | nil => intro s hs; exact absurd hs List.not_mem_nil
  | cons s v ih =>
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · obtain ⟨hq, hc⟩ := mem_childIndex.mp hv.2
      exact ⟨edgeSlopes_pos (nodePoly P v) hq,
        edgePoly_root_ne_zero (nodePoly P v) t.1
          (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc).1)⟩
    · exact ih hv.1 t ht

end NewtonTree.Section4
