import NewtonTreeSection4.Tree

/-! # Section 4: the tree formula (Theorem 4.4)

Let `D = (A, G, F)` be a pair and `P` a nonzero complex polynomial in two variables without constant
term, `h = P(G, F)`. For a node `v` of the Newton tree, with pair `(A_v, G_v, F_v) = nodePair D v` and
polynomial `P_v = nodePoly P v`, the terms of Definition 3.1 for this pair and polynomial are grouped as
follows (the sums over `κ` are sums over the slope intervals `regionLowers P_v` for the vertex terms and
over the edge slopes `edgeSlopes P_v` for the others; `c` runs over the distinct roots of the edge
polynomial that are simple, resp. multiple):

* `nodeMainTerm D P v = ∑_κ T^v_κ + ∑_κ Ψ̇^v_κ + ∑_κ ∑_{c simple} C^v_κ(c)`;
* `nodeMultipleTerm D P v = ∑_κ ∑_{c multiple} C^v_κ(c)`;
* `nodeRadialTerm D P v = ∑_κ T^v_κ + ∑_κ Ψ̇^v_κ − ∑_κ ∑_{c simple} D^{A_v}_{q^v_κ}(c)`;
* `nodeContactTerm D P v = ∑_κ ∑_{c simple} K^v_κ(c)`.

A finite set `T₀` of nodes is a **full subtree** (`IsFullSubtree P T₀`) if it contains the root and the
parent of each of its nodes, and contains, with each node, either all or none of its children; its
boundary `treeBoundary P T₀` is the set of its nodes that have children in the tree but none in `T₀`.

**Theorem 4.4.**

* (a) `theorem_4_4_a`: for every full subtree `T₀`,
  `𝒮_h([A]) = ∑_{v ∈ T₀} nodeMainTerm v + ∑_{v ∈ ∂T₀} nodeMultipleTerm v`.
* (b) `theorem_4_4_b`: if the tree is finite,
  `𝒮_h([A]) = ∑_{v ∈ 𝒯} nodeRadialTerm v + ∑_{v ∈ 𝒯} nodeContactTerm v`;
  `theorem_4_4_b_exceptional`: at every node `v`, `K^v_κ(c) = 0` for a simple root `c` unless
  `(q^v_κ, c)` lies in a set `E` with the property of Lemma 2.7 for the pair of `v`. -/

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

variable {n : ℕ} (D : PairData n) (P : MvPolynomial (Fin 2) ℂ)

/-! ## The terms of a node -/

/-- The terms of the node `v` in Theorem 4.4 (a), apart from the contact classes at multiple roots:
`∑_κ T^v_κ + ∑_κ Ψ̇^v_κ + ∑_κ ∑_{c simple} C^v_κ(c)`, for the pair and the polynomial of `v`. -/
def nodeMainTerm (v : List (ℚ × ℂ)) : KMuHatVar :=
  ∑ a ∈ regionLowers (nodePoly P v),
      vertexTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) a +
    ∑ q ∈ edgeSlopes (nodePoly P v),
      edgePsiDot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q +
    ∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ simpleRoots (nodePoly P v) q,
      edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c

/-- The contact classes of the node `v` at multiple roots: `∑_κ ∑_{c multiple} C^v_κ(c)`. -/
def nodeMultipleTerm (v : List (ℚ × ℂ)) : KMuHatVar :=
  ∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ multipleRoots (nodePoly P v) q,
    edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c

/-- The terms of the node `v` in the first sum of Theorem 4.4 (b):
`∑_κ T^v_κ + ∑_κ Ψ̇^v_κ − ∑_κ ∑_{c simple} D^{A_v}_{q^v_κ}(c)`. -/
def nodeRadialTerm (v : List (ℚ × ℂ)) : KMuHatVar :=
  ∑ a ∈ regionLowers (nodePoly P v),
      vertexTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) a +
    ∑ q ∈ edgeSlopes (nodePoly P v),
      edgePsiDot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q -
    ∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ simpleRoots (nodePoly P v) q,
      radialClass (nodePair D v).A (nodePair D v).G (nodePair D v).F q c

/-- The contact terms of the node `v` at simple roots: `∑_κ ∑_{c simple} K^v_κ(c)`. -/
def nodeContactTerm (v : List (ℚ × ℂ)) : KMuHatVar :=
  ∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ simpleRoots (nodePoly P v) q,
    edgeContactTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c

/-! ## Decomposition at a node -/

private theorem node_milnor_eq_terms (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree P) :
    milnorOpC (nodePair D v).A (compMap (nodePoly P v) (nodePair D v).G (nodePair D v).F) =
      nodeMainTerm D P v + nodeMultipleTerm D P v := by
  let contact (q : ℚ) (c : ℂ) :=
    edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c
  have hsplit :
      (∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ (edgePoly (nodePoly P v) q).roots.toFinset,
        contact q c) =
      (∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ simpleRoots (nodePoly P v) q, contact q c) +
        ∑ q ∈ edgeSlopes (nodePoly P v), ∑ c ∈ multipleRoots (nodePoly P v) q, contact q c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    obtain ⟨hunion, hdisj⟩ := roots_toFinset_eq_union (nodePoly P v) q
    rw [hunion, Finset.sum_union hdisj]
  rw [theorem_3_2_a _ _ _ _ (isPair_nodePair hD hv) (nodePoly_ne_zero hP hv)
    (nodePoly_constantCoeff h0 hv)]
  unfold nodeMainTerm nodeMultipleTerm
  rw [hsplit, ← add_assoc]

private theorem nodeMultipleTerm_eq_sum_childIndex (v : List (ℚ × ℂ)) :
    nodeMultipleTerm D P v = ∑ s ∈ childIndex (nodePoly P v),
      edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) s.1 s.2 := by
  have hdisj : Set.PairwiseDisjoint (↑(edgeSlopes (nodePoly P v)) : Set ℚ)
      (fun q => (multipleRoots (nodePoly P v) q).image (fun c => (q, c))) := by
    intro q _ r _ hqr
    change Disjoint ((multipleRoots (nodePoly P v) q).image (fun c => (q, c)))
      ((multipleRoots (nodePoly P v) r).image (fun c => (r, c)))
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp ht
    exact hqr (congrArg Prod.fst hd).symm
  unfold nodeMultipleTerm childIndex
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun q _ => ?_
  symm
  apply Finset.sum_image (g := fun c => (q, c))
  intro c _ d _ h
  exact congrArg Prod.snd h

private theorem nodeMultipleTerm_eq_zero_of_childIndex_eq_empty {v : List (ℚ × ℂ)}
    (h : childIndex (nodePoly P v) = ∅) : nodeMultipleTerm D P v = 0 := by
  rw [nodeMultipleTerm_eq_sum_childIndex, h, Finset.sum_empty]

private theorem nodeMultipleTerm_eq_sum_children (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree P) :
    nodeMultipleTerm D P v = ∑ s ∈ childIndex (nodePoly P v),
      (nodeMainTerm D P (s :: v) + nodeMultipleTerm D P (s :: v)) := by
  rw [nodeMultipleTerm_eq_sum_childIndex]
  refine Finset.sum_congr rfl fun s hs => ?_
  obtain ⟨hq, hc⟩ := mem_childIndex.mp hs
  have hc0 : s.2 ≠ 0 := edgePoly_root_ne_zero (nodePoly P v) s.1
    (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hc).1)
  have hchild : s :: v ∈ newtonTree P := cons_mem_newtonTree.mpr ⟨hv, hs⟩
  calc
    _ = milnorOpC (nodePair D (s :: v)).A
        (compMap (nodePoly P (s :: v)) (nodePair D (s :: v)).G (nodePair D (s :: v)).F) := by
      simpa only [nodePair, nodePoly, PairData.child] using
        (lemma_4_2_b (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v)
          (edgeSlopes_pos (nodePoly P v) hq) hc0).2
    _ = _ := node_milnor_eq_terms D P hD hP h0 hchild

/-! ## Finite full subtrees -/

/-- A finite set `T₀` of nodes of the Newton tree is a full subtree: it contains the root and the
parent of each of its nodes, and with each of its nodes either all or none of the children of that
node in the tree. -/
def IsFullSubtree (T₀ : Finset (List (ℚ × ℂ))) : Prop :=
  [] ∈ T₀ ∧ (∀ v ∈ T₀, v ∈ newtonTree P) ∧ (∀ (s : ℚ × ℂ) (v : List (ℚ × ℂ)), s :: v ∈ T₀ → v ∈ T₀) ∧
    ∀ v ∈ T₀, (∀ s ∈ childIndex (nodePoly P v), s :: v ∈ T₀) ∨
      (∀ s ∈ childIndex (nodePoly P v), s :: v ∉ T₀)

/-- The boundary `∂T₀` of a set of nodes: its nodes that have children in the Newton tree but none in
`T₀`. -/
def treeBoundary (T₀ : Finset (List (ℚ × ℂ))) : Finset (List (ℚ × ℂ)) :=
  T₀.filter (fun v => (childIndex (nodePoly P v)).Nonempty ∧
    ∀ s ∈ childIndex (nodePoly P v), s :: v ∉ T₀)

private def childNodes (v : List (ℚ × ℂ)) : Finset (List (ℚ × ℂ)) :=
  (childIndex (nodePoly P v)).image (fun s => s :: v)

private theorem mem_childNodes_iff {s : ℚ × ℂ} {v w : List (ℚ × ℂ)} :
    s :: v ∈ childNodes P w ↔ v = w ∧ s ∈ childIndex (nodePoly P w) := by
  unfold childNodes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, heq⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨s, hs, rfl⟩

private theorem not_mem_childNodes_self (v : List (ℚ × ℂ)) : v ∉ childNodes P v := by
  intro hv
  unfold childNodes at hv
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hv
  have hlength := congrArg List.length hs
  simp only [List.length_cons] at hlength
  omega

/-- A full subtree with more than one node has a parent whose children are all leaves in it. -/
private theorem deepest_parent {T : Finset (List (ℚ × ℂ))} (hT : IsFullSubtree P T)
    (hne : T ≠ {[]}) :
    ∃ v ∈ T, (childNodes P v).Nonempty ∧ childNodes P v ⊆ T ∧
      ∀ u ∈ childNodes P v, ∀ s ∈ childIndex (nodePoly P u), s :: u ∉ T := by
  obtain ⟨w, hw, hwmax⟩ := Finset.exists_max_image T List.length ⟨[], hT.1⟩
  cases w with
  | nil =>
    exfalso
    apply hne
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hT.1, ?_⟩
    intro u hu
    exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hwmax u hu))
  | cons s v =>
    have hv : v ∈ T := hT.2.2.1 s v hw
    have hs := (cons_mem_newtonTree.mp (hT.2.1 _ hw)).2
    have hall := (hT.2.2.2 v hv).resolve_right (fun hnone => hnone s hs hw)
    refine ⟨v, hv, ⟨s :: v, (mem_childNodes_iff P).mpr ⟨rfl, hs⟩⟩, ?_, ?_⟩
    · intro u hu
      unfold childNodes at hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      exact hall t ht
    · intro u hu t _ ht
      unfold childNodes at hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
      have hlength := hwmax _ ht
      simp only [List.length_cons] at hlength
      omega

/-- Removing a parent's children preserves fullness when those children have no successors in the
subtree. -/
private theorem prune_fullSubtree {T : Finset (List (ℚ × ℂ))} {v : List (ℚ × ℂ)}
    (hT : IsFullSubtree P T)
    (hleaves : ∀ u ∈ childNodes P v, ∀ s ∈ childIndex (nodePoly P u), s :: u ∉ T) :
    IsFullSubtree P (T \ childNodes P v) := by
  refine ⟨Finset.mem_sdiff.mpr ⟨hT.1, ?_⟩, ?_, ?_, ?_⟩
  · intro h
    unfold childNodes at h
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp h
    cases hs
  · intro u hu
    exact hT.2.1 u (Finset.mem_sdiff.mp hu).1
  · intro s u hsu
    have hsuT := (Finset.mem_sdiff.mp hsu).1
    refine Finset.mem_sdiff.mpr ⟨hT.2.2.1 s u hsuT, ?_⟩
    intro hu
    exact hleaves u hu s (cons_mem_newtonTree.mp (hT.2.1 _ hsuT)).2 hsuT
  · intro u hu
    by_cases huv : u = v
    · subst u
      refine Or.inr (fun s hs hsu => (Finset.mem_sdiff.mp hsu).2 ?_)
      exact (mem_childNodes_iff P).mpr ⟨rfl, hs⟩
    · rcases hT.2.2.2 u (Finset.mem_sdiff.mp hu).1 with hall | hnone
      · refine Or.inl (fun s hs => Finset.mem_sdiff.mpr ⟨hall s hs, ?_⟩)
        exact fun h => huv ((mem_childNodes_iff P).mp h).1
      · exact Or.inr (fun s hs hsu => hnone s hs (Finset.mem_sdiff.mp hsu).1)

/-- The boundary before removing the children is the boundary afterward with their parent erased,
together with the removed children that have children in the whole tree. -/
private theorem prune_boundary {T : Finset (List (ℚ × ℂ))} {v : List (ℚ × ℂ)}
    (hv : v ∈ T) (hC : (childNodes P v).Nonempty) (hCT : childNodes P v ⊆ T)
    (hleaves : ∀ u ∈ childNodes P v, ∀ s ∈ childIndex (nodePoly P u), s :: u ∉ T) :
    v ∈ treeBoundary P (T \ childNodes P v) ∧
      treeBoundary P T =
        (treeBoundary P (T \ childNodes P v)).erase v ∪
          (childNodes P v).filter (fun u => (childIndex (nodePoly P u)).Nonempty) ∧
      Disjoint ((treeBoundary P (T \ childNodes P v)).erase v)
        ((childNodes P v).filter (fun u => (childIndex (nodePoly P u)).Nonempty)) := by
  have hindex : (childIndex (nodePoly P v)).Nonempty := by
    obtain ⟨u, hu⟩ := hC
    unfold childNodes at hu
    obtain ⟨s, hs, _⟩ := Finset.mem_image.mp hu
    exact ⟨s, hs⟩
  have hvboundary : v ∈ treeBoundary P (T \ childNodes P v) := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hv, not_mem_childNodes_self P v⟩, hindex, ?_⟩
    intro s hs hsu
    exact (Finset.mem_sdiff.mp hsu).2 ((mem_childNodes_iff P).mpr ⟨rfl, hs⟩)
  have hvnot : v ∉ treeBoundary P T := by
    obtain ⟨s, hs⟩ := hindex
    intro h
    exact (Finset.mem_filter.mp h).2.2 s hs (hCT ((mem_childNodes_iff P).mpr ⟨rfl, hs⟩))
  refine ⟨hvboundary, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_union, Finset.mem_erase, treeBoundary, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hu, hune, hnone⟩
      by_cases huC : u ∈ childNodes P v
      · exact Or.inr ⟨huC, hune⟩
      · have huv : u ≠ v := by
          rintro rfl
          exact hvnot (Finset.mem_filter.mpr ⟨hu, hune, hnone⟩)
        exact Or.inl ⟨huv, ⟨hu, huC⟩, hune, fun s hs hsu => hnone s hs hsu.1⟩
    · rintro (⟨huv, ⟨hu, _⟩, hune, hnone⟩ | ⟨huC, hune⟩)
      · refine ⟨hu, hune, fun s hs hsu => hnone s hs ⟨hsu, ?_⟩⟩
        exact fun h => huv ((mem_childNodes_iff P).mp h).1
      · exact ⟨hCT huC, hune, hleaves u huC⟩
  · rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hu₁).2).1).2
      (Finset.mem_filter.mp hu₂).1

/-! ## Theorem 4.4 -/

/-- **Theorem 4.4 (a) (the tree formula for a finite subtree).** Let `(A, G, F)` be a pair and `P` a
nonzero complex polynomial in two variables without constant term. For every finite full subtree `T₀`
of the Newton tree,
`𝒮_{P(G, F)}([A]) = ∑_{v ∈ T₀} (∑_κ T^v_κ + ∑_κ Ψ̇^v_κ + ∑_κ ∑_{c simple} C^v_κ(c)) +
  ∑_{v ∈ ∂T₀} ∑_κ ∑_{c multiple} C^v_κ(c)`. -/
theorem theorem_4_4_a (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {T₀ : Finset (List (ℚ × ℂ))}
    (hT₀ : IsFullSubtree P T₀) :
    milnorOpC D.A (compMap P D.G D.F) =
      ∑ v ∈ T₀, nodeMainTerm D P v + ∑ v ∈ treeBoundary P T₀, nodeMultipleTerm D P v := by
  induction T₀ using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hsingleton : T = {[]}
    · subst T
      have hroot := node_milnor_eq_terms D P hD hP h0 (nil_mem_newtonTree P)
      change milnorOpC D.A (compMap P D.G D.F) =
        nodeMainTerm D P [] + nodeMultipleTerm D P [] at hroot
      rw [hroot, Finset.sum_singleton, treeBoundary, Finset.sum_filter, Finset.sum_singleton]
      by_cases hc : (childIndex (nodePoly P [])).Nonempty
      · simp [hc]
      · simp [hc, nodeMultipleTerm_eq_zero_of_childIndex_eq_empty D P
          (Finset.not_nonempty_iff_eq_empty.mp hc)]
    · obtain ⟨v, hv, hchildren, hsubset, hleaves⟩ := deepest_parent P hT₀ hsingleton
      obtain ⟨hboundary, hsplit, hdisjoint⟩ := prune_boundary P hv hchildren hsubset hleaves
      have hfiltered :
          ∑ u ∈ (childNodes P v).filter (fun u => (childIndex (nodePoly P u)).Nonempty),
              nodeMultipleTerm D P u =
            ∑ u ∈ childNodes P v, nodeMultipleTerm D P u := by
        apply Finset.sum_filter_of_ne
        intro u _ hne
        by_contra hc
        exact hne (nodeMultipleTerm_eq_zero_of_childIndex_eq_empty D P
          (Finset.not_nonempty_iff_eq_empty.mp hc))
      have hexpand : nodeMultipleTerm D P v =
          ∑ u ∈ childNodes P v, (nodeMainTerm D P u + nodeMultipleTerm D P u) := by
        rw [childNodes, Finset.sum_image]
        · exact nodeMultipleTerm_eq_sum_children D P hD hP h0 (hT₀.2.1 v hv)
        · intro s _ t _ hst
          exact (List.cons.inj hst).1
      rw [ih _ (Finset.sdiff_ssubset hsubset hchildren) (prune_fullSubtree P hT₀ hleaves),
        hsplit, Finset.sum_union hdisjoint, hfiltered, ← Finset.sum_sdiff hsubset,
        ← Finset.sum_erase_add _ _ hboundary, hexpand, Finset.sum_add_distrib]
      abel

private theorem isFullSubtree_toFinset (hfin : (newtonTree P).Finite) :
    IsFullSubtree P hfin.toFinset := by
  refine ⟨hfin.mem_toFinset.mpr (nil_mem_newtonTree P), ?_, ?_, ?_⟩
  · exact fun _ hv => hfin.mem_toFinset.mp hv
  · intro s v hv
    exact hfin.mem_toFinset.mpr (cons_mem_newtonTree.mp (hfin.mem_toFinset.mp hv)).1
  · intro v hv
    exact Or.inl fun s hs => hfin.mem_toFinset.mpr
      (cons_mem_newtonTree.mpr ⟨hfin.mem_toFinset.mp hv, hs⟩)

private theorem treeBoundary_toFinset (hfin : (newtonTree P).Finite) :
    treeBoundary P hfin.toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv, ⟨s, hs⟩, hnone⟩ := Finset.mem_filter.mp hv
  exact hnone s hs (hfin.mem_toFinset.mpr
    (cons_mem_newtonTree.mpr ⟨hfin.mem_toFinset.mp hv, hs⟩))

private theorem nodeMainTerm_eq_radial_add_contact (v : List (ℚ × ℂ)) :
    nodeMainTerm D P v = nodeRadialTerm D P v + nodeContactTerm D P v := by
  unfold nodeMainTerm nodeRadialTerm nodeContactTerm
  simp only [edgeContactTerm, Finset.sum_add_distrib]
  abel

/-- **Theorem 4.4 (b) (the tree formula for a finite tree).** Let `(A, G, F)` be a pair and `P` a
nonzero complex polynomial in two variables without constant term. If the Newton tree `𝒯` of `P` is
finite, then
`𝒮_{P(G, F)}([A]) = ∑_{v ∈ 𝒯} (∑_κ T^v_κ + ∑_κ Ψ̇^v_κ − ∑_κ ∑_{c simple} D^{A_v}_{q^v_κ}(c)) +
  ∑_{v ∈ 𝒯} ∑_κ ∑_{c simple} K^v_κ(c)`. -/
theorem theorem_4_4_b (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) (hfin : (newtonTree P).Finite) :
    milnorOpC D.A (compMap P D.G D.F) =
      ∑ v ∈ hfin.toFinset, nodeRadialTerm D P v + ∑ v ∈ hfin.toFinset, nodeContactTerm D P v := by
  rw [theorem_4_4_a D P hD hP h0 (isFullSubtree_toFinset P hfin),
    treeBoundary_toFinset P hfin, Finset.sum_empty, add_zero, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => nodeMainTerm_eq_radial_add_contact D P v

/-- **Theorem 4.4 (b), the vanishing of the contact terms.** Let `(A, G, F)` be a pair and `P` a
nonzero complex polynomial in two variables without constant term. Let `v` be a node of the Newton
tree and `E` a set as in Lemma 2.7 for the pair `(A_v, G_v, F_v)` (the pair admits a uniform exact
presentation on `Ω_{q,c}` for every `q > 0` and `(q, c) ∉ E`). For every edge slope `q` of `P_v` and
every simple root `c` of its edge polynomial with `(q, c) ∉ E`, `K^v_q(c) = 0`. -/
theorem theorem_4_4_b_exceptional (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree P)
    {E : Finset (ℚ × ℂ)}
    (hE : ∀ (q : ℚ) (c : ℂ), 0 < q → (q, c) ∉ E →
      AdmitsUniformExactPresentation (nodePair D v).A (nodePair D v).G (nodePair D v).F
        (omegaSetDef q c))
    {q : ℚ} (hq : q ∈ edgeSlopes (nodePoly P v)) {c : ℂ} (hc : c ∈ simpleRoots (nodePoly P v) q)
    (hqc : (q, c) ∉ E) :
    edgeContactTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly P v) q c = 0 := by
  have _ := nodePoly_ne_zero hP hv
  have _ := nodePoly_constantCoeff h0 hv
  exact theorem_3_2_d_exceptional (nodePoly P v) (nodePair D v).A (nodePair D v).G
    (nodePair D v).F (isPair_nodePair hD hv) hE hq (Finset.mem_filter.mp hc).2 hqc

end NewtonTree.Section4
