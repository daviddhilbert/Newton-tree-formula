import NewtonTreeSection4.Bezout

/-! # Section 4: an infinite path in an infinite tree of lists (König's lemma)

A set `T` of lists (a path is written with its last step first) that is closed under removing the
first element and in which every element has finitely many one-step extensions `a :: v`, if it is
infinite, contains an infinite path: a sequence `v 0 = [] , v 1 = a₀ :: [], v 2 = a₁ :: v 1, …` of
elements of `T`. Used in the proof of Proposition 4.5 (b). -/

set_option autoImplicit false

noncomputable section

namespace NewtonTree.Section4

/-- **König's lemma for trees of lists.** An infinite set `T` of lists, closed under taking the tail,
in which every element `v` has finitely many extensions `a :: v`, contains an infinite path from the
empty list. -/
theorem exists_path_of_infinite {α : Type*} {T : Set (List α)} (hT : T.Infinite)
    (htail : ∀ (a : α) (v : List α), a :: v ∈ T → v ∈ T)
    (hfin : ∀ v ∈ T, {a | a :: v ∈ T}.Finite) :
    ∃ v : ℕ → List α, v 0 = [] ∧ (∀ k, ∃ a, v (k + 1) = a :: v k) ∧ ∀ k, v k ∈ T := by
  classical
  let desc : List α → Set (List α) := fun v => {w | w ∈ T ∧ v <:+ w}
  have hsuf : ∀ w ∈ T, ∀ v, v <:+ w → v ∈ T := by
    intro w hw v ⟨l, hl⟩
    induction l generalizing w with
    | nil =>
      rw [List.nil_append] at hl
      exact hl ▸ hw
    | cons a l ih =>
      subst hl
      exact ih (l ++ v) (htail a _ hw) rfl
  have hstep : ∀ v ∈ T, (desc v).Infinite → ∃ a, a :: v ∈ T ∧ (desc (a :: v)).Infinite := by
    intro v hv hinf
    by_contra hcon
    push Not at hcon
    apply hinf
    have hsub : desc v ⊆ {v} ∪ ⋃ a ∈ {a | a :: v ∈ T}, desc (a :: v) := by
      rintro w ⟨hwT, l, hl⟩
      rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
      · left
        rw [List.nil_append] at hl
        exact hl.symm
      · right
        have hsa : a :: v <:+ w := ⟨l', by rw [← hl]; simp⟩
        exact Set.mem_biUnion (hsuf w hwT _ hsa) ⟨hwT, hsa⟩
    refine Set.Finite.subset ?_ hsub
    exact (Set.finite_singleton v).union
      ((hfin v hv).biUnion fun a ha => hcon a ha)
  obtain ⟨w₀, hw₀⟩ := hT.nonempty
  have hnil : [] ∈ T := hsuf w₀ hw₀ [] List.nil_suffix
  have hdesc : (desc []).Infinite := by
    have h : desc [] = T := by
      ext w
      exact ⟨fun h => h.1, fun h => ⟨h, List.nil_suffix⟩⟩
    rw [h]
    exact hT
  let good := {v : List α // v ∈ T ∧ (desc v).Infinite}
  let next : good → good := fun g =>
    ⟨Classical.choose (hstep g.1 g.2.1 g.2.2) :: g.1,
      (Classical.choose_spec (hstep g.1 g.2.1 g.2.2)).1,
      (Classical.choose_spec (hstep g.1 g.2.1 g.2.2)).2⟩
  let seq : ℕ → good := fun k => Nat.rec ⟨[], hnil, hdesc⟩ (fun _ g => next g) k
  exact ⟨fun k => (seq k).1, rfl, fun k => ⟨_, rfl⟩, fun k => (seq k).2.1⟩

end NewtonTree.Section4
