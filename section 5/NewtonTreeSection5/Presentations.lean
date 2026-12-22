import NewtonTreeSection4

/-! # Section 5: presentations with extra coordinates (a tool for Theorem 5.2 (b))

Steps 3-4 of the proof of Theorem 5.2 (b) present two sets, the contact set `𝒞 ⊆ VF^n` and the set
`Ĉ ⊆ VF^{n+1}`, by the same `RV`-data with different lifting coordinates. This module generalizes the
presentation lemma of the proof of Theorem 3.2 (d) (Section 3, `Contact`) to that situation. Given a
uniform exact presentation `U` of `(g, f)` on `Ω` (Definition 2.6) and a set `T ⊆ RV^{2+e}` lying over
`Ω` in its first two coordinates:

* `presentationDomainGen U ν T`: the `RV`-set of the points `(τ₀, ξ)` with `τ₀ ∈ T` and `ξ` in the
  family of `U` over the first two coordinates of `τ₀`; it depends only on `U`, `ν` and `T`;
* `presentationObjectGen U ν T R`: that set with the designated map `(τ₀, ξ) ↦ (R(τ₀), p_ν(ξ))`, for
  any finite-to-one `R : T → (RV^×)^{k₀}`;
* `volume_presentation_gen`: the volume of a set `D` whose points correspond to points `a ∈ A` with
  extra `VF`-coordinates `y`, through a map `τ(g(a), f(a), y)` into `T` and lifting coordinates
  `J(g(a), f(a), y)` that recover `(g(a), f(a), y)` over each label, is
  `∑_ν Θ 𝔼_b([presentationObjectGen U ν T R])`;
* `Eb_presentationObjectGen_eq`: `𝔼_b` of these objects does not depend on `R` ([TS] (2.1): `𝔼_b` only
  depends on the underlying sets). -/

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
open NewtonTree.Section2

open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section5

private abbrev groundUniv (Q : Space LRV 𝕌) := GammaGroundDefSet.univ ambient.hc S_base Q

private abbrev realMap (Q R : Space LRV 𝕌) :=
  Map (DefSet.univ Q S_base.real) (DefSet.univ R S_base.real)

private theorem complexSubset : C_base.real ⊆ S_base.real :=
  DiamondIntegral.Section8.Remark815.CC_sub_real ambient

private abbrev overGround {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc C_base Q) :=
  D.monoBase complexSubset (Set.empty_subset _)

private def globalMap {Q R : Space LRV 𝕌} (h : realMap Q R) :
    GammaGroundMap (groundUniv Q) (groundUniv R) :=
  GammaGroundMap.ofGlobal _ _ h (fun _ => Set.mem_univ _)

private def pairVF {Q : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc S_base Q}
    {a b : ℕ} (F : GammaGroundMap D (groundUniv (rawVFSpace a)))
    (G : GammaGroundMap D (groundUniv (rawVFSpace b))) :
    GammaGroundMap D (groundUniv (rawVFSpace (a + b))) :=
  (GammaGroundMap.ofGlobal _ _ (vfAppendMap S_base.real a b) (fun _ => Set.mem_univ _)).comp
    (F.pair G)

private def pairRV {Q : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc S_base Q}
    {a b : ℕ} (F : GammaGroundMap D (groundUniv (rawRVSpace a)))
    (G : GammaGroundMap D (groundUniv (rawRVSpace b))) :
    GammaGroundMap D (groundUniv (rawRVSpace (a + b))) :=
  (GammaGroundMap.ofGlobal _ _ (rvAppendMap S_base.real a b) (fun _ => Set.mem_univ _)).comp
    (F.pair G)

local notation "rvTuple" => DiamondIntegral.Section2.tupleRV 𝕌

private def representative (uw : Fin 2 → RV0U) : Fin 2 → VFU :=
  Classical.choose (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private theorem representative_rv (uw : Fin 2 → RV0U) : rvTuple (representative uw) = uw :=
  Classical.choose_spec (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private def leadingAppend (l : ℕ) : realMap (paramRVSpace 2 l) (rawRVSpace (2 + l)) :=
  (rvAppendMap S_base.real 2 l).comp
    ((((universalTupleRVMap S_base.real 2).comp
      (universalProductFst (rawVFSpace 2) (rawRVSpace l) S_base.real)).pair
      (universalProductSnd (rawVFSpace 2) (rawRVSpace l) S_base.real)).toUniv)

private def leadingPart (a l : ℕ) : realMap (rawRVSpace (a + l)) (rawRVSpace a) :=
  rvSelectCoordinates (Fin.castAdd l) (DefSet.univ (rawRVSpace (a + l)) S_base.real)

private theorem append_left_right {α : Type} {a b : ℕ} (v : Fin (a + b) → α) :
    Fin.append (v ∘ Fin.castAdd b) (v ∘ Fin.natAdd a) = v := Fin.append_castAdd_natAdd

private theorem append_eq {α : Type} {a b : ℕ} {x x' : Fin a → α} {y y' : Fin b → α}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' :=
  ⟨funext fun i => by simpa only [Fin.append_left] using congrFun h (Fin.castAdd b i),
    funext fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd a i)⟩

private def dropExtra (e l : ℕ) : realMap (rawRVSpace ((2 + e) + l)) (rawRVSpace (2 + l)) :=
  rvSelectCoordinates (Fin.addCases (fun i => Fin.castAdd l (Fin.castAdd e i)) (Fin.natAdd (2 + e)))
    (DefSet.univ (rawRVSpace ((2 + e) + l)) S_base.real)

private theorem dropExtra_value {e l : ℕ} (v : Fin ((2 + e) + l) → RV0U) :
    (dropExtra e l ⟨v, Set.mem_univ _⟩).val =
      Fin.append ((v ∘ Fin.castAdd l) ∘ Fin.castAdd e) (v ∘ Fin.natAdd (2 + e)) := by
  funext i
  change v (Fin.addCases (fun j => Fin.castAdd l (Fin.castAdd e j)) (Fin.natAdd (2 + e)) i) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.addCases_left, Fin.append_left]
    rfl
  · rw [Fin.addCases_right, Fin.append_right]
    rfl

private theorem leadingAppend_dropExtra_iff {e l : ℕ} (ab : Fin 2 → VFU) (ξ : Fin l → RV0U)
    (v : Fin ((2 + e) + l) → RV0U) :
    (leadingAppend l ⟨(ab, ξ), Set.mem_univ _⟩).val = (dropExtra e l ⟨v, Set.mem_univ _⟩).val ↔
      rvTuple ab = (v ∘ Fin.castAdd l) ∘ Fin.castAdd e ∧ ξ = v ∘ Fin.natAdd (2 + e) := by
  rw [dropExtra_value]
  change Fin.append (rvTuple ab) ξ = _ ↔ _
  exact ⟨append_eq, fun ⟨hab, hξ⟩ => congrArg₂ Fin.append hab hξ⟩

variable {n : ℕ} {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
  {g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}
  {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)} {e k₀ : ℕ}

/-- The RV tuples obtained by appending to each tuple in `T` the family labels over its first
two coordinates. The uniform presentation makes the choice of VF representatives immaterial. -/
def presentationDomainGen (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + e)))
    (hT : ∀ ⦃τ₀⦄, τ₀ ∈ T.carrier → τ₀ ∘ Fin.castAdd e ∈ Ω.carrier) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) ((2 + e) + (U.P ν).family.arity)) := by
  let F := (U.P ν).family
  refine ⟨{v | v ∘ Fin.castAdd F.arity ∈ T.carrier ∧
    (representative ((v ∘ Fin.castAdd F.arity) ∘ Fin.castAdd e),
      v ∘ Fin.natAdd (2 + e)) ∈ F.domain.carrier}, ?_⟩
  apply ((T.definable.preimage (leadingPart (2 + e) F.arity)).inter
    (((overGround F.domain).definable.image (leadingAppend F.arity)).preimage
      (dropExtra e F.arity))).congr
  intro v
  change (_ ∧ ∃ z ∈ F.domain.carrier, (leadingAppend F.arity ⟨z, Set.mem_univ _⟩).val =
    (dropExtra e F.arity ⟨v, Set.mem_univ _⟩).val) ↔ _
  apply and_congr_right
  intro hv
  constructor
  · rintro ⟨⟨ab, ξ⟩, hdom, he⟩
    obtain ⟨hab, rfl⟩ := (leadingAppend_dropExtra_iff ab ξ v).mp he
    have hΩ : rvTuple ab ∈ Ω.carrier := hab ▸ hT hv
    exact (U.uniform_domain ν ab (representative _) (hab.trans (representative_rv _).symm)
      hΩ _).mp hdom
  · intro hdom
    exact ⟨(representative _, _), hdom,
      (leadingAppend_dropExtra_iff _ _ v).mpr ⟨representative_rv _, rfl⟩⟩

private def presentationVolumeGen (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + e)))
    (hT : ∀ ⦃τ₀⦄, τ₀ ∈ T.carrier → τ₀ ∘ Fin.castAdd e ∈ Ω.carrier) :
    GammaGroundMap (presentationDomainGen U ν T hT)
      (groundUniv (rawRVSpace (M := 𝕌) (U.P ν).family.k)) := by
  let F := (U.P ν).family
  let G := (paramRVSpace 2 F.arity).prod (rawRVSpace F.k)
  let K := (rawRVSpace (M := 𝕌) (2 + F.arity)).prod (rawRVSpace F.k)
  let pack : realMap G K :=
    (((leadingAppend F.arity).comp (universalProductFst _ _ S_base.real)).pair
      (universalProductSnd _ _ S_base.real)).toUniv
  let source := rawRVSpace (M := 𝕌) ((2 + e) + F.arity)
  let target := rawRVSpace (M := 𝕌) F.k
  let project : realMap (source.prod target) K :=
    (((dropExtra e F.arity).comp (universalProductFst source target S_base.real)).pair
      (universalProductSnd source target S_base.real)).toUniv
  refine ⟨fun v => ⟨F.volume (representative ((v.val ∘ Fin.castAdd F.arity) ∘ Fin.castAdd e),
    v.val ∘ Fin.natAdd (2 + e)), Set.mem_univ _⟩, ?_⟩
  have hGraph :=
    (F.volume_definable.monoBase complexSubset (Set.empty_subset S_base.gamma)).image pack
  apply ((T.definable.preimage ((leadingPart (2 + e) F.arity).comp
    (universalProductFst _ _ S_base.real))).inter (hGraph.preimage project)).congr
  rintro ⟨v, s⟩
  change (v ∘ Fin.castAdd F.arity ∈ T.carrier ∧ ∃ z : G.Carrier,
    (z.1 ∈ F.domain.carrier ∧ F.volume z.1 = z.2) ∧
      ((leadingAppend F.arity ⟨z.1, Set.mem_univ _⟩).val, z.2) =
        ((dropExtra e F.arity ⟨v, Set.mem_univ _⟩).val, s)) ↔ _
  constructor
  · rintro ⟨hv, ⟨⟨⟨ab, ξ⟩, s'⟩, ⟨hdom, hvol⟩, he⟩⟩
    obtain ⟨hab, hξ⟩ := (leadingAppend_dropExtra_iff ab ξ v).mp (congrArg Prod.fst he)
    let rep := representative ((v ∘ Fin.castAdd F.arity) ∘ Fin.castAdd e)
    have hRV : rvTuple ab = rvTuple rep := hab.trans (representative_rv _).symm
    have hΩ : rvTuple ab ∈ Ω.carrier := hab ▸ hT hv
    refine ⟨⟨v, hv, hξ ▸ (U.uniform_domain ν ab rep hRV hΩ ξ).mp hdom⟩, rfl, ?_⟩
    change F.volume (rep, v ∘ Fin.natAdd (2 + e)) = s
    rw [← hξ, ← U.uniform_volume ν ab rep hRV hΩ ξ hdom, hvol]
    exact congrArg Prod.snd he
  · rintro ⟨⟨v, hv, hdom⟩, rfl, hs⟩
    exact ⟨hv, ((representative _, v ∘ Fin.natAdd (2 + e)), s), ⟨hdom, hs⟩,
      Prod.ext ((leadingAppend_dropExtra_iff _ _ v).mpr ⟨representative_rv _, rfl⟩) rfl⟩

/-- Equip the presentation domain with the designated map formed by appending the family volume
coordinates to the coordinates given by `R`. -/
def presentationObjectGen (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + e)))
    (hT : ∀ ⦃τ₀⦄, τ₀ ∈ T.carrier → τ₀ ∘ Fin.castAdd e ∈ Ω.carrier)
    (R : GammaGroundMap T (groundUniv (rawRVSpace k₀)))
    (hR : R.FiniteFibres) (hRn : ∀ (τ₀ : T) i, (R τ₀).val i ≠ 0) :
    RVObjectOver S_base (k₀ + (U.P ν).family.k) := by
  let F := (U.P ν).family
  let dom := presentationDomainGen U ν T hT
  let lead : GammaGroundMap dom T := GammaGroundMap.ofGlobal _ _ (leadingPart (2 + e) F.arity)
    (fun v => v.property.1)
  refine ⟨(2 + e) + F.arity, dom, pairRV (R.comp lead) (presentationVolumeGen U ν T hT), ?_, ?_⟩
  · intro s
    let s₀ : groundUniv (rawRVSpace k₀) := ⟨s.val ∘ Fin.castAdd F.k, Set.mem_univ _⟩
    let s₁ := s.val ∘ Fin.natAdd k₀
    let fibre (τ₀ : T) := {ξ | (representative (τ₀.val ∘ Fin.castAdd e), ξ) ∈ F.domain.carrier ∧
        F.volume (representative (τ₀.val ∘ Fin.castAdd e), ξ) = s₁}
    let S := ⋃ τ₀ ∈ {τ₀ : T | R τ₀ = s₀}, Fin.append τ₀.val '' fibre τ₀
    have hfinS : S.Finite := (hR s₀).biUnion (fun τ₀ _ =>
      (F.volume_finite (representative (τ₀.val ∘ Fin.castAdd e)) s₁).image (Fin.append τ₀.val))
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply hfinS.subset
    rintro v ⟨x, hx, rfl⟩
    let τ₀ := lead x
    have he : Fin.append (R τ₀).val (F.volume (representative (τ₀.val ∘ Fin.castAdd e),
        x.val ∘ Fin.natAdd (2 + e))) = s.val := congrArg Subtype.val hx
    obtain ⟨hRs, hVs⟩ := append_eq (he.trans (append_left_right s.val).symm)
    exact Set.mem_iUnion.mpr ⟨τ₀, Set.mem_iUnion.mpr ⟨Subtype.ext hRs,
      x.val ∘ Fin.natAdd (2 + e), ⟨x.property.2, hVs⟩, append_left_right x.val⟩⟩
  · intro x i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (Fin.append (R (lead x)).val _ (Fin.castAdd F.k j)).val ≠ iRVZero
      rw [Fin.append_left]
      exact fun h => hRn (lead x) j (Subtype.ext (h.trans RVOperations.zero_val.symm))
    · change (Fin.append (R (lead x)).val _ (Fin.natAdd k₀ j)).val ≠ iRVZero
      rw [Fin.append_right]
      exact F.volume_ne_zero _ x.property.2 j

private def mapFromGraph {Q R : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc S_base Q)
    (F : Q.Carrier → R.Carrier)
    (hF : GammaGroundDefinable ambient.hc S_base (Q.prod R) {z | z.1 ∈ D.carrier ∧ F z.1 = z.2}) :
    GammaGroundMap D (groundUniv R) := by
  refine ⟨fun x => ⟨F x.val, Set.mem_univ _⟩, hF.congr ?_⟩
  intro z
  exact ⟨fun ⟨hx, he⟩ => ⟨⟨z.1, hx⟩, rfl, he⟩, fun ⟨x, hx, he⟩ => ⟨hx ▸ x.property, hx ▸ he⟩⟩

private abbrev exactCoords (g f : GammaGroundMap A
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) (a : A) : Fin 2 → VFU :=
  ![(g a).val 0, (f a).val 0]

private theorem mem_exactFibres (z : (paramMixedSpace 2 n 0).Carrier) :
    z ∈ (exactFibres A g f).carrier ↔ ∃ x : A, z = (exactCoords g f x, x.val) := by
  constructor
  · rintro ⟨x, hx, hg, hf⟩
    refine ⟨x, Prod.ext ?_ hx.symm⟩
    funext i
    fin_cases i
    · exact hg.symm
    · exact hf.symm
  · rintro ⟨x, rfl⟩
    exact ⟨x, rfl, rfl, rfl⟩

private theorem tupleRV_append {a b : ℕ} (x : Fin a → VFU) (y : Fin b → VFU) :
    rvTuple (Fin.append x y) =
      Fin.append (rvTuple x) (rvTuple y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_left]
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_right]

/-- Compute the volume of `D` from a uniform exact presentation. The map to `A` and the auxiliary
VF tuple describe the points of `D`. On each RV label, the tuple given by `J` uniquely recovers
the two exact parameters and the auxiliary VF tuple. -/
theorem volume_presentation_gen {N d : ℕ}
    (U : UniformExactPresentation A g f Ω)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + e)))
    (hT : ∀ ⦃τ₀⦄, τ₀ ∈ T.carrier → τ₀ ∘ Fin.castAdd e ∈ Ω.carrier)
    (R : GammaGroundMap T (groundUniv (rawRVSpace k₀)))
    (hR : R.FiniteFibres) (hRn : ∀ (τ₀ : T) i, (R τ₀).val i ≠ 0)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) N 0))
    (π : D → A)
    (abD : GammaGroundMap D (groundUniv (rawVFSpace 2)))
    (aD : GammaGroundMap D (groundUniv (rawMixedSpace n 0)))
    (Y : GammaGroundMap D (groundUniv (rawVFSpace d)))
    (habD : ∀ x : D, (abD x).val = exactCoords g f (π x))
    (haD : ∀ x : D, (aD x).val = (π x).val)
    (hinj : Function.Injective (fun x : D => (π x, (Y x).val)))
    (τ : (Fin 2 → VFU) → (Fin d → VFU) → (Fin (2 + e) → RV0U))
    (hτ : ∀ ab y, τ ab y ∘ Fin.castAdd e = rvTuple ab)
    (Q : (Fin 2 → VFU) → (Fin d → VFU) → Prop)
    (J : (Fin 2 → VFU) → (Fin d → VFU) → (Fin k₀ → VFU))
    (JD : GammaGroundMap D (groundUniv (rawVFSpace k₀)))
    (τD : GammaGroundMap D (groundUniv (rawRVSpace (2 + e))))
    (hJD : ∀ x : D, (JD x).val = J (exactCoords g f (π x)) (Y x).val)
    (hτD : ∀ x : D, (τD x).val = τ (exactCoords g f (π x)) (Y x).val)
    (hmem : ∀ (a : A) y, (∃ x : D, π x = a ∧ (Y x).val = y) ↔
      τ (exactCoords g f a) y ∈ T.carrier ∧ Q (exactCoords g f a) y)
    (hJ : ∀ (τ₀ : T) ab y, τ ab y = τ₀.val → Q ab y → rvTuple (J ab y) = (R τ₀).val)
    (hrestore : ∀ (τ₀ : T) az, rvTuple az = (R τ₀).val →
      ∃! z : (Fin 2 → VFU) × (Fin d → VFU), τ z.1 z.2 = τ₀.val ∧ Q z.1 z.2 ∧ J z.1 z.2 = az) :
    VolObj (vfSetObject D) = ∑ ν,
      ThetaEquiv (Eb S_context (rvModPClass (presentationObjectGen U ν T hT R hR hRn))) := by
  let E : GammaGroundMap D (groundUniv (paramMixedSpace 2 n 0)) := (abD.pair aD).toUniv
  have hE (x : D) : (E x).val = (exactCoords g f (π x), (π x).val) := Prod.ext (habD x) (haD x)
  have hm (x : D) : τ (exactCoords g f (π x)) (Y x).val ∈ T.carrier ∧
      Q (exactCoords g f (π x)) (Y x).val := (hmem _ _).mp ⟨x, rfl, rfl⟩
  let P (ν : Fin U.N) := U.P ν
  let X (ν : Fin U.N) := presentationObjectGen U ν T hT R hR hRn
  let piece (ν : Fin U.N) := E.preimage (overGround (P ν).piece)
  have hpiece (ν : Fin U.N) (x : D) :
      x.val ∈ (piece ν).carrier ↔ (E x).val ∈ (P ν).piece.carrier := by
    constructor
    · rintro ⟨x', hx', hmem'⟩
      have he : x' = x := Subtype.ext hx'
      exact he ▸ hmem'
    · exact fun hmem' => ⟨x, rfl, hmem'⟩
  have hsub (ν : Fin U.N) : (piece ν).carrier ⊆ D.carrier := E.preimage_subset _
  have hdis (i j : Fin U.N) (hne : i ≠ j) : Disjoint (piece i).carrier (piece j).carrier := by
    rw [Set.disjoint_left]
    intro x hi hj
    let y : D := ⟨x, hsub i hi⟩
    exact Set.disjoint_left.mp (U.disjoint i j hne) ((hpiece i y).mp hi) ((hpiece j y).mp hj)
  have hcov (x) : x ∈ D.carrier ↔ ∃ ν, x ∈ (piece ν).carrier := by
    constructor
    · intro hx
      let z : D := ⟨x, hx⟩
      have hz : (E z).val ∈ ⋃ ν, (P ν).piece.carrier := by
        rw [U.cover]
        refine ⟨(mem_exactFibres _).mpr ⟨π z, hE z⟩, ?_⟩
        change rvTuple (E z).val.1 ∈ Ω.carrier
        rw [hE, ← hτ _ (Y z).val]
        exact hT (hm z).1
      obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hz
      exact ⟨ν, (hpiece ν z).mpr hν⟩
    · rintro ⟨ν, hν⟩
      exact hsub ν hν
  have hbij (ν : Fin U.N) : GammaGroundBijection (piece ν) (liftRV (X ν)).domain := by
    let p := P ν
    let F := p.family
    let j := F.k
    let l := F.arity
    let toD (x : piece ν) : D := ⟨x.val, hsub ν x.property⟩
    let Yx (x : piece ν) := (Y (toD x)).val
    let Eν := (E.restrict (hsub ν)).corestrict (B' := overGround p.piece)
      (fun x => (hpiece ν (toD x)).mp x.property)
    let L := (mapFromGraph (R := paramMixedSpace 2 j l) (overGround p.piece) p.map
      (p.map_definable.monoBase complexSubset (Set.empty_subset S_base.gamma))).comp Eν
    let S := rawMixedSpace (M := 𝕌) j l
    let yz := (globalMap (universalProductSnd (rawVFSpace 2) S S_base.real)).comp L
    let y := (globalMap (universalProductFst (rawVFSpace j) (rawRVSpace l) S_base.real)).comp yz
    let ξ := (globalMap (universalProductSnd (rawVFSpace j) (rawRVSpace l) S_base.real)).comp yz
    let φ := (pairVF (JD.restrict (hsub ν)) y).pair (pairRV (τD.restrict (hsub ν)) ξ)
    have he (x : piece ν) : (Eν x).val = (exactCoords g f (π (toD x)), (π (toD x)).val) :=
      hE (toD x)
    have hφ (x : piece ν) : (φ x).val =
        (Fin.append (J (Eν x).val.1 (Yx x)) (p.map (Eν x).val).2.1,
          Fin.append (τ (Eν x).val.1 (Yx x)) (p.map (Eν x).val).2.2) := by
      change (Fin.append (JD (toD x)).val _, Fin.append (τD (toD x)).val _) = _
      have he' : exactCoords g f (π (toD x)) = (Eν x).val.1 :=
        (congrArg Prod.fst (he x)).symm
      rw [hJD, hτD, he']
      rfl
    have hmν (x : piece ν) : τ (Eν x).val.1 (Yx x) ∈ T.carrier ∧ Q (Eν x).val.1 (Yx x) := by
      rw [he]
      exact hm (toD x)
    have hInto (x : piece ν) : (φ x).val ∈ (liftRV (X ν)).domain.carrier := by
      rw [hφ]
      let ab := (Eν x).val.1
      let w := p.map (Eν x).val
      let τ₀ : T := ⟨τ ab (Yx x), (hmν x).1⟩
      have hfst : w.1 = ab := p.map_fst _ (Eν x).property
      have hl : (ab, w.2.2) ∈ F.domain.carrier ∧ F.volume (ab, w.2.2) = rvTuple w.2.1 := by
        have hw : w ∈ F.liftCarrier := p.map_image ▸ Set.mem_image_of_mem p.map (Eν x).property
        change (w.1, w.2.2) ∈ F.domain.carrier ∧ _ at hw
        rwa [hfst] at hw
      have hτ₀ : τ₀.val ∘ Fin.castAdd e = rvTuple ab := hτ ab (Yx x)
      let rep := representative (τ₀.val ∘ Fin.castAdd e)
      have hr : rvTuple ab = rvTuple rep := hτ₀.symm.trans (representative_rv _).symm
      have hΩ : rvTuple ab ∈ Ω.carrier := hτ₀ ▸ hT τ₀.property
      have hd := (U.uniform_domain ν ab rep hr hΩ _).mp hl.1
      have hv := U.uniform_volume ν ab rep hr hΩ _ hl.1
      have hleft : Fin.append τ₀.val w.2.2 ∘ Fin.castAdd l = τ₀.val :=
        funext fun i => Fin.append_left _ _ i
      have hright : Fin.append τ₀.val w.2.2 ∘ Fin.natAdd (2 + e) = w.2.2 :=
        funext fun i => Fin.append_right _ _ i
      let v : (X ν).domain := ⟨Fin.append τ₀.val w.2.2, by
        change Fin.append τ₀.val w.2.2 ∘ Fin.castAdd l ∈ T.carrier ∧
          (representative ((Fin.append τ₀.val w.2.2 ∘ Fin.castAdd l) ∘ Fin.castAdd e),
            Fin.append τ₀.val w.2.2 ∘ Fin.natAdd (2 + e)) ∈ F.domain.carrier
        rw [hleft, hright]
        exact ⟨τ₀.property, hd⟩⟩
      refine ⟨v, rfl, ?_⟩
      change Fin.append (R ⟨v.val ∘ Fin.castAdd l, v.property.1⟩).val
        (F.volume (representative ((v.val ∘ Fin.castAdd l) ∘ Fin.castAdd e),
          v.val ∘ Fin.natAdd (2 + e))) = rvTuple (Fin.append (J ab (Yx x)) w.2.1)
      rw [tupleRV_append]
      apply congrArg₂ Fin.append
      · have hu : (⟨v.val ∘ Fin.castAdd l, v.property.1⟩ : T) = τ₀ := Subtype.ext hleft
        rw [hu]
        exact (hJ τ₀ ab (Yx x) rfl (hmν x).2).symm
      · change F.volume (representative ((Fin.append τ₀.val w.2.2 ∘ Fin.castAdd l) ∘ Fin.castAdd e),
          Fin.append τ₀.val w.2.2 ∘ Fin.natAdd (2 + e)) = _
        rw [hleft, hright]
        exact hv.symm.trans hl.2
    refine ⟨φ.corestrict hInto, ?_, ?_⟩
    · intro x x' hx
      have hp := congrArg Subtype.val hx
      change (φ x).val = (φ x').val at hp
      rw [hφ, hφ] at hp
      obtain ⟨hj, hy⟩ := append_eq (congrArg Prod.fst hp)
      obtain ⟨hr, hξ⟩ := append_eq (congrArg Prod.snd hp)
      let τ₀ : T := ⟨τ (Eν x).val.1 (Yx x), (hmν x).1⟩
      obtain ⟨_, _, hz⟩ := hrestore τ₀ (J (Eν x).val.1 (Yx x)) (hJ τ₀ _ _ rfl (hmν x).2)
      have hEq : ((Eν x).val.1, Yx x) = ((Eν x').val.1, Yx x') :=
        (hz _ ⟨rfl, (hmν x).2, rfl⟩).trans (hz _ ⟨hr.symm, (hmν x').2, hj.symm⟩).symm
      have hp' := Prod.ext ((p.map_fst _ (Eν x).property).trans
        ((congrArg Prod.fst hEq).trans (p.map_fst _ (Eν x').property).symm)) (Prod.ext hy hξ)
      have hEν := p.map_injOn (Eν x).property (Eν x').property hp'
      have ha : π (toD x) = π (toD x') :=
        Subtype.ext (congrArg Prod.snd ((he x).symm.trans (hEν.trans (he x'))))
      have hyy := congrArg Prod.snd hEq
      have hxx := hinj (Prod.ext ha hyy)
      exact Subtype.ext (congrArg (fun z : D => z.val) hxx)
    · rintro ⟨z, v, hv, hvol⟩
      let τ₀ : T := ⟨v.val ∘ Fin.castAdd l, v.property.1⟩
      let t := v.val ∘ Fin.natAdd (2 + e)
      let az := z.1 ∘ Fin.castAdd j
      let y₀ := z.1 ∘ Fin.natAdd k₀
      let rep := representative (τ₀.val ∘ Fin.castAdd e)
      change Fin.append (R τ₀).val (F.volume (rep, t)) = _ at hvol
      have hvol' : Fin.append (R τ₀).val (F.volume (rep, t)) =
          Fin.append (rvTuple az) (rvTuple y₀) := by
        have hs : Fin.append az y₀ = z.1 := append_left_right _
        exact hvol.trans ((congrArg rvTuple hs.symm).trans (tupleRV_append az y₀))
      obtain ⟨hAz, hY⟩ := append_eq hvol'
      obtain ⟨⟨ab, yExtra⟩, ⟨hLabel, hQ, hJab⟩, _⟩ := hrestore τ₀ az hAz.symm
      have hAb : rvTuple ab = τ₀.val ∘ Fin.castAdd e := by rw [← hLabel, hτ]
      have hRV : rvTuple ab = rvTuple rep := hAb.trans (representative_rv _).symm
      have hΩ : rvTuple ab ∈ Ω.carrier := hAb ▸ hT τ₀.property
      have hdom := (U.uniform_domain ν ab rep hRV hΩ t).mpr v.property.2
      have hl : (ab, (y₀, t)) ∈ F.liftCarrier :=
        ⟨hdom, (U.uniform_volume ν ab rep hRV hΩ t hdom).trans hY⟩
      obtain ⟨w, hw, hwmap⟩ := p.map_image.symm ▸ hl
      obtain ⟨a, ha⟩ := (mem_exactFibres w).mp (p.piece_subset hw)
      have hwab : w.1 = ab := (p.map_fst w hw).symm.trans (congrArg Prod.fst hwmap)
      have hAab : exactCoords g f a = ab := (congrArg Prod.fst ha).symm.trans hwab
      obtain ⟨xD, hxπ, hxY⟩ := (hmem a yExtra).mpr (by rw [hAab, hLabel]; exact ⟨τ₀.property, hQ⟩)
      have hex : (E xD).val = w := by rw [hE, hxπ, ha]
      let xP : piece ν := ⟨xD.val, (hpiece ν xD).mpr (hex.symm ▸ hw)⟩
      have hxPD : toD xP = xD := Subtype.ext rfl
      have heP : (Eν xP).val = w := by
        change (E (toD xP)).val = w
        rwa [hxPD]
      have hYP : Yx xP = yExtra := by
        change (Y (toD xP)).val = yExtra
        rwa [hxPD]
      refine ⟨xP, Subtype.ext ?_⟩
      change (φ xP).val = z
      rw [hφ, heP, hwmap, hwab, hYP, hJab, hLabel]
      exact Prod.ext (append_left_right _) ((append_left_right v.val).trans hv)
  have hint : hkIntegral S_context (vfClass (vfSetObject D)) = ∑ ν, rvModPClass (X ν) := by
    change hkIntegral S_context (nativeVFClass (vfSetObject D)) = _
    rw [nativeVFClass_finite_partition (vfSetObject D) piece hdis hcov, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [nativeVFClass_bijection _ (liftRV (X ν)) (hbij ν)]
    exact hkIntegral_lift S_context (X ν)
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, map_sum, map_sum]
  rfl

/-- The bounded Euler evaluation of a presentation piece is independent of the designated map
`R` and its degree, since all these objects have the same RV domain. -/
theorem Eb_presentationObjectGen_eq {k₀' : ℕ}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + e)))
    (hT : ∀ ⦃τ₀⦄, τ₀ ∈ T.carrier → τ₀ ∘ Fin.castAdd e ∈ Ω.carrier)
    (R : GammaGroundMap T (groundUniv (rawRVSpace k₀)))
    (R' : GammaGroundMap T (groundUniv (rawRVSpace k₀')))
    (hR : R.FiniteFibres) (hRn : ∀ (τ₀ : T) i, (R τ₀).val i ≠ 0)
    (hR' : R'.FiniteFibres) (hRn' : ∀ (τ₀ : T) i, (R' τ₀).val i ≠ 0) :
    Eb S_context (rvModPClass (presentationObjectGen U ν T hT R hR hRn)) =
      Eb S_context (rvModPClass (presentationObjectGen U ν T hT R' hR' hRn')) :=
  Eb_depends_only_on_domain S_context _ _ (GammaGroundBijection.ofCarrierEq rfl)

end NewtonTree.Section5
