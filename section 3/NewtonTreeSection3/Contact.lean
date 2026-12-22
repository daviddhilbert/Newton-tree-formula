import NewtonTreeSection3.Terms
import NewtonTreeSection3.Dominance
import NewtonTreeSection3.Hensel

/-! # Section 3: the cancellation at simple roots (Theorem 3.2 (d))

Let `q = p/r` be an edge slope of `P`, `(i, j) = V = faceBase P q` the base point of its face,
`m(u, w) = i vrv(u) + j vrv(w)` for `u, w ∈ RV`, and `c` a root of the edge polynomial `Q_q`.

* `edge_value_gt` and `edge_hensel` (module `Hensel`, Step 5): the value of `P(a, b)` on `Ω_{q,c}`
  and the bijection `b ↦ P(a, b)` from `rv(b)^♯` onto a ball, for a simple root `c`;
* **Theorem 3.2 (d)** (`theorem_3_2_d`): for a pair admitting a uniform exact presentation on
  `Ω_{q,c}` and a simple root `c` of `Q_q`, `C_q(c) = −D^A_q(c)`, that is, `K_q(c) = 0`; in particular
  (`theorem_3_2_d_exceptional`) `K_q(c) = 0` whenever `(q, c)` lies outside a set `E(A, G, F)` of
  Lemma 2.7.

A simple root is a root of multiplicity one: `(edgePoly P q).rootMultiplicity c = 1`. -/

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
open DiamondIntegral.Section5.PuiseuxOriginal DiamondIntegral.Section8.Truncation
open DiamondIntegral.Section8.Closed (ambient)
open AllExponent.Section2 AllExponent.Section3 AllExponent.Section5 AllExponent.Section6
open AllExponent.Section7
open AllExponent.Section4 hiding pairMap pairMap_graph_definable
open NewtonTree.Section2

section ContactHelpers

open SpecialTransformations.DefinableGeometry
open DiamondIntegral.Section5

private abbrev groundUniv (Q : Space LRV 𝕌) := GammaGroundDefSet.univ ambient.hc S_base Q

private abbrev realMap (Q R : Space LRV 𝕌) :=
  Map (DefSet.univ Q S_base.real) (DefSet.univ R S_base.real)

private theorem complexSubset : C_base.real ⊆ S_base.real :=
  DiamondIntegral.Section8.Remark815.CC_sub_real ambient

private abbrev overGround {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc C_base Q) :=
  D.monoBase complexSubset (Set.empty_subset _)

private def extendMap {Q R : Space LRV 𝕌} {D : GammaGroundDefSet ambient.hc C_base Q}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base R)) :
    GammaGroundMap (overGround D) (groundUniv R) :=
  (h.monoBase complexSubset (Set.empty_subset _)).toUniv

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

private abbrev cancelRVPair (ab : Fin 2 → VFU) : Fin 2 → RV0U := fun i => rvU (ab i)

private theorem cancelRVPair_pair (a b : VFU) :
    cancelRVPair ![a, b] = ![rvU a, rvU b] := by
  funext i
  fin_cases i <;> rfl

private def representative (uw : Fin 2 → RV0U) : Fin 2 → VFU :=
  Classical.choose (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private theorem representative_rv (uw : Fin 2 → RV0U) : cancelRVPair (representative uw) = uw :=
  Classical.choose_spec (DiamondIntegral.Section2.tupleRV_surjective (M := 𝕌) uw)

private def leadingAppend (l : ℕ) : realMap (paramRVSpace 2 l) (rawRVSpace (2 + l)) :=
  (rvAppendMap S_base.real 2 l).comp
    ((((universalTupleRVMap S_base.real 2).comp
      (universalProductFst (rawVFSpace 2) (rawRVSpace l) S_base.real)).pair
      (universalProductSnd (rawVFSpace 2) (rawRVSpace l) S_base.real)).toUniv)

private def leadingPart (l : ℕ) : realMap (rawRVSpace (2 + l)) (rawRVSpace 2) :=
  rvSelectCoordinates (Fin.castAdd l) (DefSet.univ (rawRVSpace (2 + l)) S_base.real)

private theorem append_left_right {α : Type} {a b : ℕ} (v : Fin (a + b) → α) :
    Fin.append (v ∘ Fin.castAdd b) (v ∘ Fin.natAdd a) = v := Fin.append_castAdd_natAdd

private theorem append_eq {α : Type} {a b : ℕ} {x x' : Fin a → α} {y y' : Fin b → α}
    (h : Fin.append x y = Fin.append x' y') : x = x' ∧ y = y' :=
  ⟨funext fun i => by simpa only [Fin.append_left] using congrFun h (Fin.castAdd b i),
    funext fun i => by simpa only [Fin.append_right] using congrFun h (Fin.natAdd a i)⟩

private theorem leadingAppend_iff {l : ℕ} (ab : Fin 2 → VFU) (ξ : Fin l → RV0U)
    (v : Fin (2 + l) → RV0U) :
    (leadingAppend l ⟨(ab, ξ), Set.mem_univ _⟩).val = v ↔
      cancelRVPair ab = v ∘ Fin.castAdd l ∧ ξ = v ∘ Fin.natAdd 2 := by
  change Fin.append (cancelRVPair ab) ξ = v ↔ _
  constructor
  · rintro rfl
    exact ⟨funext fun i => (Fin.append_left _ _ i).symm,
      funext fun i => (Fin.append_right _ _ i).symm⟩
  · rintro ⟨hab, hξ⟩
    rw [hab, hξ, append_left_right]

section PresentationHelpers

variable {n : ℕ} {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
  {g f : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}

/-- Combine the leading RV pair with the RV family labels of a uniform exact presentation. -/
private def presentationDomain {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) (2 + (U.P ν).family.arity)) := by
  let F := (U.P ν).family
  refine ⟨{v | v ∘ Fin.castAdd F.arity ∈ T.carrier ∧
    (representative (v ∘ Fin.castAdd F.arity), v ∘ Fin.natAdd 2) ∈ F.domain.carrier}, ?_⟩
  apply ((T.definable.preimage (leadingPart F.arity)).inter
    ((overGround F.domain).definable.image (leadingAppend F.arity))).congr
  intro v
  change (_ ∧ ∃ z ∈ F.domain.carrier, (leadingAppend F.arity ⟨z, Set.mem_univ _⟩).val = v) ↔ _
  apply and_congr_right
  intro hv
  constructor
  · rintro ⟨⟨ab, ξ⟩, hdom, he⟩
    obtain ⟨hab, rfl⟩ := (leadingAppend_iff ab ξ v).mp he
    have hΩ : cancelRVPair ab ∈ Ω.carrier := by rw [hab]; exact hT hv
    exact (U.uniform_domain ν ab (representative _) (hab.trans (representative_rv _).symm)
      hΩ _).mp hdom
  · intro hdom
    exact ⟨(representative _, _), hdom,
      (leadingAppend_iff _ _ v).mpr ⟨representative_rv _, rfl⟩⟩

private def presentationVolume {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) : GammaGroundMap (presentationDomain U ν T hT)
      (groundUniv (rawRVSpace (M := 𝕌) (U.P ν).family.k)) := by
  let F := (U.P ν).family
  let G := (paramRVSpace 2 F.arity).prod (rawRVSpace F.k)
  let pack : realMap G ((rawRVSpace (2 + F.arity)).prod (rawRVSpace F.k)) :=
    (((leadingAppend F.arity).comp (universalProductFst _ _ S_base.real)).pair
      (universalProductSnd _ _ S_base.real)).toUniv
  refine ⟨fun v => ⟨F.volume (representative (v.val ∘ Fin.castAdd F.arity), v.val ∘ Fin.natAdd 2),
    Set.mem_univ _⟩, ?_⟩
  have hGraph :=
    (F.volume_definable.monoBase complexSubset (Set.empty_subset S_base.gamma)).image pack
  apply ((T.definable.preimage ((leadingPart F.arity).comp
    (universalProductFst _ _ S_base.real))).inter hGraph).congr
  rintro ⟨v, s⟩
  change (v ∘ Fin.castAdd F.arity ∈ T.carrier ∧ ∃ z : G.Carrier,
    (z.1 ∈ F.domain.carrier ∧ F.volume z.1 = z.2) ∧
      ((leadingAppend F.arity ⟨z.1, Set.mem_univ _⟩).val, z.2) = (v, s)) ↔ _
  constructor
  · rintro ⟨hv, ⟨⟨⟨ab, ξ⟩, s'⟩, ⟨hdom, hvol⟩, he⟩⟩
    obtain ⟨hab, hξ⟩ := (leadingAppend_iff ab ξ v).mp (congrArg Prod.fst he)
    have hRV := hab.trans (representative_rv _).symm
    have hΩ : cancelRVPair ab ∈ Ω.carrier := hab ▸ hT hv
    refine ⟨⟨v, hv, hξ ▸ (U.uniform_domain ν ab (representative _) hRV hΩ ξ).mp hdom⟩, rfl, ?_⟩
    change F.volume (representative _, v ∘ Fin.natAdd 2) = s
    exact (congrArg (fun t => F.volume (representative (v ∘ Fin.castAdd F.arity), t)) hξ.symm).trans
      ((U.uniform_volume ν ab (representative _) hRV hΩ ξ hdom).symm.trans
        (hvol.trans (congrArg Prod.snd he)))
  · rintro ⟨⟨v, hv, hdom⟩, rfl, hs⟩
    exact ⟨hv, ((representative _, v ∘ Fin.natAdd 2), s), ⟨hdom, hs⟩,
      Prod.ext ((leadingAppend_iff _ _ v).mpr ⟨representative_rv _, rfl⟩) rfl⟩

private def presentationObject {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω) (ν : Fin U.N)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) (R : GammaGroundMap T (groundUniv (rawRVSpace 2)))
    (hR : R.FiniteFibres) (hRn : ∀ (uw : T) i, (R uw).val i ≠ 0) :
    RVObjectOver S_base (2 + (U.P ν).family.k) := by
  let F := (U.P ν).family
  let dom := presentationDomain U ν T hT
  let lead : GammaGroundMap dom T := GammaGroundMap.ofGlobal _ _ (leadingPart F.arity)
    (fun v => v.property.1)
  refine ⟨2 + F.arity, dom, pairRV (R.comp lead) (presentationVolume U ν T hT), ?_, ?_⟩
  · intro s
    let s₀ : groundUniv (rawRVSpace 2) := ⟨s.val ∘ Fin.castAdd F.k, Set.mem_univ _⟩
    let s₁ := s.val ∘ Fin.natAdd 2
    let fibre (uw : T) := {ξ | (representative uw.val, ξ) ∈ F.domain.carrier ∧
        F.volume (representative uw.val, ξ) = s₁}
    have hfin := (hR s₀).biUnion (fun uw _ => (F.volume_finite (representative uw.val) s₁).image
      (Fin.append uw.val))
    let S := ⋃ uw ∈ {uw : T | R uw = s₀}, Fin.append uw.val '' fibre uw
    have hfinS : S.Finite := hfin
    apply Set.Finite.of_finite_image (f := Subtype.val) _ Subtype.val_injective.injOn
    apply hfinS.subset
    rintro v ⟨x, hx, rfl⟩
    let uw := lead x
    have he : Fin.append (R uw).val (F.volume (representative uw.val, x.val ∘ Fin.natAdd 2)) =
        s.val := congrArg Subtype.val hx
    have hrs : R uw = s₀ := by
      apply Subtype.ext
      funext i
      simpa only [s₀, Function.comp_apply, Fin.append_left] using congrFun he (Fin.castAdd F.k i)
    have hvs : F.volume (representative uw.val, x.val ∘ Fin.natAdd 2) = s₁ := by
      funext i
      simpa only [s₁, Function.comp_apply, Fin.append_right] using congrFun he (Fin.natAdd 2 i)
    exact Set.mem_iUnion.mpr ⟨uw, Set.mem_iUnion.mpr ⟨hrs,
      x.val ∘ Fin.natAdd 2, ⟨x.property.2, hvs⟩, append_left_right x.val⟩⟩
  · intro x i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change (Fin.append (R (lead x)).val _ (Fin.castAdd F.k j)).val ≠ iRVZero
      rw [Fin.append_left]
      exact fun h => hRn (lead x) j (Subtype.ext (h.trans RVOperations.zero_val.symm))
    · change (Fin.append (R (lead x)).val _ (Fin.natAdd 2 j)).val ≠ iRVZero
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
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) (x : A) : Fin 2 → VFU :=
  ![(g x).val 0, (f x).val 0]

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
    DiamondIntegral.Section2.tupleRV 𝕌 (Fin.append x y) =
      Fin.append (DiamondIntegral.Section2.tupleRV 𝕌 x) (DiamondIntegral.Section2.tupleRV 𝕌 y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_left]
  · simp only [DiamondIntegral.Section2.tupleRV, Fin.append_right]

/-- Volume formula for a subset of `A` presented by changing the two `VF` coordinates via a map
`J` whose fibers over each leading pair are unique. -/
private theorem volume_presentation {Ω : GammaGroundDefSet ambient.hc C_base (rawRVSpace (M := 𝕌) 2)}
    (U : UniformExactPresentation A g f Ω)
    (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2))
    (hT : T.carrier ⊆ Ω.carrier) (R : GammaGroundMap T (groundUniv (rawRVSpace 2)))
    (hR : R.FiniteFibres) (hRn : ∀ (uw : T) i, (R uw).val i ≠ 0)
    (D : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0))
    (hD : D.carrier ⊆ A.carrier) (Q : (Fin 2 → VFU) → Prop)
    (hmem : ∀ x : A,
      x.val ∈ D.carrier ↔ cancelRVPair (exactCoords g f x) ∈ T.carrier ∧ Q (exactCoords g f x))
    (J : (Fin 2 → VFU) → (Fin 2 → VFU))
    (H : GammaGroundMap D (groundUniv (rawVFSpace 2)))
    (hH : ∀ x : D, (H x).val = J (exactCoords g f ⟨x.val, hD x.property⟩))
    (hJ : ∀ (uw : T) ab, cancelRVPair ab = uw.val → Q ab → cancelRVPair (J ab) = (R uw).val)
    (hrestore : ∀ (uw : T) az, cancelRVPair az = (R uw).val →
      ∃! ab, cancelRVPair ab = uw.val ∧ Q ab ∧ J ab = az) :
    VolObj (vfSetObject D) = ∑ ν,
      ThetaEquiv (Eb S_context (rvModPClass (presentationObject U ν T hT R hR hRn))) := by
  let abD : GammaGroundMap D (groundUniv (rawVFSpace 2)) :=
    (pairVF (extendMap g) (extendMap f)).restrict hD
  have habD (x : D) : (abD x).val = exactCoords g f ⟨x.val, hD x.property⟩ := by
    funext i
    fin_cases i <;> rfl
  let E : GammaGroundMap D (groundUniv (paramMixedSpace 2 n 0)) :=
    (abD.pair (GammaGroundMap.id D)).toUniv
  let P (ν : Fin U.N) := U.P ν
  let X (ν : Fin U.N) := presentationObject U ν T hT R hR hRn
  let piece (ν : Fin U.N) := E.preimage (overGround (P ν).piece)
  have hpiece (ν : Fin U.N) (x : D) :
      x.val ∈ (piece ν).carrier ↔ (E x).val ∈ (P ν).piece.carrier := by
    constructor
    · rintro ⟨x', hx', hm⟩
      have he : x' = x := Subtype.ext hx'
      exact he ▸ hm
    · exact fun hm => ⟨x, rfl, hm⟩
  have hsub (ν : Fin U.N) : (piece ν).carrier ⊆ D.carrier := E.preimage_subset _
  have hdis (i j : Fin U.N) (hne : i ≠ j) : Disjoint (piece i).carrier (piece j).carrier := by
    rw [Set.disjoint_left]
    intro x hi hj
    let y : D := ⟨x, hsub i hi⟩
    exact Set.disjoint_left.mp (U.disjoint i j hne) ((hpiece i y).mp hi) ((hpiece j y).mp hj)
  have hcov (x) : x ∈ D.carrier ↔ ∃ ν, x ∈ (piece ν).carrier := by
    constructor
    · intro hx
      let y : D := ⟨x, hx⟩
      let a : A := ⟨x, hD hx⟩
      have he : (E y).val = (exactCoords g f a, x) := Prod.ext (habD y) rfl
      have hm : (E y).val ∈ ⋃ ν, (P ν).piece.carrier := by
        rw [U.cover]
        exact ⟨(mem_exactFibres _).mpr ⟨a, he⟩, hT (by rw [he]; exact ((hmem a).mp hx).1)⟩
      obtain ⟨ν, hν⟩ := Set.mem_iUnion.mp hm
      exact ⟨ν, (hpiece ν y).mpr hν⟩
    · rintro ⟨ν, hν⟩
      exact hsub ν hν
  have hbij (ν : Fin U.N) : GammaGroundBijection (piece ν) (liftRV (X ν)).domain := by
    let p := P ν
    let F := p.family
    let j := F.k
    let l := F.arity
    let e := (E.restrict (hsub ν)).corestrict (B' := overGround p.piece)
      (fun x => (hpiece ν ⟨x.val, hsub ν x.property⟩).mp x.property)
    let L := (mapFromGraph (R := paramMixedSpace 2 j l) (overGround p.piece) p.map
      (p.map_definable.monoBase complexSubset (Set.empty_subset S_base.gamma))).comp e
    let S := rawMixedSpace (M := 𝕌) j l
    let yz := (globalMap (universalProductSnd (rawVFSpace 2) S S_base.real)).comp L
    let y := (globalMap (universalProductFst (rawVFSpace j) (rawRVSpace l) S_base.real)).comp yz
    let ξ := (globalMap (universalProductSnd (rawVFSpace j) (rawRVSpace l) S_base.real)).comp yz
    let rvAB := (globalMap (universalTupleRVMap S_base.real 2)).comp (abD.restrict (hsub ν))
    let φ := pairVF (H.restrict (hsub ν)) y |>.pair (pairRV rvAB ξ)
    have hφ (x : piece ν) : (φ x).val =
        (Fin.append (J (e x).val.1) (p.map (e x).val).2.1,
          Fin.append (cancelRVPair (e x).val.1) (p.map (e x).val).2.2) := by
      change (Fin.append (H ⟨x.val, hsub ν x.property⟩).val _, _) = _
      rw [hH, ← habD ⟨x.val, hsub ν x.property⟩]
      rfl
    have he (x : piece ν) :
        (e x).val = (exactCoords g f ⟨x.val, hD (hsub ν x.property)⟩, x.val) :=
      Prod.ext (habD _) rfl
    have hm (x : piece ν) : cancelRVPair (e x).val.1 ∈ T.carrier ∧ Q (e x).val.1 := by
      rw [he]
      exact (hmem _).mp (hsub ν x.property)
    have hInto (x : piece ν) : (φ x).val ∈ (liftRV (X ν)).domain.carrier := by
      rw [hφ]
      let ab := (e x).val.1
      let w := p.map (e x).val
      let uw : T := ⟨cancelRVPair ab, (hm x).1⟩
      have hfst : w.1 = ab := p.map_fst _ (e x).property
      have hl : (ab, w.2.2) ∈ F.domain.carrier ∧
          F.volume (ab, w.2.2) = DiamondIntegral.Section2.tupleRV 𝕌 w.2.1 := by
        have hw : w ∈ F.liftCarrier := p.map_image ▸ Set.mem_image_of_mem p.map (e x).property
        change (w.1, w.2.2) ∈ F.domain.carrier ∧ _ at hw
        rwa [hfst] at hw
      have hr : cancelRVPair ab = cancelRVPair (representative uw.val) := (representative_rv _).symm
      have hd := (U.uniform_domain ν ab (representative uw.val) hr (hT uw.property) _).mp hl.1
      have hv := U.uniform_volume ν ab (representative uw.val) hr (hT uw.property) _ hl.1
      have hleft : Fin.append uw.val w.2.2 ∘ Fin.castAdd l = uw.val :=
        funext fun i => Fin.append_left _ _ i
      have hright : Fin.append uw.val w.2.2 ∘ Fin.natAdd 2 = w.2.2 :=
        funext fun i => Fin.append_right _ _ i
      let v : (X ν).domain := ⟨Fin.append uw.val w.2.2, by
        change Fin.append uw.val w.2.2 ∘ Fin.castAdd l ∈ T.carrier ∧
          (representative (Fin.append uw.val w.2.2 ∘ Fin.castAdd l),
            Fin.append uw.val w.2.2 ∘ Fin.natAdd 2) ∈ F.domain.carrier
        exact ⟨hleft.symm ▸ uw.property, hleft.symm ▸ hright.symm ▸ hd⟩⟩
      refine ⟨v, rfl, ?_⟩
      change Fin.append (R ⟨v.val ∘ Fin.castAdd l, _⟩).val
        (F.volume (representative (v.val ∘ Fin.castAdd l), v.val ∘ Fin.natAdd 2)) =
          DiamondIntegral.Section2.tupleRV 𝕌 (Fin.append (J ab) w.2.1)
      rw [tupleRV_append]
      apply congrArg₂ Fin.append
      · have hu : (⟨v.val ∘ Fin.castAdd l, v.property.1⟩ : T) = uw :=
          Subtype.ext (funext fun i => Fin.append_left _ _ i)
        rw [hu]
        exact (hJ uw ab rfl (hm x).2).symm
      · change F.volume (representative (Fin.append uw.val w.2.2 ∘ Fin.castAdd l),
          Fin.append uw.val w.2.2 ∘ Fin.natAdd 2) = _
        rw [hleft, hright]
        exact hv.symm.trans hl.2
    refine ⟨φ.corestrict hInto, ?_, ?_⟩
    · intro x x' hx
      have hp := congrArg Subtype.val hx
      change (φ x).val = (φ x').val at hp
      rw [hφ, hφ] at hp
      obtain ⟨hj, hy⟩ := append_eq (congrArg Prod.fst hp)
      obtain ⟨hr, hξ⟩ := append_eq (congrArg Prod.snd hp)
      let uw : T := ⟨cancelRVPair (e x).val.1, (hm x).1⟩
      obtain ⟨ab, _, hab⟩ := hrestore uw (J (e x).val.1) (hJ uw _ rfl (hm x).2)
      have hEq := (hab _ ⟨rfl, (hm x).2, rfl⟩).trans (hab _ ⟨hr.symm, (hm x').2, hj.symm⟩).symm
      have hp' := Prod.ext ((p.map_fst _ (e x).property).trans
        (hEq.trans (p.map_fst _ (e x').property).symm)) (Prod.ext hy hξ)
      exact Subtype.ext (congrArg Prod.snd (p.map_injOn (e x).property (e x').property hp'))
    · rintro ⟨z, v, hv, hvol⟩
      let uw : T := ⟨v.val ∘ Fin.castAdd l, v.property.1⟩
      let t := v.val ∘ Fin.natAdd 2
      let az := z.1 ∘ Fin.castAdd j
      let y₀ := z.1 ∘ Fin.natAdd 2
      change Fin.append (R uw).val (F.volume (representative uw.val, t)) = _ at hvol
      have hvol' : Fin.append (R uw).val (F.volume (representative uw.val, t)) =
          Fin.append (cancelRVPair az) (DiamondIntegral.Section2.tupleRV 𝕌 y₀) := by
        have hs : Fin.append az y₀ = z.1 := append_left_right _
        exact hvol.trans ((congrArg (DiamondIntegral.Section2.tupleRV 𝕌) hs.symm).trans
          (tupleRV_append az y₀))
      obtain ⟨hAz, hY⟩ := append_eq hvol'
      obtain ⟨ab, ⟨hAb, hQ, hJab⟩, _⟩ := hrestore uw az hAz.symm
      have hRV : cancelRVPair ab = cancelRVPair (representative uw.val) :=
        hAb.trans (representative_rv _).symm
      have hΩ : cancelRVPair ab ∈ Ω.carrier := by rw [hAb]; exact hT uw.property
      have hdom := (U.uniform_domain ν ab (representative uw.val) hRV hΩ t).mpr v.property.2
      have hl : (ab, (y₀, t)) ∈ F.liftCarrier := ⟨hdom,
        (U.uniform_volume ν ab (representative uw.val) hRV hΩ t hdom).trans hY⟩
      obtain ⟨w, hw, hwmap⟩ := p.map_image.symm ▸ hl
      obtain ⟨x, hx⟩ := (mem_exactFibres w).mp (p.piece_subset hw)
      have hwab : w.1 = ab := (p.map_fst w hw).symm.trans (congrArg Prod.fst hwmap)
      have hAbx : exactCoords g f x = ab := (congrArg Prod.fst hx).symm.trans hwab
      have hxD : x.val ∈ D.carrier :=
        (hmem x).mpr (by rw [hAbx, hAb]; exact ⟨uw.property, hQ⟩)
      let xD : D := ⟨x.val, hxD⟩
      have hxP : x.val ∈ (piece ν).carrier := (hpiece ν xD).mpr (by
        have hED' : (E xD).val = (exactCoords g f x, x.val) := Prod.ext (habD xD) rfl
        have hED : (E xD).val = w := hED'.trans hx.symm
        rwa [hED])
      let xP : piece ν := ⟨x.val, hxP⟩
      have hex : (e xP).val = w := (he xP).trans hx.symm
      refine ⟨xP, Subtype.ext ?_⟩
      change (φ xP).val = z
      rw [hφ, hex, hwmap, hwab, hJab, hAb]
      exact Prod.ext (append_left_right _) ((append_left_right v.val).trans hv)
  have hint : hkIntegral S_context (vfClass (vfSetObject D)) = ∑ ν, rvModPClass (X ν) := by
    change hkIntegral S_context (nativeVFClass (vfSetObject D)) = _
    rw [nativeVFClass_finite_partition (vfSetObject D) piece hdis hcov, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [nativeVFClass_bijection _ (liftRV (X ν)) (hbij ν)]
    exact hkIntegral_lift S_context (X ν)
  rw [VolObj, Vol_eq_comp, RingHom.comp_apply, RingHom.comp_apply, hint, map_sum, map_sum]
  rfl

end PresentationHelpers

/-! ### Value conversions, RV range, and radial interval -/

private def cancelRatio (q : ℚ) (a b : VFU) : VFU := b ^ q.den * (a ^ q.num.natAbs)⁻¹

private def edgeRange (i j : ℕ) (uw : Fin 2 → RV0U) : Prop :=
  Values.vrv (uw 0 ^ i * uw 1 ^ j) < tVal.val

private theorem edgeUpper_definable (i j : ℕ) :
    GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 2)
      {uw | Values.vrv (uw 0 ^ i * uw 1 ^ j) < tVal.val} := by
  let e : Fin 2 → ℤ := ![(i : ℤ), (j : ℤ)]
  let F : (Fin 2 → 𝕌) → 𝕌 := (rvIntegerMonomialTerm e).realize
  have hF : S_base.real.DefinableFun LRV F :=
    Set.DefinableFun.of_empty (rvIntegerMonomialTerm e).definableFun_realize
  have ht : S_base.real.DefinableFun LRV (fun _ : Fin 2 → 𝕌 => iRv tElem.val) :=
    (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.rvMap)).comp
      (show S_base.real.DefinableMap LRV (fun _ : Fin 2 → 𝕌 => ![tElem.val]) from by
        intro k
        fin_cases k
        exact LRV.definableFun_const _ (DiamondIntegral.Section8.Milnor.tN_mem ambient))
  have hFval (uw : Fin 2 → RV0U) : F (rvValues uw) = (uw 0 ^ i * uw 1 ^ j).val := by
    simpa only [F, e, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zpow_natCast]
      using rvIntegerMonomialTerm_realize e uw
  have hcomp (uw : Fin 2 → RV0U) :
      Values.vrv (uw 0 ^ i * uw 1 ^ j) < tVal.val ↔ ¬ iLe (iRv tElem.val) (F (rvValues uw)) := by
    rw [hFval]
    have hval : Values.vrv (rvU tElem) = tVal.val := DiamondIntegral.Section8.Milnor.value_tN ambient
    rw [← hval, lt_iff_not_ge, Values.vrv_le_iff]
    rfl
  have hR := (rvRaw_le_definable _ _ ht hF).compl
  let Q := rawRVSpace (M := 𝕌) 2
  apply GammaGroundDefinable.of_real
  change S_base.real.Definable LRV (Q.preimage {uw | Values.vrv (uw 0 ^ i * uw 1 ^ j) < tVal.val})
  convert (Q.definable_domain S_base.real).inter hR using 1
  ext z
  change (∃ hz : z ∈ Q.domain, Values.vrv (Q.decode ⟨z, hz⟩ 0 ^ i * Q.decode ⟨z, hz⟩ 1 ^ j) <
      tVal.val) ↔ z ∈ Q.domain ∧ ¬ iLe (iRv tElem.val) (F z)
  have hdecode (hz : z ∈ Q.domain) :
      Values.vrv (Q.decode ⟨z, hz⟩ 0 ^ i * Q.decode ⟨z, hz⟩ 1 ^ j) < tVal.val ↔
        ¬ iLe (iRv tElem.val) (F z) := by
    have h := hcomp (Q.decode ⟨z, hz⟩)
    rwa [rvValues_decode] at h
  exact ⟨fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mp h⟩, fun ⟨hz, h⟩ => ⟨hz, (hdecode hz).mpr h⟩⟩

private def edgeRVSet (q : ℚ) (c : ℂ) (i j : ℕ) :
    GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2) :=
  ⟨{uw | uw ∈ omegaSet q c ∧ edgeRange i j uw},
    (overGround (omegaSetDef q c)).definable.inter (edgeUpper_definable i j)⟩

private def edgeInterval (p r mq : ℕ) : Set (Fin 1 → GammaU) :=
  {s | 1 < s 0 ∧ s 0 < ratVal (((p * r : ℕ) : ℚ) / (mq : ℚ))}

private theorem cancel_num_ne {q : ℚ} (hq : 0 < q) : q.num.natAbs ≠ 0 :=
  Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne'

private theorem cancel_t_ne : tElem ≠ 0 := by
  intro h
  have ht : Values.vfValueHom tElem = tVal.val := rfl
  rw [h, map_zero, ← Values.infinity_eq_zero] at ht
  exact tVal.property ht.symm

private def cancelValue (x : VFU) (hx : x ≠ 0) : GammaU :=
  ⟨Values.vfValueHom x, fun h => hx ((CanonicalRV.encodedRv_zero_iff x).mp
    ((Values.vrv_eq_infinity_iff _).mp h))⟩

private theorem cancel_value_pow (x : VFU) (hx : x ≠ 0) (k : ℕ) :
    (cancelValue x hx ^ k).val = Values.vfValueHom (x ^ k) :=
  (map_pow Values.gammaValHom (cancelValue x hx) k).trans (map_pow Values.vfValueHom x k).symm

private theorem cancel_rv_eq_iff (x y : VFU) (hy : y ≠ 0) :
    rvU x = rvU y ↔ Values.vfValueHom y < Values.vfValueHom (x - y) := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ _
  rw [Subtype.ext_iff]
  change (iRv x.val = iRv y.val) ↔ _
  rw [CanonicalRV.encoded_eq_iff_close x.property y.property (fun h => hy (Subtype.ext h))]
  change (¬ VFValued.predV y (x - y)) ↔ _
  rw [Values.vf_pred_iff_gamma_le, not_le]

private theorem edge_range_iff (i j : ℕ) (a b : VFU) :
    edgeRange i j (cancelRVPair ![a, b]) ↔ Values.vfValueHom (a ^ i * b ^ j) < tVal.val := by
  change Values.vrv ((RVOperations.rvHom (M := 𝕌) a) ^ i * (RVOperations.rvHom (M := 𝕌) b) ^ j) <
      _ ↔ _
  rw [← map_pow, ← map_pow, ← map_mul]
  rfl

private theorem edgeLevel_pos {P : MvPolynomial (Fin 2) ℂ} {q : ℚ} (hq : q ∈ edgeSlopes P) :
    0 < edgeLevel P q := by
  have hqpos : 0 < q := edgeSlopes_pos P hq
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m₁, hm₁, m₂, hm₂, hne⟩ := Finset.one_lt_card.mp hcard
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₁, newtonFace_subset P q hm₁⟩
  have hbase : faceBase P q ∈ newtonFace P q := faceBase_mem P hP q
  have hw1 : slopeWeight q m₁ = edgeLevel P q :=
    le_antisymm (slopeWeight_le_of_mem_newtonFace P hm₁ (newtonFace_subset P q hbase))
      (slopeWeight_le_of_mem_newtonFace P hbase (newtonFace_subset P q hm₁))
  have hw2 : slopeWeight q m₂ = edgeLevel P q :=
    le_antisymm (slopeWeight_le_of_mem_newtonFace P hm₂ (newtonFace_subset P q hbase))
      (slopeWeight_le_of_mem_newtonFace P hbase (newtonFace_subset P q hm₂))
  apply Nat.pos_of_ne_zero
  intro h0
  rw [h0] at hw1 hw2
  have hp : q.num.natAbs ≠ 0 := cancel_num_ne hqpos
  have h10 : m₁ 0 = 0 := by
    have : q.den * m₁ 0 = 0 := by unfold slopeWeight at hw1; omega
    exact (Nat.mul_eq_zero.mp this).resolve_left q.den_nz
  have h11 : m₁ 1 = 0 := by
    have : q.num.natAbs * m₁ 1 = 0 := by unfold slopeWeight at hw1; omega
    exact (Nat.mul_eq_zero.mp this).resolve_left hp
  have h20 : m₂ 0 = 0 := by
    have : q.den * m₂ 0 = 0 := by unfold slopeWeight at hw2; omega
    exact (Nat.mul_eq_zero.mp this).resolve_left q.den_nz
  have h21 : m₂ 1 = 0 := by
    have : q.num.natAbs * m₂ 1 = 0 := by unfold slopeWeight at hw2; omega
    exact (Nat.mul_eq_zero.mp this).resolve_left hp
  apply hne
  ext k
  fin_cases k
  · exact h10.trans h20.symm
  · exact h11.trans h21.symm

private theorem cancel_omega_iff (q : ℚ) (hq : 0 < q) (c : ℂ) (hc : c ≠ 0)
    (a b : VFU) (ha : a ≠ 0) (hapos : 1 < Values.vfValueHom a) :
    cancelRVPair ![a, b] ∈ omegaSet q c ↔ rvU (cancelRatio q a b) = rvU (cVF c) := by
  let R := RVOperations.rvHom (M := 𝕌)
  let V := RVOperations.vrvHom (M := 𝕌)
  have hR : R a ^ q.num.natAbs ≠ 0 := pow_ne_zero _ ((RVOperations.rv_ne_zero a).mpr ha)
  have hpow : rvU (cancelRatio q a b) = rvU (cVF c) ↔
      R b ^ q.den = R (cVF c) * R a ^ q.num.natAbs := by
    change R (b ^ q.den * (a ^ q.num.natAbs)⁻¹) = R (cVF c) ↔ _
    rw [map_mul, map_pow, map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_iff hR]
  change (cancelRVPair ![a, b] ∈ rvPosSq ∧ _) ↔ _
  rw [hpow]
  constructor
  · exact And.right
  · intro he
    have hc0 : cVF c ≠ 0 :=
      (map_ne_zero (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e)).mpr hc
    have hb : b ≠ 0 := by
      intro hz
      have hn : R (cVF c) * R a ^ q.num.natAbs ≠ 0 :=
        mul_ne_zero ((RVOperations.rv_ne_zero _).mpr hc0) hR
      apply hn
      rw [← he, hz, map_zero, zero_pow q.den_nz]
    have hval : cancelValue b hb ^ q.den = cancelValue a ha ^ q.num.natAbs := by
      apply Subtype.ext
      rw [cancel_value_pow, cancel_value_pow, map_pow, map_pow]
      have hv := congrArg V he
      rw [map_pow, map_mul, map_pow] at hv
      change (Values.vfValueHom b) ^ q.den =
        Values.vfValueHom (cVF c) * (Values.vfValueHom a) ^ q.num.natAbs at hv
      rwa [DiamondIntegral.Section8.Milnor.complex_value ambient c hc, one_mul] at hv
    have hbpos : 1 < cancelValue b hb := by
      apply (pow_left_strictMono (M := GammaU) q.den_nz).lt_iff_lt.mp
      rw [one_pow, hval]
      simpa only [one_pow] using (pow_left_strictMono (M := GammaU) (cancel_num_ne hq))
        (show (1 : GammaU) < cancelValue a ha from hapos)
    refine ⟨?_, he⟩
    intro i
    fin_cases i
    · exact ⟨(RVOperations.rv_ne_zero _).mpr ha, hapos⟩
    · exact ⟨(RVOperations.rv_ne_zero _).mpr hb, hbpos⟩

private theorem omegaSet_cancelValue_pow {q : ℚ} {c : ℂ} (hc : c ≠ 0)
    {a b : VFU} (ha : a ≠ 0) (hb : b ≠ 0) (hw : cancelRVPair ![a, b] ∈ omegaSet q c) :
    cancelValue b hb ^ q.den = cancelValue a ha ^ q.num.natAbs := by
  let V := RVOperations.vrvHom (M := 𝕌)
  apply Subtype.ext
  rw [cancel_value_pow, cancel_value_pow, map_pow, map_pow]
  have hv := congrArg V hw.2
  rw [map_pow, map_mul, map_pow] at hv
  change (Values.vfValueHom b) ^ q.den =
    Values.vfValueHom (cVF c) * (Values.vfValueHom a) ^ q.num.natAbs at hv
  rwa [DiamondIntegral.Section8.Milnor.complex_value ambient c hc, one_mul] at hv

private theorem edge_contact_iff {P : MvPolynomial (Fin 2) ℂ} {q : ℚ} (hq : q ∈ edgeSlopes P)
    {c : ℂ} (hroot : (edgePoly P q).IsRoot c) (a b : VFU) (hapos : 1 < Values.vfValueHom a) :
    (a ≠ 0 ∧ 1 < Values.vfValueHom (cancelRatio q a b - cVF c) ∧
      rvU (cEval P ![a, b]) = rvU tElem) ↔
    (cancelRVPair ![a, b] ∈ omegaSet q c ∧
      edgeRange (faceBase P q 0) (faceBase P q 1) (cancelRVPair ![a, b]) ∧
      rvU (cEval P ![a, b]) = rvU tElem) := by
  have hqpos : 0 < q := edgeSlopes_pos P hq
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
  have hc : c ≠ 0 :=
    edgePoly_root_ne_zero P q ((Polynomial.mem_roots (edgePoly_ne_zero P hP q)).mpr hroot)
  have hc0 : cVF c ≠ 0 :=
    (map_ne_zero (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e)).mpr hc
  have hcval : Values.vfValueHom (cVF c) = 1 :=
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc
  constructor
  · rintro ⟨ha, hs, hrv⟩
    have hratio : rvU (cancelRatio q a b) = rvU (cVF c) :=
      (cancel_rv_eq_iff _ _ hc0).mpr (hcval.symm ▸ hs)
    have hΩ : cancelRVPair ![a, b] ∈ omegaSet q c :=
      (cancel_omega_iff q hqpos c hc a b ha hapos).mpr hratio
    have hgt := edge_value_gt P hq hroot (cancelRVPair_pair a b ▸ hΩ)
    have hzval : Values.vfValueHom (cEval P ![a, b]) = tVal.val := congrArg Values.vrv hrv
    rw [hzval] at hgt
    exact ⟨hΩ, (edge_range_iff _ _ a b).mpr hgt, hrv⟩
  · rintro ⟨hw, _, hrv⟩
    have ha : a ≠ 0 := (RVOperations.rv_ne_zero _).mp (hw.1 0).1
    have hratio : rvU (cancelRatio q a b) = rvU (cVF c) :=
      (cancel_omega_iff q hqpos c hc a b ha hapos).mp hw
    have hs : 1 < Values.vfValueHom (cancelRatio q a b - cVF c) :=
      hcval ▸ (cancel_rv_eq_iff _ _ hc0).mp hratio
    exact ⟨ha, hs, hrv⟩

open DiamondIntegral.Section8.GammaCells in
private theorem cancel_ratVal_neg (b : ℚ) : ratVal (-b) = (ratVal b)⁻¹ := by
  apply ι_injective
  rw [ι_qpow, ι_inv, ι_qpow]
  exact neg_smul b (ι tVal)

private theorem edgeInterval_poly (p r mq : ℕ) :
    IsRationalPolyhedralSet (edgeInterval p r mq) := by
  refine ⟨2, ![![1], ![-1] ], ![0, -(((p * r : ℕ) : ℚ) / (mq : ℚ))],
    fun t => !(t 0) && !(t 1), ?_⟩
  ext s
  simp only [edgeInterval, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, zpow_one, zpow_neg_one, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, cancel_ratVal_neg, inv_le_inv_iff, not_le,
    DiamondIntegral.Section8.Hm.qpow_zero' ambient]

open DiamondIntegral.Section4 in
private theorem edgeInterval_chi (p r mq : ℕ) (hp : 0 < p) (hr : 0 < r) (hmq : 0 < mq) :
    chiOf S_base (edgeInterval p r mq) = -1 := by
  let b : ℚ := ((p * r : ℕ) : ℚ) / (mq : ℚ)
  have hb : 0 < b := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hp hr)) (Nat.cast_pos.mpr hmq)
  have hconst (a : ℚ) : GammaDefinableClosureAtBase S_base (ratVal a) :=
    (ratVal_definable_S a).mono subset_rfl (Set.empty_subset _)
  have h0 := GammaDefinableMaps.constant_definable (n := 1) S_base (ratVal 0) (hconst 0)
  have hb' := GammaDefinableMaps.constant_definable (n := 1) S_base (ratVal b) (hconst b)
  have hp' := GammaDefinableMaps.projection_definable S_base (0 : Fin 1)
  have hdef : GammaOrderLogic.GammaDefinable S_base
      {s : Fin 1 → GammaU | ratVal 0 < s 0 ∧ s 0 < ratVal b} :=
    GammaRelationLogic.inter_definable_base S_base _ _
      (GammaMapOrder.lt_maps_definable S_base _ _ h0 hp')
      (GammaMapOrder.lt_maps_definable S_base _ _ hp' hb')
  change chiOf S_base {s : Fin 1 → GammaU | 1 < s 0 ∧ s 0 < ratVal b} = -1
  rw [← DiamondIntegral.Section8.Hm.qpow_zero' ambient, chiOf_S _ hdef]
  exact eq_2_2_open_interval S_context (ratVal 0) (ratVal b)
    ((DiamondIntegral.Section8.Hm.qpow_lt_iff ambient).mpr hb) hdef

open DiamondIntegral.Section8.GammaCells in
private theorem cancel_ratVal_pow (q : ℚ) (k : ℕ) : ratVal q ^ k = ratVal ((k : ℚ) * q) := by
  apply ι_injective
  rw [ι_npow, ι_qpow, ι_qpow, mul_smul, Nat.cast_smul_eq_nsmul]

private theorem edge_radial_values_iff {P : MvPolynomial (Fin 2) ℂ} {q : ℚ}
    (hq : q ∈ edgeSlopes P) {a b : VFU} (ha : a ≠ 0) (hb : b ≠ 0)
    (hapos : 1 < Values.vfValueHom a)
    (hrel : cancelValue b hb ^ q.den = cancelValue a ha ^ q.num.natAbs) :
    (∃ s ∈ edgeInterval q.num.natAbs q.den (edgeLevel P q),
        (s 0).val = Values.vfValueHom (a ^ q.num.natAbs)) ↔
      edgeRange (faceBase P q 0) (faceBase P q 1) (cancelRVPair ![a, b]) := by
  let α := cancelValue a ha
  let β := cancelValue b hb
  let i := faceBase P q 0
  let j := faceBase P q 1
  let p := q.num.natAbs
  let r := q.den
  let mq := edgeLevel P q
  have hqpos : 0 < q := edgeSlopes_pos P hq
  have hp : p ≠ 0 := cancel_num_ne hqpos
  have hr : r ≠ 0 := q.den_nz
  have hmq : mq ≠ 0 := (edgeLevel_pos hq).ne'
  let valB : ℚ := ((p * r : ℕ) : ℚ) / (mq : ℚ)
  have hval : (∃ s ∈ edgeInterval p r mq, (s 0).val = Values.vfValueHom (a ^ p)) ↔
      α ^ p < ratVal valB := by
    constructor
    · rintro ⟨s, hs, he⟩
      have hs0 : s 0 = α ^ p := Subtype.ext (he.trans (cancel_value_pow a ha p).symm)
      exact hs0 ▸ hs.2
    · intro h
      have hp1 : 1 < α ^ p := by
        simpa only [one_pow] using
          (pow_left_strictMono (M := GammaU) hp) (show (1 : GammaU) < α from hapos)
      exact ⟨fun _ => α ^ p, ⟨hp1, h⟩, cancel_value_pow a ha p⟩
  have he : ratVal valB ^ mq = tVal ^ (p * r) := by
    rw [← ratVal_one, cancel_ratVal_pow, cancel_ratVal_pow]
    congr 1
    have hmq' : (mq : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hmq
    dsimp only [valB]
    field_simp
  have hmon_val : (α ^ i * β ^ j).val = Values.vfValueHom (a ^ i * b ^ j) := by
    rw [Values.gamma_val_mul, cancel_value_pow, cancel_value_pow, map_mul]
  have hmon_pow : (α ^ i * β ^ j) ^ r = α ^ mq := by
    calc (α ^ i * β ^ j) ^ r
        = (α ^ i) ^ r * (β ^ j) ^ r := mul_pow _ _ _
      _ = α ^ (r * i) * (β ^ r) ^ j := by rw [← pow_mul, mul_comm i r, pow_right_comm]
      _ = α ^ (r * i) * (α ^ p) ^ j := by rw [hrel]
      _ = α ^ (r * i + p * j) := by rw [← pow_mul, ← pow_add]
      _ = α ^ mq := rfl
  rw [hval, edge_range_iff, ← hmon_val]
  change (α ^ p < ratVal valB) ↔ α ^ i * β ^ j < tVal
  calc
    (α ^ p < ratVal valB) ↔ (α ^ p) ^ mq < (ratVal valB) ^ mq :=
      (pow_left_strictMono (M := GammaU) hmq).lt_iff_lt.symm
    _ ↔ (α ^ mq) ^ p < (tVal ^ r) ^ p := by
      rw [he, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm p mq, Nat.mul_comm r p]
    _ ↔ α ^ mq < tVal ^ r :=
      (pow_left_strictMono (M := GammaU) hp).lt_iff_lt
    _ ↔ (α ^ i * β ^ j) ^ r < tVal ^ r := by rw [hmon_pow]
    _ ↔ α ^ i * β ^ j < tVal :=
      (pow_left_strictMono (M := GammaU) hr).lt_iff_lt

private theorem edge_mem_radial_iff {n : ℕ}
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    {G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}
    {P : MvPolynomial (Fin 2) ℂ} {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : c ≠ 0)
    (hI : IsRationalPolyhedralSet (edgeInterval q.num.natAbs q.den (edgeLevel P q)))
    (hg : ∀ x : A, 1 < Values.vfValueHom ((G x).val 0)) (x : A) :
    x.val ∈ (radialSet A G F q c (edgeInterval q.num.natAbs q.den (edgeLevel P q)) hI).carrier ↔
      cancelRVPair (exactCoords G F x) ∈ omegaSet q c ∧
        edgeRange (faceBase P q 0) (faceBase P q 1) (cancelRVPair (exactCoords G F x)) := by
  have hqpos : 0 < q := edgeSlopes_pos P hq
  constructor
  · rintro ⟨a, ha, hg0, hf0, hratio, hs⟩
    have he : a = x := Subtype.ext ha
    subst a
    have hw : cancelRVPair (exactCoords G F x) ∈ omegaSet q c :=
      (cancel_omega_iff q hqpos c hc _ _ hg0 (hg x)).mpr hratio
    have hrel := omegaSet_cancelValue_pow hc hg0 hf0 hw
    exact ⟨hw, (edge_radial_values_iff hq hg0 hf0 (hg x) hrel).mp hs⟩
  · rintro ⟨hw, hr⟩
    have hg0 : (G x).val 0 ≠ 0 := (RVOperations.rv_ne_zero _).mp (hw.1 0).1
    have hf0 : (F x).val 0 ≠ 0 := (RVOperations.rv_ne_zero _).mp (hw.1 1).1
    have hrel := omegaSet_cancelValue_pow hc hg0 hf0 hw
    exact ⟨x, rfl, hg0, hf0,
      (cancel_omega_iff q hqpos c hc _ _ hg0 (hg x)).mp hw,
      (edge_radial_values_iff hq hg0 hf0 (hg x) hrel).mpr hr⟩

private def edgeContactSlice {n : ℕ}
    (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
    (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) (c : ℂ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
  milnorSlice (mixedToS (setCToS0 (contactSet A G F q c)))
    ((vfMapToS (mapCToS0 (compMap P G F))).restrict (contactSet_subset A G F q c))

private theorem edge_mem_contactSlice_iff {n : ℕ}
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    {G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}
    {P : MvPolynomial (Fin 2) ℂ} {q : ℚ} (hq : q ∈ edgeSlopes P)
    {c : ℂ} (hroot : (edgePoly P q).IsRoot c)
    (hg : ∀ x : A, 1 < Values.vfValueHom ((G x).val 0)) (x : A) :
    x.val ∈ (edgeContactSlice A G F P q c).carrier ↔
      cancelRVPair (exactCoords G F x) ∈ omegaSet q c ∧
        edgeRange (faceBase P q 0) (faceBase P q 1) (cancelRVPair (exactCoords G F x)) ∧
        rvU (cEval P (exactCoords G F x)) = rvU tElem := by
  change (∃ d : contactSet A G F q c, d.val = x.val ∧
    rvU (cEval P ![(G ⟨d.val, contactSet_subset A G F q c d.property⟩).val 0,
      (F ⟨d.val, contactSet_subset A G F q c d.property⟩).val 0]) = rvU tElem) ↔ _
  constructor
  · rintro ⟨d, hd, hrv⟩
    obtain ⟨a, ha, hg0, hs⟩ := d.property
    have hae : a = x := Subtype.ext (ha.trans hd)
    subst a
    have hde : (⟨d.val, contactSet_subset A G F q c d.property⟩ : A) = x := Subtype.ext hd
    rw [hde] at hrv
    exact (edge_contact_iff hq hroot _ _ (hg x)).mp ⟨hg0, hs, hrv⟩
  · intro h
    obtain ⟨ha, hs, hrv⟩ := (edge_contact_iff hq hroot _ _ (hg x)).mpr h
    have hx : x.val ∈ (contactSet A G F q c).carrier := ⟨x, rfl, ha, hs⟩
    exact ⟨⟨x.val, hx⟩, rfl, hrv⟩

private theorem edgeContactSlice_subset {n : ℕ}
    {A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    {G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))}
    (P : MvPolynomial (Fin 2) ℂ) (q : ℚ) (c : ℂ) :
    (edgeContactSlice A G F P q c).carrier ⊆ A.carrier := by
  rintro _ ⟨d, rfl, _⟩
  exact contactSet_subset A G F q c d.property

/-! ### Finite fibers of the contact RV map -/

private abbrev cancelVal : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem cancel_hensel_near_one {r : ℕ} (hr : r ≠ 0) {d : VFU}
    (hd : cancelVal (d - 1) < 1) :
    ∃! y : VFU, cancelVal (y - 1) < 1 ∧ y ^ r = d := by
  let v := cancelVal
  let R := v.valuationSubring
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing R := SpecialTransformations.Section7.valuationRing_henselian v
  have hle (x : VFU) (hx : v (x - 1) < 1) : x ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    calc
      v x = v ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (v (x - 1)) (v 1) := v.map_add _ _
      _ ≤ 1 := max_le hx.le (le_of_eq (map_one v))
  let dR : R := ⟨d, hle d hd⟩
  let pol : Polynomial R := Polynomial.X ^ r - Polynomial.C dR
  have hm : pol.Monic := Polynomial.monic_X_pow_sub_C dR hr
  have hev (y : R) : pol.eval y = y ^ r - dR := by simp [pol]
  have hc0 : pol.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (Valuation.mem_maximalIdeal_iff VFU v).mpr
    rw [hev, one_pow]
    change v (1 - d) < 1
    rw [show (1 - d) = -(d - 1) by ring, Valuation.map_neg]
    exact hd
  have hunit : IsUnit (pol.derivative.eval 1) := by
    simp only [pol, Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero,
      Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
      one_pow, mul_one]
    let i : ℂ →+* R :=
      (DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e).codRestrict R
        complex_mem_valuationSubring
    simpa only [map_natCast] using
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr : (r : ℂ) ≠ 0)).map i
  obtain ⟨b, hb, hbclose⟩ := HenselianLocalRing.is_henselian pol hm (1 : R) hc0 hunit
  have hbpow : b ^ r = dR := sub_eq_zero.mp ((hev b).symm.trans hb)
  refine ⟨b.val, ⟨(Valuation.mem_maximalIdeal_iff VFU v).mp hbclose, congrArg Subtype.val hbpow⟩, ?_⟩
  intro y hy
  let yR : R := ⟨y, hle y hy.1⟩
  have hyroot : pol.eval yR = 0 := by
    rw [hev, sub_eq_zero]
    exact Subtype.val_injective hy.2
  have hyclose : yR - 1 ∈ IsLocalRing.maximalIdeal R :=
    (Valuation.mem_maximalIdeal_iff VFU v).mpr hy.1
  exact congrArg Subtype.val (DiamondIntegral.Section2.hensel_root_unique
    pol 1 yR b hyroot hb hyclose hbclose hunit)

private theorem cancel_root_of_rv_pow {r : ℕ} (hr : r ≠ 0) {w : RV0U}
    (hw : w ≠ 0) {d : VFU} (hd : rvU d = w ^ r) :
    ∃! b : VFU, rvU b = w ∧ b ^ r = d := by
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ cancelVal (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers cancelVal Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one cancelVal x
  obtain ⟨b₀, hb₀⟩ := DiamondIntegral.Section2.rv_surjective w
  have hb₀' : ν b₀ = w := hb₀
  have hb₀nz : b₀ ≠ 0 := by
    intro hz
    apply hw
    rw [← hb₀', hz, map_zero]
  have hR : ν (d / b₀ ^ r) = ν 1 := by
    rw [map_div₀, map_pow, hb₀', show ν d = w ^ r from hd, map_one, div_self (pow_ne_zero _ hw)]
  obtain ⟨y, hy, hunique⟩ := cancel_hensel_near_one hr ((hRV _).mp hR)
  have hyr : ν y = ν 1 := (hRV _).mpr hy.1
  refine ⟨b₀ * y, ⟨?_, ?_⟩, ?_⟩
  · change ν (b₀ * y) = w
    rw [map_mul, hb₀', hyr, map_one, mul_one]
  · rw [mul_pow, hy.2, mul_div_cancel₀ _ (pow_ne_zero _ hb₀nz)]
  · intro b hb
    have hbrv : ν (b / b₀) = ν 1 := by
      rw [map_div₀, (show ν b = w from hb.1), hb₀', map_one, div_self hw]
    have hby := hunique (b / b₀) ⟨(hRV _).mp hbrv, by rw [div_pow, hb.2]⟩
    rw [← hby, mul_div_cancel₀ _ hb₀nz]

private theorem cancel_rv_pow_finite {r : ℕ} (hr : r ≠ 0) (v : RV0U) :
    {w : RV0U | w ^ r = v}.Finite := by
  obtain ⟨d, hd⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) v
  let roots : Finset VFU := Polynomial.nthRootsFinset r d
  refine ((roots.finite_toSet.image rvU).insert 0).subset ?_
  intro w hw
  by_cases hw0 : w = 0
  · exact Set.mem_insert_iff.mpr (Or.inl hw0)
  · obtain ⟨b, ⟨hb, hpow⟩, _⟩ := cancel_root_of_rv_pow hr hw0 (hd.trans hw.symm)
    exact Set.mem_insert_iff.mpr (Or.inr ⟨b, (Polynomial.mem_nthRootsFinset
      (Nat.pos_of_ne_zero hr) d).mpr hpow, hb⟩)

private def cancelRVT {Q : Space LRV 𝕌} (D : GammaGroundDefSet ambient.hc S_base Q) :
    GammaGroundMap D (groundUniv (rawRVSpace 1)) where
  toFun _ := ⟨fun _ => rvU tElem, Set.mem_univ _⟩
  graph_definable := by
    have ht : GammaGroundDefinable ambient.hc S_base (rawRVSpace (M := 𝕌) 1)
        {fun _ : Fin 1 => rvU tElem} := by
      rw [gammaGroundDefinable_iff_rvBase, Set.image_singleton]
      exact tuple_singleton_definable_base S_base (fun _ : Fin 1 => .rv)
        (fun _ => iRv tElem.val) (fun _ => rv_t_definable_S)
    apply (D.prod ⟨_, ht⟩).definable.congr
    intro z
    constructor
    · rintro ⟨hx, hy⟩
      exact ⟨⟨z.1, hx⟩, rfl, (Set.mem_singleton_iff.mp hy).symm⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨hx ▸ x.property, Set.mem_singleton_iff.mpr hy.symm⟩

private def contactRVMap (T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)) :
    GammaGroundMap T (groundUniv (rawRVSpace 2)) :=
  let fst : GammaGroundMap T (groundUniv (rawRVSpace 1)) :=
    GammaGroundMap.ofGlobal _ _ (rvSelectCoordinates (fun _ : Fin 1 => (0 : Fin 2)) _)
      (fun _ => Set.mem_univ _)
  pairRV fst (cancelRVT T)

private theorem contactRVMap_val
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)} (uw : T) :
    (contactRVMap T uw).val = ![uw.val 0, rvU tElem] := by
  funext i
  fin_cases i <;> rfl

private theorem contactRVMap_finite
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)}
    {q : ℚ} {c : ℂ} (hT : T.carrier ⊆ omegaSet q c) :
    (contactRVMap T).FiniteFibres := by
  intro s
  have hfirst (u : T) (hu : contactRVMap T u = s) : u.val 0 = s.val 0 := by
    have h := congrFun (congrArg Subtype.val hu) 0
    simpa only [contactRVMap_val, Matrix.cons_val_zero] using h
  let w (u : T) := u.val 1
  have hinj : Set.InjOn w {u : T | contactRVMap T u = s} := by
    intro u hu v hv he
    apply Subtype.ext
    funext i
    fin_cases i
    · exact (hfirst u hu).trans (hfirst v hv).symm
    · exact he
  apply Set.Finite.of_finite_image (f := w) _ hinj
  refine (cancel_rv_pow_finite q.den_ne_zero (rvU (cVF c) * s.val 0 ^ q.num.natAbs)).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  change u.val 1 ^ q.den = rvU (cVF c) * s.val 0 ^ q.num.natAbs
  exact ((hT u.property).2).trans
    (congrArg (fun a => rvU (cVF c) * a ^ q.num.natAbs) (hfirst u hu))

private theorem contactRVMap_nonzero
    {T : GammaGroundDefSet ambient.hc S_base (rawRVSpace (M := 𝕌) 2)}
    {q : ℚ} {c : ℂ} (hT : T.carrier ⊆ omegaSet q c) :
    ∀ u : T, ∀ i, (contactRVMap T u).val i ≠ 0 := by
  intro u i
  rw [contactRVMap_val]
  fin_cases i
  · exact (hT u.property).1 0 |>.1
  · exact (RVOperations.rv_ne_zero _).mpr cancel_t_ne

end ContactHelpers

variable (P : MvPolynomial (Fin 2) ℂ)
variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- **Theorem 3.2 (d) (cancellation at a simple root).** Let `(A, G, F)` be a pair, `q = q_κ` an edge
slope of `P` and `c` a simple root of the edge polynomial `Q_κ`. If the pair admits a uniform exact
presentation on `Ω_{q,c}`, then `C_κ(c) = −D^A_{q_κ}(c)`, that is, `K_κ(c) = 0`. -/
theorem theorem_3_2_d (hpair : IsPair A G F) {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ}
    (hc : (edgePoly P q).rootMultiplicity c = 1)
    (hU : AdmitsUniformExactPresentation A G F (omegaSetDef q c)) :
    edgeContactClass A G F P q c = -radialClass A G F q c ∧
      edgeContactTerm A G F P q c = 0 := by
  have hclass : edgeContactClass A G F P q c = -radialClass A G F q c := by
    obtain ⟨U⟩ := hU
    have hqpos : 0 < q := edgeSlopes_pos P hq
    have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
    obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
    have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
    have hQne : edgePoly P q ≠ 0 := edgePoly_ne_zero P hP q
    have hroot : (edgePoly P q).IsRoot c := (Polynomial.rootMultiplicity_pos hQne).mp (by omega)
    have hc0 : c ≠ 0 := edgePoly_root_ne_zero P q ((Polynomial.mem_roots hQne).mpr hroot)
    let T := edgeRVSet q c (faceBase P q 0) (faceBase P q 1)
    have hT : T.carrier ⊆ (omegaSetDef q c).carrier := fun _ ht => ht.1
    let R := contactRVMap T
    have hR : R.FiniteFibres := contactRVMap_finite hT
    have hRn (uw : T) i : (R uw).val i ≠ 0 := contactRVMap_nonzero hT uw i
    let R' : GammaGroundMap T (groundUniv (rawRVSpace 2)) := (GammaGroundMap.id T).toUniv
    have hR' : R'.FiniteFibres := by
      intro s
      have hinj : Function.Injective R' := by
        intro x y he
        exact Subtype.ext (congrArg (fun z : groundUniv (rawRVSpace 2) => z.val) he)
      apply Set.Finite.of_finite_image (f := R') _ hinj.injOn
      apply (Set.finite_singleton s).subset
      rintro _ ⟨x, hx, rfl⟩
      exact hx
    have hRn' (uw : T) i : (R' uw).val i ≠ 0 := (uw.property.1.1 i).1
    let Q (ab : Fin 2 → VFU) := rvU (cEval P ab) = rvU tElem
    let J (ab : Fin 2 → VFU) := ![ab 0, cEval P ab]
    have hrv (uw : T) : (R uw).val = ![uw.val 0, rvU tElem] := contactRVMap_val uw
    have hJ (uw : T) (ab : Fin 2 → VFU) (hab : cancelRVPair ab = uw.val) (hQ : Q ab) :
        cancelRVPair (J ab) = (R uw).val := by
      rw [hrv]
      funext i
      fin_cases i
      · exact congrFun hab 0
      · exact hQ
    have hrestore (uw : T) (az : Fin 2 → VFU) (haz : cancelRVPair az = (R uw).val) :
        ∃! ab, cancelRVPair ab = uw.val ∧ Q ab ∧ J ab = az := by
      rw [hrv] at haz
      have ha : rvU (az 0) = uw.val 0 := congrFun haz 0
      have hz : rvU (az 1) = rvU tElem := congrFun haz 1
      obtain ⟨b₀, hb₀⟩ := DiamondIntegral.Section2.rv_surjective (M := 𝕌) (uw.val 1)
      have hab₀_eq : cancelRVPair ![az 0, b₀] = uw.val := by
        funext i
        fin_cases i
        · exact ha
        · exact hb₀
      have hΩ : ![rvU (az 0), rvU b₀] ∈ omegaSet q c := by
        rw [← cancelRVPair_pair, hab₀_eq]
        exact uw.property.1
      have hzlt : Values.vfValueHom (az 0 ^ faceBase P q 0 * b₀ ^ faceBase P q 1) <
          Values.vfValueHom (az 1) := by
        have hvalz : Values.vfValueHom (az 1) = tVal.val := congrArg Values.vrv hz
        rw [hvalz, ← edge_range_iff, hab₀_eq]
        exact uw.property.2
      obtain ⟨b, hb, hbuniq⟩ := edge_hensel P hq hc hΩ hzlt
      refine ⟨![az 0, b], ⟨?_, ?_, ?_⟩, ?_⟩
      · funext i
        fin_cases i
        · exact ha
        · exact hb.1.trans hb₀
      · change rvU (cEval P ![az 0, b]) = rvU tElem
        rw [hb.2, hz]
      · funext i
        fin_cases i
        · rfl
        · exact hb.2
      · intro ab h
        have h0 : ab 0 = az 0 := congrFun h.2.2 0
        have he : cEval P ab = az 1 := congrFun h.2.2 1
        have hab_eta : ab = ![az 0, ab 1] := by
          funext i
          fin_cases i
          · exact h0
          · rfl
        have h1 : ab 1 = b := hbuniq (ab 1) ⟨(congrFun h.1 1).trans hb₀.symm, hab_eta ▸ he⟩
        funext i
        fin_cases i
        · exact h0
        · exact h1
    let D := edgeContactSlice A G F P q c
    have hD : D.carrier ⊆ A.carrier := edgeContactSlice_subset (G := G) (F := F) P q c
    let H : GammaGroundMap D (groundUniv (rawVFSpace 2)) :=
      (pairVF (extendMap G) (extendMap (compMap P G F))).restrict hD
    have hcvol := volume_presentation U T hT R hR hRn D hD Q
      (fun x => (edge_mem_contactSlice_iff (G := G) (F := F) hq hroot hpair.1 x).trans
        and_assoc.symm)
      J H (fun x => by funext i; fin_cases i <;> rfl) hJ hrestore
    let I := edgeInterval q.num.natAbs q.den (edgeLevel P q)
    let hI := edgeInterval_poly q.num.natAbs q.den (edgeLevel P q)
    let D' := mixedToS (radialSet A G F q c I hI)
    have hD' : D'.carrier ⊆ A.carrier := by
      rintro _ ⟨x, rfl, _⟩
      exact x.property
    let H' : GammaGroundMap D' (groundUniv (rawVFSpace 2)) :=
      (pairVF (extendMap G) (extendMap F)).restrict hD'
    have hrvol := volume_presentation U T hT R' hR' hRn' D' hD' (fun _ => True)
      (fun x => (edge_mem_radial_iff (G := G) (F := F) hq hc0 hI hpair.1 x).trans
        ⟨fun h => ⟨h, trivial⟩, And.left⟩)
      id H' (fun x => by funext i; fin_cases i <;> rfl)
      (fun _ _ hab _ => hab)
      (fun _ az haz => ⟨az, ⟨haz, trivial, rfl⟩, fun _ h => h.2.2⟩)
    have hvol : VolObj (vfSetObject D) = VolObj (vfSetObject D') := by
      rw [hcvol, hrvol]
      refine Finset.sum_congr rfl fun ν _ => ?_
      apply congrArg (fun v => ThetaEquiv v)
      exact Eb_depends_only_on_domain S_context
        (presentationObject U ν T hT R hR hRn) (presentationObject U ν T hT R' hR' hRn')
        (GammaGroundBijection.ofCarrierEq rfl)
    have hp_pos : 0 < q.num.natAbs := Nat.pos_of_ne_zero (cancel_num_ne hqpos)
    change VolObj (vfSetObject D) = -radialClass A G F q c
    rw [hvol, lemma_2_9_a A G F hqpos hc0 I hI (fun _ hs => hs.1),
      edgeInterval_chi q.num.natAbs q.den (edgeLevel P q) hp_pos q.pos (edgeLevel_pos hq)]
    simp
  refine ⟨hclass, ?_⟩
  unfold edgeContactTerm
  rw [hclass, neg_add_cancel]

/-- **Theorem 3.2 (d), off the exceptional pairs.** Let `(A, G, F)` be a pair and `E` a set as in
Lemma 2.7 (the pair admits a uniform exact presentation on `Ω_{q,c}` for every `q > 0` and
`(q, c) ∉ E`). For every edge slope `q` of `P` and every simple root `c` of its edge polynomial with
`(q, c) ∉ E`, `K_q(c) = 0`. -/
theorem theorem_3_2_d_exceptional (hpair : IsPair A G F) {E : Finset (ℚ × ℂ)}
    (hE : ∀ (q : ℚ) (c : ℂ), 0 < q → (q, c) ∉ E →
      AdmitsUniformExactPresentation A G F (omegaSetDef q c))
    {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).rootMultiplicity c = 1)
    (hqc : (q, c) ∉ E) :
    edgeContactTerm A G F P q c = 0 :=
  (theorem_3_2_d P A G F hpair hq hc (hE q c (edgeSlopes_pos P hq) hqc)).2

end NewtonTree.Section3
