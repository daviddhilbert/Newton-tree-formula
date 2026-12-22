import NewtonTreeSection5.Multiplicity
import NewtonTreeSection5.LeadingTerms

/-! # Section 5: Theorem 5.2 (a), the case `μ = 1`

For a pair `(A, G, F)`, a slope `q ∈ ℚ⁺`, `c ∈ ℂ^×` and a nonzero `P''` with `Q_{P''}(c) ≠ 0`:
`D^{A,1}_q(c; P'') = D^A_q(c)` (`theorem_5_2_a_one`), Step 3 of the proof: the map
`(x, y) ↦ (x, y P''(G(x), F(x)))` is a definable bijection from the Milnor fiber of `H` on `Â^1` onto
`{x ∈ A^c_q : p v(G(x)) = 1} × rv(t)^♯`. -/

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

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- On the radial domain, a polynomial whose edge polynomial does not vanish at `c` has nonzero value. -/
private theorem radial_eval_ne_zero (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ}
    (hc : c ≠ 0) {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : (edgePoly P q).eval c ≠ 0)
    (x : A) (hx : x.val ∈ (radialDomain A G F q c).carrier) :
    cEval P ![(G x).val 0, (F x).val 0] ≠ 0 := by
  obtain ⟨x', he, hg, hf, hr⟩ := hx
  have hxx' : x' = x := Subtype.ext he
  subst x'
  let a := (G x).val 0
  let b := (F x).val 0
  let rv := RVOperations.rvHom (M := 𝕌)
  have ha : rv a ≠ 0 := (RVOperations.rv_ne_zero a).mpr hg
  have hratio : rv (b ^ q.den / a ^ q.num.natAbs) = rv (cVF c) := hr
  have hrel : rv b ^ q.den = rv (cVF c) * rv a ^ q.num.natAbs := by
    rw [map_div₀, map_pow, map_pow] at hratio
    exact (div_eq_iff (pow_ne_zero _ ha)).mp hratio
  have homega : ![rvU a, rvU b] ∈ omegaSet q c := by
    refine ⟨fun i => ?_, hrel⟩
    fin_cases i
    · exact ⟨(RVOperations.rv_ne_zero a).mpr hg, hpair.1 x⟩
    · exact ⟨(RVOperations.rv_ne_zero b).mpr hf, hpair.2 x⟩
  apply (RVOperations.rv_ne_zero _).mp
  change rvU (cEval P ![a, b]) ≠ 0
  rw [edge_rv_nonroot hP hq hc hQ homega]
  exact mul_ne_zero
    ((RVOperations.rv_ne_zero _).mpr ((map_ne_zero (ambientComplexFieldHom ambient.e)).mpr hQ))
    ((RVOperations.rv_ne_zero _).mpr (mul_ne_zero (pow_ne_zero _ hg) (pow_ne_zero _ hf)))

/-- The Milnor fiber defining `dmuClass` at multiplicity one. -/
private def oneMilnorSlice (q : ℚ) (c : ℂ) (P : MvPolynomial (Fin 2) ℂ) :
    GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) (n + 1) 0) :=
  let D := setCToS0 (hatDomain A G F q c)
  let φ := mapCToS0 (powMap (hatG A G F q c) q.num.natAbs)
  let I := ratPoint 1
  let hI := isRationalPolyhedralSet_ratPoint 1
  milnorSlice (mixedToS (valueRestrict D φ I hI))
    ((vfMapToS (mapCToS0 (hatMap A G F q c 1 P))).restrict (valueRestrict_subset D φ I hI))

/-- Membership in the Milnor fiber is the radial condition on the base point and the leading term
condition on the value of `H`. -/
private theorem mem_oneMilnorSlice (q : ℚ) (c : ℂ) (P : MvPolynomial (Fin 2) ℂ)
    (w : (rawMixedSpace (M := 𝕌) (n + 1) 0).Carrier) :
    w ∈ (oneMilnorSlice A G F q c P).carrier ↔
      ∃ v : hatDomain A G F q c, v.val = w ∧
        (hatBase A G F q c v).val ∈
          (radialSet A G F q c (ratPoint 1) (isRationalPolyhedralSet_ratPoint 1)).carrier ∧
        rvLead ((hatMap A G F q c 1 P v).val 0) = rvLead tElem := by
  let D := setCToS0 (hatDomain A G F q c)
  let φ := mapCToS0 (powMap (hatG A G F q c) q.num.natAbs)
  let I := ratPoint 1
  let hI := isRationalPolyhedralSet_ratPoint 1
  let R := valueRestrict D φ I hI
  let toHat (u : mixedToS R) : hatDomain A G F q c :=
    ⟨u.val, valueRestrict_subset D φ I hI u.property⟩
  change (∃ u : mixedToS R, u.val = w ∧ rvLead ((hatMap A G F q c 1 P (toHat u)).val 0) =
    rvLead tElem) ↔ _
  have hbase (v : hatDomain A G F q c) :
      (∃ s ∈ I, (s 0).val = Values.vfValueHom ((φ v).val 0)) ↔
        (hatBase A G F q c v).val ∈ (radialSet A G F q c I hI).carrier := by
    rw [radialSet_carrier_eq]
    constructor
    · intro hv
      exact ⟨v.property.1, hatBase A G F q c v, rfl, hv⟩
    · rintro ⟨_, x, hx, hs⟩
      have he : x = hatBase A G F q c v := Subtype.ext hx
      rw [he] at hs
      exact hs
  constructor
  · rintro ⟨u, rfl, hr⟩
    obtain ⟨v, hv, hs⟩ := u.property
    have he : toHat u = v := Subtype.ext hv.symm
    exact ⟨v, hv, (hbase v).mp hs, he ▸ hr⟩
  · rintro ⟨v, rfl, hx, hr⟩
    exact ⟨⟨v.val, ⟨v, rfl, (hbase v).mpr hx⟩⟩, rfl, hr⟩

/-! ## Theorem 5.2 (a), second assertion -/

/-- **Theorem 5.2 (a), second assertion.** Let `(A, G, F)` be a pair, `q ∈ ℚ⁺`, `c ∈ ℂ^×` and `P''`
nonzero with `Q_{P''}(c) ≠ 0`. Then `D^{A,1}_q(c; P'') = D^A_q(c)`. -/
theorem theorem_5_2_a_one (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0)
    {P'' : MvPolynomial (Fin 2) ℂ} (hP'' : P'' ≠ 0) (hQ : (edgePoly P'' q).eval c ≠ 0) :
    dmuClass A G F q c 1 P'' = radialClass A G F q c := by
  let M := oneMilnorSlice A G F q c P''
  let X := mixedToS (radialSet A G F q c (ratPoint 1) (isRationalPolyhedralSet_ratPoint 1))
  let T := leadingBall S_base (rvLead tElem) rv_t_singleton_definable
  let B := vfSetObject T
  have hsub : M.carrier ⊆ (hatDomain A G F q c).carrier := by
    intro w hw
    obtain ⟨v, rfl, _, _⟩ := (mem_oneMilnorSlice A G F q c P'' w).mp hw
    exact v.property
  let toHat (w : M) : hatDomain A G F q c := ⟨w.val, hsub w.property⟩
  have hmem (w : M) : (hatBase A G F q c (toHat w)).val ∈ X.carrier ∧
      rvLead ((hatMap A G F q c 1 P'' (toHat w)).val 0) = rvLead tElem := by
    obtain ⟨v, he, hx, hr⟩ := (mem_oneMilnorSlice A G F q c P'' w.val).mp w.property
    have he' : v = toHat w := Subtype.ext he
    exact he' ▸ ⟨hx, hr⟩
  have hreal : C_base.real ⊆ S_base.real := DiamondIntegral.Section8.Remark815.CC_sub_real ambient
  have hgamma : C_base.gamma ⊆ S_base.gamma := Set.empty_subset _
  let base := ((hatBase A G F q c).monoBase hreal hgamma).restrict hsub
  let H := ((hatMap A G F q c 1 P'').monoBase hreal hgamma).restrict hsub
  let rvCoords := GammaGroundMap.ofGlobal M
    (GammaGroundDefSet.univ ambient.hc S_base (rawRVSpace (M := 𝕌) 0))
    (universalProductSnd (rawVFSpace (M := 𝕌) (n + 1)) (rawRVSpace 0) S_base.real)
    (fun _ => Set.mem_univ _)
  let f : GammaGroundMap M (X.prod T) :=
    (base.corestrict (fun w => (hmem w).1)).pair
      ((H.pair rvCoords).corestrict (fun w => (hmem w).2))
  let evalAt (x : A) := cEval P'' ![(G x).val 0, (F x).val 0]
  have hf : Function.Bijective f := by
    constructor
    · intro u v he
      have hfirst : (Fin.init u.val.1, u.val.2) = (Fin.init v.val.1, v.val.2) :=
        congrArg (fun w : X.prod T => w.val.1) he
      have hb : hatBase A G F q c (toHat u) = hatBase A G F q c (toHat v) := Subtype.ext hfirst
      have hz : (hatMap A G F q c 1 P'' (toHat u)).val 0 =
          (hatMap A G F q c 1 P'' (toHat v)).val 0 :=
        congrArg (fun w : X.prod T => w.val.2.1 0) he
      rw [hatMap_apply, hatMap_apply, pow_one, pow_one, ← hb] at hz
      have hn := radial_eval_ne_zero A G F hpair hq hc hP'' hQ
        (hatBase A G F q c (toHat u)) (toHat u).property.1
      have hy : u.val.1 (Fin.last n) = v.val.1 (Fin.last n) := mul_right_cancel₀ hn hz
      have hi : Fin.init u.val.1 = Fin.init v.val.1 := congrArg Prod.fst hfirst
      have hvf : u.val.1 = v.val.1 := by
        calc
          u.val.1 = Fin.snoc (Fin.init u.val.1) (u.val.1 (Fin.last n)) := (Fin.snoc_init_self _).symm
          _ = Fin.snoc (Fin.init v.val.1) (v.val.1 (Fin.last n)) := congrArg₂ Fin.snoc hi hy
          _ = v.val.1 := Fin.snoc_init_self _
      exact Subtype.ext (Prod.ext hvf (Subsingleton.elim _ _))
    · intro u
      have hx : u.val.1 ∈ (radialDomain A G F q c).carrier :=
        radialSet_subset_radialDomain A G F q c (ratPoint 1) (isRationalPolyhedralSet_ratPoint 1)
          u.property.1
      let x : A := ⟨u.val.1, radialDomain_subset A G F q c hx⟩
      let z := u.val.2.1 0
      have hr : rvLead z = rvLead tElem := u.property.2
      have hz : z ≠ 0 := fun h =>
        rv_t_ne_zero (hr.symm.trans ((DiamondIntegral.Section2.rv_eq_zero_iff z).mpr h))
      have hn : evalAt x ≠ 0 := radial_eval_ne_zero A G F hpair hq hc hP'' hQ x hx
      let y := z / evalAt x
      let a : Fin (n + 1) → VFU := Fin.snoc (α := fun _ => VFU) u.val.1.1 y
      have hinit : Fin.init a = u.val.1.1 := Fin.init_snoc (α := fun _ => VFU) y u.val.1.1
      have hbasePoint : (Fin.init a, u.val.1.2) = u.val.1 := Prod.ext hinit rfl
      have hlast : a (Fin.last n) = y := Fin.snoc_last (α := fun _ => VFU) y u.val.1.1
      let v : hatDomain A G F q c := ⟨(a, u.val.1.2), by
        change (Fin.init a, u.val.1.2) ∈ (radialDomain A G F q c).carrier ∧ a (Fin.last n) ≠ 0
        rw [hbasePoint, hlast]
        exact ⟨hx, div_ne_zero hz hn⟩⟩
      have hb : hatBase A G F q c v = x := Subtype.ext hbasePoint
      have hH : (hatMap A G F q c 1 P'' v).val 0 = z := by
        rw [hatMap_apply, pow_one, hb]
        change a (Fin.last n) * evalAt x = z
        rw [hlast, div_mul_cancel₀ _ hn]
      let w : M := ⟨v.val, (mem_oneMilnorSlice A G F q c P'' v.val).mpr
        ⟨v, rfl, by rw [hb]; exact u.property.1, (congrArg rvLead hH).trans hr⟩⟩
      have hw : toHat w = v := Subtype.ext rfl
      refine ⟨w, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _)))⟩
      · change (hatBase A G F q c (toHat w)).val = u.val.1
        rw [hw, hb]
      · funext i
        fin_cases i
        change (hatMap A G F q c 1 P'' (toHat w)).val 0 = z
        rw [hw, hH]
  let pack := gammaGroundMixedPack X T
  let e : GammaGroundBijection M ((vfSetObject X).product B).domain :=
    ⟨pack.toImage.comp f, (pack.toImage_bijective (gammaGroundMixedPack_injective X T)).comp hf⟩
  have hclass : vfClass (vfSetObject M) = vfClass ((vfSetObject X).product B) :=
    DiamondIntegral.Section5.nativeVFClass_bijection _ _ e
  have hB : VolObj B = 1 := Vol_leadingBall_rv_t
  change Vol (vfClass (vfSetObject M)) = VolObj (vfSetObject X)
  rw [hclass]
  calc
    Vol (vfClass ((vfSetObject X).product B)) = VolObj (vfSetObject X) * VolObj B := by
      unfold VolObj vfClass
      rw [gammaGroundVFSemiringClass_product, ← Algebra.GrothendieckAddGroup.of_mul_of, map_mul]
    _ = VolObj (vfSetObject X) := by rw [hB, mul_one]

end NewtonTree.Section5
