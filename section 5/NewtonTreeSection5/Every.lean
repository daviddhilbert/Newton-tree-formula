import NewtonTreeSection5.Multiplicity
import NewtonTreeSection5.Factorization

/-! # Section 5: the formula for every polynomial (Theorem 5.4 (a))

Let `D = (A, G, F)` be a pair, `P` a nonzero complex polynomial with `P(0, 0) = 0`, and `Φ` a
factorization `P = P_0 ∏_l P_l^{μ_l}` as in `Factorization`. The Newton tree `𝒯_red` of
`P_red = ∏_l P_l` is finite (`Factorization.tree`). For a node `v` of `𝒯_red`, with pair
`(A_v, G_v, F_v) = nodePair D v` and `P_v = nodePoly Φ.main v` (the transform of `∏_l P_l^{μ_l}`):

* `multContactTerm D Φ v q c = K^v_q(c) = C^v_q(c) + D^{A_v, μ^v_q(c)}_q(c; P''_{v,q,c})`, with
  `C^v_q(c)` the contact class of `P_v` and the pair of `v` (Definition 3.1), `μ^v_q(c)` and
  `P''_{v,q,c}` as in `Factorization.rootMult`, `Factorization.rootCofactor`;
* `multNodeTerm D Φ v = ∑_κ T^v_κ + ∑_κ Ψ̇^v_κ + ∑_κ ∑_c (−D^{A_v, μ^v_κ(c)}_{q^v_κ}(c; P''_{v,κ,c})
  + K^v_κ(c))`, the vertex terms over the slope intervals of `P_v` (`regionLowers`), the edge terms and
  the contact terms over the edge slopes of `P_v`, and `c` over the roots that are simple for
  `(P_red)_v` (`simpleRoots (nodePoly Φ.red v) q`).

**Theorem 5.4.**

* (a) `theorem_5_4_a`: `𝒮_{P(G, F)}([A]) = ∑_{v ∈ 𝒯_red} multNodeTerm D Φ v` (the algebraic
  assertions of (a) are in `Factorization`).

Part (b) is in `EveryContact`. -/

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

variable {n : ℕ} (D : PairData n) {P : MvPolynomial (Fin 2) ℂ} (Φ : Factorization P)

/-- **Theorem 5.4 (a), the contact term `K^v_q(c)`.** At a node `v`, for an edge slope `q` and a root
`c`: `K^v_q(c) = C^v_q(c) + D^{A_v, μ^v_q(c)}_q(c; P''_{v,q,c})`, where `C^v_q(c)` is the contact
class of `P_v` and the pair of `v`. -/
def multContactTerm (v : List (ℚ × ℂ)) (q : ℚ) (c : ℂ) : KMuHatVar :=
  edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) q c +
    dmuClass (nodePair D v).A (nodePair D v).G (nodePair D v).F q c (Φ.rootMult v q c)
      (Φ.rootCofactor v q c)

/-- **Theorem 5.4 (a), the terms of a node.** At a node `v` of `𝒯_red`:
`∑_κ T^v_κ + ∑_κ Ψ̇^v_κ + ∑_κ ∑_c (−D^{A_v, μ^v_κ(c)}_{q^v_κ}(c; P''_{v,κ,c}) + K^v_κ(c))`, with the
vertex and edge terms of `P_v` and the pair of `v`, and `c` running over the roots of the edge
polynomials that are simple for `(P_red)_v`. -/
def multNodeTerm (v : List (ℚ × ℂ)) : KMuHatVar :=
  ∑ a ∈ regionLowers (nodePoly Φ.main v),
      vertexTerm (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) a +
    ∑ q ∈ edgeSlopes (nodePoly Φ.main v),
      edgePsiDot (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) q +
    ∑ q ∈ edgeSlopes (nodePoly Φ.main v), ∑ c ∈ simpleRoots (nodePoly Φ.red v) q,
      (-dmuClass (nodePair D v).A (nodePair D v).G (nodePair D v).F q c (Φ.rootMult v q c)
          (Φ.rootCofactor v q c) +
        multContactTerm D Φ v q c)

/-! ## Removing the factor with nonzero constant coefficient -/

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_lt_one_iff (x : VFU) : valU x < 1 ↔ 1 < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  simpa only [map_one] using not_congr (valU_le_iff 1 x)

private theorem valU_cVF_eq_one {c : ℂ} (hc : c ≠ 0) : valU (cVF c) = 1 := by
  apply le_antisymm
  · exact (Valuation.mem_valuationSubring_iff valU _).mp (complex_mem_valuationSubring c)
  · have h := (valU_le_iff 1 (cVF c)).mpr
      (by rw [map_one, DiamondIntegral.Section8.Milnor.complex_value ambient c hc])
    simpa only [map_one] using h

private theorem cVF_ne_zero {c : ℂ} (hc : c ≠ 0) : cVF c ≠ 0 :=
  fun h => hc ((ambientComplexFieldHom ambient.e).injective (h.trans (map_zero _).symm))

private def cTerm (R : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) (m : Fin 2 →₀ ℕ) : VFU :=
  cVF (R.coeff m) * (ab 0 ^ m 0 * ab 1 ^ m 1)

private theorem cEval_eq_sum (R : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval R ab = ∑ m ∈ R.support, cTerm R ab m := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [cTerm, Fin.prod_univ_two]

/-- At inputs of positive value the nonzero constant term determines the leading term. -/
private theorem rvU_cEval_eq_constantCoeff (R : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU)
    (hR : MvPolynomial.constantCoeff R ≠ 0) (ha : 1 < Values.vfValueHom (ab 0))
    (hb : 1 < Values.vfValueHom (ab 1)) :
    rvU (cEval R ab) = rvU (cVF (MvPolynomial.constantCoeff R)) := by
  let k := cVF (MvPolynomial.constantCoeff R)
  have hk : k ≠ 0 := cVF_ne_zero hR
  have hkval : valU k = 1 := valU_cVF_eq_one hR
  have hmem : 0 ∈ R.support := MvPolynomial.mem_support_iff.mpr hR
  have hterm0 : cTerm R ab 0 = k := by
    simp [cTerm, k, MvPolynomial.constantCoeff_eq]
  have hdiff : cEval R ab - k = ∑ m ∈ R.support.erase 0, cTerm R ab m := by
    rw [cEval_eq_sum, ← Finset.add_sum_erase _ _ hmem, hterm0, add_sub_cancel_left]
  have ha' := (valU_lt_one_iff (ab 0)).mpr ha
  have hb' := (valU_lt_one_iff (ab 1)).mpr hb
  have hsmall : valU (k - cEval R ab) < 1 := by
    rw [Valuation.map_sub_swap, hdiff]
    apply Valuation.map_sum_lt' valU zero_lt_one
    intro m hm
    obtain ⟨hm0, hmR⟩ := Finset.mem_erase.mp hm
    have hcoords : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
      by_contra! h
      apply hm0
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [cTerm, map_mul, map_pow, valU_cVF_eq_one (MvPolynomial.mem_support_iff.mp hmR),
      one_mul]
    rcases hcoords with hi | hj
    · exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hb'.le)).trans_lt
        (pow_lt_one₀ zero_le ha' hi)
    · exact (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le ha'.le)).trans_lt
        (pow_lt_one₀ zero_le hb' hj)
  have heval : cEval R ab ≠ 0 := by
    intro h
    rw [h, sub_zero, hkval] at hsmall
    exact (lt_irrefl _ hsmall)
  symm
  change CanonicalRV.encodedRv k = CanonicalRV.encodedRv (cEval R ab)
  rw [← CanonicalRV.same_fibers valU Values.presentation_compatible k (cEval R ab),
    _root_.RVCalc.rv_eq_iff hk heval, hkval]
  exact hsmall

private theorem rv_cVF_mul_eq_t_iff {c : ℂ} (hc : c ≠ 0) (y : VFU) :
    rvU (cVF c * y) = rvU tElem ↔ rvU y = rvScalarT c⁻¹ := by
  have hcV : cVF c ≠ 0 := cVF_ne_zero hc
  have hinv : cVF c⁻¹ = (cVF c)⁻¹ := map_inv₀ (ambientComplexFieldHom ambient.e) c
  let ν := RVOperations.rvHom (M := 𝕌)
  change ν (cVF c * y) = ν tElem ↔ ν y = ν (cVF c⁻¹ * tElem)
  constructor
  · intro h
    have hmul := congrArg (fun z => ν (cVF c⁻¹) * z) h
    rw [← map_mul, ← map_mul, ← mul_assoc, hinv, inv_mul_cancel₀ hcV, one_mul, ← hinv] at hmul
    exact hmul
  · intro h
    have hmul := congrArg (fun z => ν (cVF c) * z) h
    rw [← map_mul, ← map_mul, ← mul_assoc, hinv, mul_inv_cancel₀ hcV, one_mul] at hmul
    exact hmul

private theorem volObj_eq_of_carrier_eq
    {A B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : A.carrier = B.carrier) :
    VolObj (vfSetObject A) = VolObj (vfSetObject B) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

private theorem rv_compMap_eq_t_iff_main (hD : IsPair D.A D.G D.F) (x : D.A) :
    rvU ((compMap P D.G D.F x).val 0) = rvU tElem ↔
      rvU ((compMap Φ.main D.G D.F x).val 0) = rvScalarT (MvPolynomial.constantCoeff Φ.unitPart)⁻¹ := by
  let ab : Fin 2 → VFU := ![(D.G x).val 0, (D.F x).val 0]
  let c := MvPolynomial.constantCoeff Φ.unitPart
  change rvU (cEval P ab) = rvU tElem ↔ rvU (cEval Φ.main ab) = rvScalarT c⁻¹
  have hmul : cEval P ab = cEval Φ.unitPart ab * cEval Φ.main ab := by
    have hfac : P = Φ.unitPart * Φ.main := Φ.eq
    calc
      cEval P ab = cEval (Φ.unitPart * Φ.main) ab := congrArg (fun R => cEval R ab) hfac
      _ = _ := by simp only [cEval, DiamondIntegral.Section8.Milnor.fN, map_mul]
  have hc : c ≠ 0 := Φ.unitPart_constantCoeff
  have hr := rvU_cEval_eq_constantCoeff Φ.unitPart ab hc (hD.1 x) (hD.2 x)
  have hrv : rvU (cEval P ab) = rvU (cVF c * cEval Φ.main ab) := by
    let ν := RVOperations.rvHom (M := 𝕌)
    change ν (cEval P ab) = ν (cVF c * cEval Φ.main ab)
    change ν (cEval Φ.unitPart ab) = ν (cVF c) at hr
    rw [hmul, map_mul, map_mul, hr]
  rw [hrv, rv_cVF_mul_eq_t_iff hc]

private theorem milnorOpC_eq_main (hD : IsPair D.A D.G D.F) :
    milnorOpC D.A (compMap P D.G D.F) = milnorOpC D.A (compMap Φ.main D.G D.F) := by
  let A₀ := setCToS0 D.A
  let H := mapCToS0 (compMap Φ.main D.G D.F)
  let c := MvPolynomial.constantCoeff Φ.unitPart
  have hc : c ≠ 0 := Φ.unitPart_constantCoeff
  calc
    _ = VolObj (vfSetObject (scalarSlice (mixedToS A₀) (vfMapToS H) c⁻¹)) := by
      unfold milnorOpC milnorOp
      apply volObj_eq_of_carrier_eq
      ext x
      exact exists_congr fun a => and_congr_right fun _ =>
        rv_compMap_eq_t_iff_main D Φ hD ⟨a.val, a.property⟩
    _ = _ := lemma_4_4 A₀ H c⁻¹ (inv_ne_zero hc)

/-! ## Decomposition at the nodes of the reduced tree -/

private theorem nodePoly_main_constantCoeff (h0 : MvPolynomial.constantCoeff P = 0)
    {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree Φ.red) :
    MvPolynomial.constantCoeff (nodePoly Φ.main v) = 0 := by
  cases v with
  | nil =>
    have hfac : P = Φ.unitPart * Φ.main := Φ.eq
    rw [hfac, map_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left Φ.unitPart_constantCoeff
  | cons s v =>
    obtain ⟨hv, hs⟩ := cons_mem_newtonTree.mp hv
    have hq := (mem_childIndex.mp hs).1
    rw [← theorem_5_4_a_slopes Φ hv] at hq
    exact lemma_4_2_c_constantCoeff (nodePoly Φ.main v) hq s.2

/-- The contact classes at the roots that have children in the reduced tree. -/
private def multNodeMultipleTerm (v : List (ℚ × ℂ)) : KMuHatVar :=
  ∑ q ∈ edgeSlopes (nodePoly Φ.red v), ∑ c ∈ multipleRoots (nodePoly Φ.red v) q,
    edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) q c

private theorem node_milnor_eq_terms (hD : IsPair D.A D.G D.F) (hP : Φ.main ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) :
    milnorOpC (nodePair D v).A (compMap (nodePoly Φ.main v) (nodePair D v).G (nodePair D v).F) =
      multNodeTerm D Φ v + multNodeMultipleTerm D Φ v := by
  let contact (q : ℚ) (c : ℂ) :=
    edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) q c
  have hslopes := theorem_5_4_a_slopes Φ hv
  have hsplit :
      (∑ q ∈ edgeSlopes (nodePoly Φ.main v), ∑ c ∈ (edgePoly (nodePoly Φ.main v) q).roots.toFinset,
        contact q c) =
      (∑ q ∈ edgeSlopes (nodePoly Φ.main v), ∑ c ∈ simpleRoots (nodePoly Φ.red v) q, contact q c) +
        ∑ q ∈ edgeSlopes (nodePoly Φ.red v), ∑ c ∈ multipleRoots (nodePoly Φ.red v) q, contact q c := by
    rw [hslopes, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hunion, hdisj⟩ := roots_toFinset_eq_union (nodePoly Φ.red v) q
    rw [theorem_5_4_a_roots Φ hv (edgeSlopes_pos _ hq), hunion, Finset.sum_union hdisj]
  rw [theorem_3_2_a _ _ _ _ (isPair_nodePair hD hv)
    (nodePoly_ne_zero_of_steps hP (step_pos_of_mem_newtonTree hv))
    (nodePoly_main_constantCoeff Φ h0 hv)]
  unfold multNodeTerm multNodeMultipleTerm
  simp only [multContactTerm, neg_add_cancel_comm_assoc]
  rw [hsplit, ← add_assoc]

private theorem nodeMultipleTerm_eq_sum_childIndex (v : List (ℚ × ℂ)) :
    multNodeMultipleTerm D Φ v = ∑ s ∈ childIndex (nodePoly Φ.red v),
      edgeContactClass (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) s.1 s.2 := by
  have hdisj : Set.PairwiseDisjoint (↑(edgeSlopes (nodePoly Φ.red v)) : Set ℚ)
      (fun q => (multipleRoots (nodePoly Φ.red v) q).image (fun c => (q, c))) := by
    intro q _ r _ hqr
    change Disjoint ((multipleRoots (nodePoly Φ.red v) q).image (fun c => (q, c)))
      ((multipleRoots (nodePoly Φ.red v) r).image (fun c => (r, c)))
    rw [Finset.disjoint_left]
    intro s hs ht
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨d, _, hd⟩ := Finset.mem_image.mp ht
    exact hqr (congrArg Prod.fst hd).symm
  unfold multNodeMultipleTerm childIndex
  rw [Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun q _ => ?_
  symm
  apply Finset.sum_image (g := fun c => (q, c))
  intro c _ d _ h
  exact congrArg Prod.snd h

private theorem nodeMultipleTerm_eq_zero_of_childIndex_eq_empty {v : List (ℚ × ℂ)}
    (h : childIndex (nodePoly Φ.red v) = ∅) : multNodeMultipleTerm D Φ v = 0 := by
  rw [nodeMultipleTerm_eq_sum_childIndex, h, Finset.sum_empty]

private theorem nodeMultipleTerm_eq_sum_children (hD : IsPair D.A D.G D.F) (hP : Φ.main ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) :
    multNodeMultipleTerm D Φ v = ∑ s ∈ childIndex (nodePoly Φ.red v),
      (multNodeTerm D Φ (s :: v) + multNodeMultipleTerm D Φ (s :: v)) := by
  rw [nodeMultipleTerm_eq_sum_childIndex]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hchild : s :: v ∈ newtonTree Φ.red := cons_mem_newtonTree.mpr ⟨hv, hs⟩
  obtain ⟨hq, hc⟩ := step_pos_of_mem_newtonTree hchild s List.mem_cons_self
  calc
    _ = milnorOpC (nodePair D (s :: v)).A
        (compMap (nodePoly Φ.main (s :: v)) (nodePair D (s :: v)).G (nodePair D (s :: v)).F) := by
      simpa only [nodePair, nodePoly, PairData.child] using
        (lemma_4_2_b (nodePair D v).A (nodePair D v).G (nodePair D v).F (nodePoly Φ.main v) hq hc).2
    _ = _ := node_milnor_eq_terms D Φ hD hP h0 hchild

/-! ## Expansion over finite subtrees -/

section Subtrees

variable (R : MvPolynomial (Fin 2) ℂ)

private def childNodes (v : List (ℚ × ℂ)) : Finset (List (ℚ × ℂ)) :=
  (childIndex (nodePoly R v)).image (fun s => s :: v)

private theorem mem_childNodes_iff {s : ℚ × ℂ} {v w : List (ℚ × ℂ)} :
    s :: v ∈ childNodes R w ↔ v = w ∧ s ∈ childIndex (nodePoly R w) := by
  unfold childNodes
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, heq⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj heq
    exact ⟨rfl, ht⟩
  · rintro ⟨rfl, hs⟩
    exact ⟨s, hs, rfl⟩

private theorem not_mem_childNodes_self (v : List (ℚ × ℂ)) : v ∉ childNodes R v := by
  intro hv
  unfold childNodes at hv
  obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hv
  have hlength := congrArg List.length hs
  simp only [List.length_cons] at hlength
  omega

/-- The parent of a longest path in a nontrivial full subtree has only leaf children there. -/
private theorem deepest_parent {T : Finset (List (ℚ × ℂ))} (hT : IsFullSubtree R T)
    (hne : T ≠ {[]}) :
    ∃ v ∈ T, (childNodes R v).Nonempty ∧ childNodes R v ⊆ T ∧
      ∀ u ∈ childNodes R v, ∀ s ∈ childIndex (nodePoly R u), s :: u ∉ T := by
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
    refine ⟨v, hv, ⟨s :: v, (mem_childNodes_iff R).mpr ⟨rfl, hs⟩⟩, ?_, ?_⟩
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

/-- A full subtree stays full when all the leaf children of a single parent are removed. -/
private theorem prune_fullSubtree {T : Finset (List (ℚ × ℂ))} {v : List (ℚ × ℂ)}
    (hT : IsFullSubtree R T)
    (hleaves : ∀ u ∈ childNodes R v, ∀ s ∈ childIndex (nodePoly R u), s :: u ∉ T) :
    IsFullSubtree R (T \ childNodes R v) := by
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
      exact (mem_childNodes_iff R).mpr ⟨rfl, hs⟩
    · rcases hT.2.2.2 u (Finset.mem_sdiff.mp hu).1 with hall | hnone
      · refine Or.inl (fun s hs => Finset.mem_sdiff.mpr ⟨hall s hs, ?_⟩)
        exact fun h => huv ((mem_childNodes_iff R).mp h).1
      · exact Or.inr (fun s hs hsu => hnone s hs (Finset.mem_sdiff.mp hsu).1)

/-- Pruning exchanges the removed children that were on the boundary for their parent. -/
private theorem prune_boundary {T : Finset (List (ℚ × ℂ))} {v : List (ℚ × ℂ)}
    (hv : v ∈ T) (hC : (childNodes R v).Nonempty) (hCT : childNodes R v ⊆ T)
    (hleaves : ∀ u ∈ childNodes R v, ∀ s ∈ childIndex (nodePoly R u), s :: u ∉ T) :
    v ∈ treeBoundary R (T \ childNodes R v) ∧
      treeBoundary R T =
        (treeBoundary R (T \ childNodes R v)).erase v ∪
          (childNodes R v).filter (fun u => (childIndex (nodePoly R u)).Nonempty) ∧
      Disjoint ((treeBoundary R (T \ childNodes R v)).erase v)
        ((childNodes R v).filter (fun u => (childIndex (nodePoly R u)).Nonempty)) := by
  have hindex : (childIndex (nodePoly R v)).Nonempty := by
    obtain ⟨u, hu⟩ := hC
    unfold childNodes at hu
    obtain ⟨s, hs, _⟩ := Finset.mem_image.mp hu
    exact ⟨s, hs⟩
  have hvboundary : v ∈ treeBoundary R (T \ childNodes R v) := by
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hv, not_mem_childNodes_self R v⟩, hindex, ?_⟩
    intro s hs hsu
    exact (Finset.mem_sdiff.mp hsu).2 ((mem_childNodes_iff R).mpr ⟨rfl, hs⟩)
  have hvnot : v ∉ treeBoundary R T := by
    obtain ⟨s, hs⟩ := hindex
    intro h
    exact (Finset.mem_filter.mp h).2.2 s hs (hCT ((mem_childNodes_iff R).mpr ⟨rfl, hs⟩))
  refine ⟨hvboundary, ?_, ?_⟩
  · ext u
    simp only [Finset.mem_union, Finset.mem_erase, treeBoundary, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hu, hune, hnone⟩
      by_cases huC : u ∈ childNodes R v
      · exact Or.inr ⟨huC, hune⟩
      · have huv : u ≠ v := by
          rintro rfl
          exact hvnot (Finset.mem_filter.mpr ⟨hu, hune, hnone⟩)
        exact Or.inl ⟨huv, ⟨hu, huC⟩, hune, fun s hs hsu => hnone s hs hsu.1⟩
    · rintro (⟨huv, ⟨hu, _⟩, hune, hnone⟩ | ⟨huC, hune⟩)
      · refine ⟨hu, hune, fun s hs hsu => hnone s hs ⟨hsu, ?_⟩⟩
        exact fun h => huv ((mem_childNodes_iff R).mp h).1
      · exact ⟨hCT huC, hune, hleaves u huC⟩
  · rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hu₁).2).1).2
      (Finset.mem_filter.mp hu₂).1

private theorem isFullSubtree_toFinset (hfin : (newtonTree R).Finite) :
    IsFullSubtree R hfin.toFinset := by
  refine ⟨hfin.mem_toFinset.mpr (nil_mem_newtonTree R), ?_, ?_, ?_⟩
  · exact fun _ hv => hfin.mem_toFinset.mp hv
  · intro s v hv
    exact hfin.mem_toFinset.mpr (cons_mem_newtonTree.mp (hfin.mem_toFinset.mp hv)).1
  · intro v hv
    exact Or.inl fun s hs => hfin.mem_toFinset.mpr
      (cons_mem_newtonTree.mpr ⟨hfin.mem_toFinset.mp hv, hs⟩)

private theorem treeBoundary_toFinset (hfin : (newtonTree R).Finite) :
    treeBoundary R hfin.toFinset = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  obtain ⟨hv, ⟨s, hs⟩, hnone⟩ := Finset.mem_filter.mp hv
  exact hnone s hs (hfin.mem_toFinset.mpr
    (cons_mem_newtonTree.mpr ⟨hfin.mem_toFinset.mp hv, hs⟩))

end Subtrees

/-- The expansion through a full subtree leaves one contact sum at each boundary node. -/
private theorem milnorOpC_main_eq_subtree (hD : IsPair D.A D.G D.F) (hP : Φ.main ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) {T₀ : Finset (List (ℚ × ℂ))}
    (hT₀ : IsFullSubtree Φ.red T₀) :
    milnorOpC D.A (compMap Φ.main D.G D.F) =
      ∑ v ∈ T₀, multNodeTerm D Φ v +
        ∑ v ∈ treeBoundary Φ.red T₀, multNodeMultipleTerm D Φ v := by
  induction T₀ using Finset.strongInductionOn with
  | _ T ih =>
    by_cases hsingleton : T = {[]}
    · subst T
      have hroot := node_milnor_eq_terms D Φ hD hP h0 (nil_mem_newtonTree Φ.red)
      change milnorOpC D.A (compMap Φ.main D.G D.F) =
        multNodeTerm D Φ [] + multNodeMultipleTerm D Φ [] at hroot
      rw [hroot, Finset.sum_singleton, treeBoundary, Finset.sum_filter, Finset.sum_singleton]
      by_cases hc : (childIndex (nodePoly Φ.red [])).Nonempty
      · simp [hc]
      · simp [hc, nodeMultipleTerm_eq_zero_of_childIndex_eq_empty D Φ
          (Finset.not_nonempty_iff_eq_empty.mp hc)]
    · obtain ⟨v, hv, hchildren, hsubset, hleaves⟩ := deepest_parent Φ.red hT₀ hsingleton
      obtain ⟨hboundary, hsplit, hdisjoint⟩ := prune_boundary Φ.red hv hchildren hsubset hleaves
      have hfiltered :
          ∑ u ∈ (childNodes Φ.red v).filter (fun u => (childIndex (nodePoly Φ.red u)).Nonempty),
              multNodeMultipleTerm D Φ u =
            ∑ u ∈ childNodes Φ.red v, multNodeMultipleTerm D Φ u := by
        apply Finset.sum_filter_of_ne
        intro u _ hne
        by_contra hc
        exact hne (nodeMultipleTerm_eq_zero_of_childIndex_eq_empty D Φ
          (Finset.not_nonempty_iff_eq_empty.mp hc))
      have hexpand : multNodeMultipleTerm D Φ v =
          ∑ u ∈ childNodes Φ.red v, (multNodeTerm D Φ u + multNodeMultipleTerm D Φ u) := by
        rw [childNodes, Finset.sum_image]
        · exact nodeMultipleTerm_eq_sum_children D Φ hD hP h0 (hT₀.2.1 v hv)
        · intro s _ t _ hst
          exact (List.cons.inj hst).1
      rw [ih _ (Finset.sdiff_ssubset hsubset hchildren) (prune_fullSubtree Φ.red hT₀ hleaves),
        hsplit, Finset.sum_union hdisjoint, hfiltered, ← Finset.sum_sdiff hsubset,
        ← Finset.sum_erase_add _ _ hboundary, hexpand, Finset.sum_add_distrib]
      abel

/-- **Theorem 5.4 (a) (the formula for every polynomial).** Let `(A, G, F)` be a pair and `P` a nonzero
complex polynomial with `P(0, 0) = 0`, with a factorization `P = P_0 ∏_l P_l^{μ_l}` as in Theorem 5.4.
Then, summing over the nodes `v` of the (finite) Newton tree `𝒯_red` of `P_red = ∏_l P_l`,
`𝒮_{P(G, F)}([A]) = ∑_{v ∈ 𝒯_red} (∑_κ T^v_κ + ∑_κ Ψ̇^v_κ
  + ∑_κ ∑_c (−D^{A_v, μ^v_κ(c)}_{q^v_κ}(c; P''_{v,κ,c}) + K^v_κ(c)))`,
the inner sum over the roots `c` that are simple for `(P_red)_v`. -/
theorem theorem_5_4_a (hD : IsPair D.A D.G D.F) (hP : P ≠ 0)
    (h0 : MvPolynomial.constantCoeff P = 0) :
    milnorOpC D.A (compMap P D.G D.F) = ∑ v ∈ Φ.tree, multNodeTerm D Φ v := by
  have hfac : P = Φ.unitPart * Φ.main := Φ.eq
  have hmain : Φ.main ≠ 0 := by
    intro h
    exact hP (by rw [hfac, h, mul_zero])
  unfold Factorization.tree
  rw [milnorOpC_eq_main D Φ hD,
    milnorOpC_main_eq_subtree D Φ hD hmain h0 (isFullSubtree_toFinset Φ.red Φ.finite_tree),
    treeBoundary_toFinset Φ.red Φ.finite_tree, Finset.sum_empty, add_zero]

end NewtonTree.Section5
