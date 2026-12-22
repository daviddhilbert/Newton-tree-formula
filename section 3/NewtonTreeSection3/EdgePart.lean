import NewtonTreeSection3.Terms
import NewtonTreeSection3.Dominance

/-! # Section 3: the part of the Milnor fiber on an edge (Step 2 of the proof of Theorem 3.2)

For a pair `(A, G, F)`, a polynomial `P`, `h = P(G, F)` and an edge slope `q = p/r` with base point
`V = (i, j) = faceBase P q` and edge polynomial `Q = edgePoly P q`:

* `edgeSet A G F q = E_q = {x ∈ A : GF ≠ 0, r v(F) = p v(G)}`, definable over `ℂ`;
* `edge_expansion`: equation (3.2) of the paper, `h = G^i F^j (Q(U) + ε)` with `v(ε) > 0` on `E_q`,
  written as `v(h − G^i F^j Q(U)) > v(G^i F^j)`, `U = F^r/G^p`;
* `milnorOnSub_edgeSet`: the part of the Milnor fiber of `h` in `E_q` has the volume
  `Ψ̇_q + ∑_c C_q(c)`, the sum over the distinct roots `c` of `Q`. -/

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

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
  (P : MvPolynomial (Fin 2) ℂ)

private theorem powLt_definable
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (p r : ℕ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧
        Values.vfValueHom ((h₁ y).val 0 ^ p) < Values.vfValueHom ((h₂ y).val 0 ^ r)} := by
  apply (regionLt_definable A (powMap h₁ p) (powMap h₂ r) 1 1).congr
  intro x
  change (∃ y : A, y.val = x ∧
      Values.vfValueHom (((h₁ y).val 0 ^ p) ^ (1 : ℕ)) <
        Values.vfValueHom (((h₂ y).val 0 ^ r) ^ (1 : ℕ))) ↔ _
  simp only [pow_one]
  rfl

private theorem nonzeroLocusC_definable
    (h : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧ (h y).val 0 ≠ 0} := by
  apply (A.definable.inter (zeroLocusC_definable A h).compl).congr
  intro x
  constructor
  · rintro ⟨hx, hnz⟩
    exact ⟨⟨x, hx⟩, rfl, fun h0 => hnz ⟨⟨x, hx⟩, rfl, h0⟩⟩
  · rintro ⟨y, rfl, hnz⟩
    refine ⟨y.property, ?_⟩
    rintro ⟨y', hy', h0⟩
    have heq : y' = y := Subtype.ext hy'
    exact hnz (heq ▸ h0)

/-- The set `E_q` is definable over `ℂ`. -/
theorem edgeSet_definable (q : ℚ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧ (G y).val 0 ≠ 0 ∧ (F y).val 0 ≠ 0 ∧
        Values.vfValueHom ((F y).val 0 ^ q.den) = Values.vfValueHom ((G y).val 0 ^ q.num.natAbs)} := by
  have hgnz := nonzeroLocusC_definable A G
  have hfnz := nonzeroLocusC_definable A F
  have hlt1 := powLt_definable A F G q.den q.num.natAbs
  have hlt2 := powLt_definable A G F q.num.natAbs q.den
  apply (((hgnz.inter hfnz).inter hlt1.compl).inter hlt2.compl).congr
  intro x
  constructor
  · rintro ⟨⟨⟨⟨y, rfl, hG⟩, ⟨y₂, hy₂, hF⟩⟩, hnot1⟩, hnot2⟩
    have hy₂eq : y₂ = y := Subtype.ext hy₂
    have hge : Values.vfValueHom ((G y).val 0 ^ q.num.natAbs) ≤
        Values.vfValueHom ((F y).val 0 ^ q.den) :=
      not_lt.mp fun hlt => hnot1 ⟨y, rfl, hlt⟩
    have hle : Values.vfValueHom ((F y).val 0 ^ q.den) ≤
        Values.vfValueHom ((G y).val 0 ^ q.num.natAbs) :=
      not_lt.mp fun hlt => hnot2 ⟨y, rfl, hlt⟩
    exact ⟨y, rfl, hG, hy₂eq ▸ hF, le_antisymm hle hge⟩
  · rintro ⟨y, rfl, hG, hF, heq⟩
    refine ⟨⟨⟨⟨y, rfl, hG⟩, ⟨y, rfl, hF⟩⟩, ?_⟩, ?_⟩
    · rintro ⟨y', hy', hlt⟩
      have he : y' = y := Subtype.ext hy'
      exact ne_of_lt (he ▸ hlt) heq
    · rintro ⟨y', hy', hlt⟩
      have he : y' = y := Subtype.ext hy'
      exact ne_of_lt (he ▸ hlt) heq.symm

/-- The set `E_q = {x ∈ A : G(x) F(x) ≠ 0, r v(F(x)) = p v(G(x))}`, for `q = p/r` in lowest terms. -/
def edgeSet (q : ℚ) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ y : A, y.val = x ∧ (G y).val 0 ≠ 0 ∧ (F y).val 0 ≠ 0 ∧
    Values.vfValueHom ((F y).val 0 ^ q.den) = Values.vfValueHom ((G y).val 0 ^ q.num.natAbs)}
  definable := edgeSet_definable A G F q

theorem edgeSet_subset (q : ℚ) : (edgeSet A G F q).carrier ⊆ A.carrier := by
  rintro _ ⟨y, rfl, _⟩
  exact y.property

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private abbrev cVFHom : ℂ →+* VFU :=
  ambientComplexFieldHom ambient.e

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_eq_iff (x y : VFU) :
    valU x = valU y ↔ Values.vfValueHom x = Values.vfValueHom y := by
  constructor
  · intro h
    exact le_antisymm ((valU_le_iff y x).mp h.ge) ((valU_le_iff x y).mp h.le)
  · intro h
    exact le_antisymm ((valU_le_iff x y).mpr h.ge) ((valU_le_iff y x).mpr h.le)

private theorem valU_lt_iff (x y : VFU) :
    valU x < valU y ↔ Values.vfValueHom y < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  exact not_congr (valU_le_iff y x)

private theorem valU_lt_one_iff (x : VFU) :
    valU x < 1 ↔ 1 < Values.vfValueHom x := by
  have h := valU_lt_iff x 1
  simpa only [map_one] using h

private theorem vfValueHom_ne_infinity {x : VFU} (hx : x ≠ 0) :
    Values.vfValueHom x ≠ Values.infinity := by
  intro hv
  exact hx ((CanonicalRV.encodedRv_zero_iff x).mp ((Values.vrv_eq_infinity_iff _).mp hv))

private theorem gammaVal_pow (γ : GammaU) (k : ℕ) : (γ ^ k).val = γ.val ^ k :=
  map_pow Values.gammaValHom γ k

private theorem cEval_eq_sum (Q : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval Q ab = ∑ m ∈ Q.support, cVF (Q.coeff m) * (ab 0 ^ m 0 * ab 1 ^ m 1) := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two]

private theorem compMap_monoPoly_apply (m : Fin 2 →₀ ℕ) (a : A) :
    (compMap (monoPoly m) G F a).val 0 = (G a).val 0 ^ m 0 * (F a).val 0 ^ m 1 :=
  compMap_monomial_apply A G F (m 0) (m 1) a

/-- **Equation (3.2).** Let `(A, G, F)` be a pair and `q` an edge slope of `P`, with base point
`(i, j) = faceBase P q` and edge polynomial `Q`. At a point `x` with `G(x) F(x) ≠ 0` and
`r v(F(x)) = p v(G(x))`, with `U = F^r/G^p`,
`v(h(x) − G(x)^i F(x)^j Q(U(x))) > v(G(x)^i F(x)^j)`. -/
theorem edge_expansion (hpair : IsPair A G F) {q : ℚ} (hq : q ∈ edgeSlopes P) (x : A)
    (hG : (G x).val 0 ≠ 0) (hF : (F x).val 0 ≠ 0)
    (hrel : Values.vfValueHom ((F x).val 0 ^ q.den) =
      Values.vfValueHom ((G x).val 0 ^ q.num.natAbs)) :
    Values.vfValueHom ((compMap (monoPoly (faceBase P q)) G F x).val 0) <
      Values.vfValueHom ((compMap P G F x).val 0 -
        (compMap (monoPoly (faceBase P q)) G F x).val 0 *
          Polynomial.eval₂ (ambientComplexFieldHom ambient.e) ((ratioMap A G F q x).val 0)
            (edgePoly P q)) := by
  set a : VFU := (G x).val 0
  set b : VFU := (F x).val 0
  set V : Fin 2 →₀ ℕ := faceBase P q
  have hmono : (compMap (monoPoly V) G F x).val 0 = a ^ V 0 * b ^ V 1 :=
    compMap_monoPoly_apply A G F V x
  have hratio : (ratioMap A G F q x).val 0 = b ^ q.den / a ^ q.num.natAbs := by
    change b ^ q.den * (a ^ q.num.natAbs)⁻¹ = b ^ q.den / a ^ q.num.natAbs
    exact (div_eq_mul_inv _ _).symm
  have hface : ∑ m ∈ newtonFace P q, cVF (P.coeff m) * (a ^ m 0 * b ^ m 1) =
      a ^ V 0 * b ^ V 1 * Polynomial.eval₂ cVFHom (b ^ q.den / a ^ q.num.natAbs) (edgePoly P q) :=
    sum_newtonFace_eq P cVFHom q a b hG
  have hdiff : (compMap P G F x).val 0 -
      (compMap (monoPoly V) G F x).val 0 *
        Polynomial.eval₂ cVFHom ((ratioMap A G F q x).val 0) (edgePoly P q) =
      ∑ m ∈ P.support \ newtonFace P q, cVF (P.coeff m) * (a ^ m 0 * b ^ m 1) := by
    rw [compMap_apply, cEval_eq_sum, hmono, hratio, ← hface]
    have hsplit : ∑ m ∈ P.support, cVF (P.coeff m) * (a ^ m 0 * b ^ m 1) =
        (∑ m ∈ P.support \ newtonFace P q, cVF (P.coeff m) * (a ^ m 0 * b ^ m 1)) +
          ∑ m ∈ newtonFace P q, cVF (P.coeff m) * (a ^ m 0 * b ^ m 1) :=
      (Finset.sum_sdiff (newtonFace_subset P q)).symm
    have hsum_eq : (∑ m ∈ P.support, cVF (P.coeff m) * ((![a, b] : Fin 2 → VFU) 0 ^ m 0 *
        (![a, b] : Fin 2 → VFU) 1 ^ m 1)) =
        ∑ m ∈ P.support, cVF (P.coeff m) * (a ^ m 0 * b ^ m 1) := rfl
    rw [hsum_eq, hsplit, add_sub_cancel_right]
  rw [hdiff, hmono, ← valU_lt_iff]
  have hμne : a ^ V 0 * b ^ V 1 ≠ 0 := mul_ne_zero (pow_ne_zero _ hG) (pow_ne_zero _ hF)
  have hμpos : 0 < valU (a ^ V 0 * b ^ V 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hμne)
  apply Valuation.map_sum_lt' valU hμpos
  intro m hm
  rw [Finset.mem_sdiff] at hm
  obtain ⟨hmS, hmNotF⟩ := hm
  rw [valU_lt_iff]
  have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hmS
  have hterm : Values.vfValueHom (cVF (P.coeff m) * (a ^ m 0 * b ^ m 1)) =
      Values.vfValueHom (a ^ m 0 * b ^ m 1) := by
    rw [map_mul, DiamondIntegral.Section8.Milnor.complex_value ambient (P.coeff m) hcoeff, one_mul]
  rw [hterm]
  let α : GammaU := ⟨Values.vfValueHom a, vfValueHom_ne_infinity hG⟩
  let β : GammaU := ⟨Values.vfValueHom b, vfValueHom_ne_infinity hF⟩
  have hα : (1 : GammaU) < α := hpair.1 x
  have hrelΓ : β ^ q.den = α ^ q.num.natAbs := by
    apply Subtype.ext
    rw [gammaVal_pow, gammaVal_pow, ← map_pow Values.vfValueHom, ← map_pow Values.vfValueHom]
    exact hrel
  have hdom : monoValue α β V < monoValue α β m :=
    ((dominant_edge P hq hα hrelΓ).2 m hmS).2 hmNotF
  have hval_mono : ∀ e : Fin 2 →₀ ℕ, (monoValue α β e).val = Values.vfValueHom (a ^ e 0 * b ^ e 1) := by
    intro e
    unfold monoValue
    rw [Values.gamma_val_mul, gammaVal_pow, gammaVal_pow, map_mul, map_pow, map_pow]
  change (monoValue α β V).val < (monoValue α β m).val at hdom
  rwa [hval_mono V, hval_mono m] at hdom

private theorem rvU_eq_iff_value_close (x y : VFU) (hy : y ≠ 0) :
    rvU x = rvU y ↔ Values.vfValueHom y < Values.vfValueHom (x - y) := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ _
  rw [Subtype.ext_iff]
  change (iRv x.val = iRv y.val) ↔ _
  rw [CanonicalRV.encoded_eq_iff_close x.property y.property (fun h => hy (Subtype.ext h))]
  change (¬ VFValued.predV y (x - y)) ↔ _
  rw [Values.vf_pred_iff_gamma_le, not_le]

private theorem rvU_eq_cVF_iff {c : ℂ} (hc : c ≠ 0) (x : VFU) :
    rvU x = rvU (cVF c) ↔ 1 < Values.vfValueHom (x - cVF c) := by
  have hc0 : cVF c ≠ 0 := (map_ne_zero cVFHom).mpr hc
  rw [rvU_eq_iff_value_close x (cVF c) hc0,
    DiamondIntegral.Section8.Milnor.complex_value ambient c hc]

private theorem cVF_eq_of_rvU_eq {c₁ c₂ : ℂ} (hc₂ : c₂ ≠ 0)
    (h : rvU (cVF c₁) = rvU (cVF c₂)) : c₁ = c₂ := by
  by_contra hne
  have hlt : 1 < Values.vfValueHom (cVF c₁ - cVF c₂) := (rvU_eq_cVF_iff hc₂ (cVF c₁)).mp h
  have hsub : cVF c₁ - cVF c₂ = cVF (c₁ - c₂) := (map_sub cVFHom c₁ c₂).symm
  rw [hsub, DiamondIntegral.Section8.Milnor.complex_value ambient (c₁ - c₂) (sub_ne_zero.mpr hne)] at hlt
  exact lt_irrefl 1 hlt

private theorem valU_eval₂_eq_one_of_not_root
    (Q : Polynomial ℂ) (hQ : Q ≠ 0) (y : VFU) (hvy : valU y = 1)
    (hnot : ∀ c ∈ Q.roots, rvU y ≠ rvU (cVF c)) :
    valU (Polynomial.eval₂ cVFHom y Q) = 1 := by
  let cO : ℂ →+* valU.valuationSubring :=
    cVFHom.codRestrict valU.valuationSubring complex_mem_valuationSubring
  let yO : valU.valuationSubring := ⟨y, (Valuation.mem_valuationSubring_iff valU y).mpr hvy.le⟩
  let zO : valU.valuationSubring := Polynomial.eval₂ cO yO Q
  have hzO_val : (zO : VFU) = Polynomial.eval₂ cVFHom y Q := by
    change valU.valuationSubring.subtype (Polynomial.eval₂ cO yO Q) = Polynomial.eval₂ cVFHom y Q
    rw [Polynomial.hom_eval₂]
    rfl
  rw [← hzO_val]
  by_contra hne1
  have hres0 : IsLocalRing.residue valU.valuationSubring zO = 0 := by
    by_contra hres_ne
    exact hne1 ((CanonicalResidue.residue_nonzero_iff valU zO).mp hres_ne)
  have heval0 : (Q.map cRes).IsRoot (IsLocalRing.residue valU.valuationSubring yO) := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map]
    change Polynomial.eval₂ ((IsLocalRing.residue valU.valuationSubring).comp cO)
      (IsLocalRing.residue valU.valuationSubring yO) Q = 0
    rw [← Polynomial.hom_eval₂]
    exact hres0
  have hmem : IsLocalRing.residue valU.valuationSubring yO ∈ (Q.map cRes).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hQ)).mpr heval0
  rw [(IsAlgClosed.splits Q).roots_map cRes, Multiset.mem_map] at hmem
  obtain ⟨c, hc_root, hcy⟩ := hmem
  apply hnot c hc_root
  have htoRV := congrArg SpecialTransformations.Section4.ResiduePurity.residueRV hcy
  rw [residueRV_cRes c] at htoRV
  have hy_rv : SpecialTransformations.Section4.ResiduePurity.residueRV
      (IsLocalRing.residue valU.valuationSubring yO) = rvU y := by
    change CanonicalResidue.toRV valU Values.presentation_compatible
      (IsLocalRing.residue valU.valuationSubring yO) = CanonicalRV.encodedRv y
    rw [CanonicalResidue.toRV_residue, CanonicalResidue.reduction]
    simp only [yO, hvy, ↓reduceIte]
  exact hy_rv.symm.trans htoRV.symm

private theorem valU_eval₂_lt_one_of_root
    (Q : Polynomial ℂ) (y : VFU) (hvy : valU y = 1)
    {c : ℂ} (hc : c ∈ Q.roots) (hc0 : c ≠ 0) (hyc : rvU y = rvU (cVF c)) :
    valU (Polynomial.eval₂ cVFHom y Q) < 1 := by
  let cO : ℂ →+* valU.valuationSubring :=
    cVFHom.codRestrict valU.valuationSubring complex_mem_valuationSubring
  let yO : valU.valuationSubring := ⟨y, (Valuation.mem_valuationSubring_iff valU y).mpr hvy.le⟩
  let zO : valU.valuationSubring := Polynomial.eval₂ cO yO Q
  have hzO_val : (zO : VFU) = Polynomial.eval₂ cVFHom y Q := by
    change valU.valuationSubring.subtype (Polynomial.eval₂ cO yO Q) = Polynomial.eval₂ cVFHom y Q
    rw [Polynomial.hom_eval₂]
    rfl
  rw [← hzO_val]
  have hsub_lt : valU (y - cVF c) < 1 :=
    (valU_lt_one_iff _).mpr ((rvU_eq_cVF_iff hc0 y).mp hyc)
  have hres_sub : IsLocalRing.residue valU.valuationSubring (yO - cO c) = 0 := by
    by_contra hne
    exact hsub_lt.ne ((CanonicalResidue.residue_nonzero_iff valU (yO - cO c)).mp hne)
  have hres_y : IsLocalRing.residue valU.valuationSubring yO = cRes c :=
    sub_eq_zero.mp ((map_sub (IsLocalRing.residue valU.valuationSubring) yO (cO c)).symm.trans hres_sub)
  have hres0 : IsLocalRing.residue valU.valuationSubring zO = 0 := by
    dsimp only [zO]
    rw [Polynomial.hom_eval₂, hres_y]
    change Polynomial.eval₂ cRes (cRes c) Q = 0
    have hhom := Polynomial.hom_eval₂ Q (RingHom.id ℂ) cRes c
    have hroot : Q.eval c = 0 := Polynomial.isRoot_of_mem_roots hc
    change cRes (Q.eval c) = Polynomial.eval₂ cRes (cRes c) Q at hhom
    rw [← hhom, hroot, map_zero]
  have hz_ne1 : valU (zO : VFU) ≠ 1 :=
    fun h1 => ((CanonicalResidue.residue_nonzero_iff valU zO).mpr h1) hres0
  exact lt_of_le_of_ne ((Valuation.mem_valuationSubring_iff valU _).mp zO.property) hz_ne1

private theorem ratVal_one_val : (ratVal 1).val = Values.vfValueHom tElem := by
  rw [ratVal_one]
  exact DiamondIntegral.Section8.PuiseuxValues.uniformizerValue_val ambient

private theorem mem_milnorSlice_restrict
    {D B : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap B (GammaGroundDefSet.univ ambient.hc S_base (rawVFSpace (M := 𝕌) 1)))
    (hDB : D.carrier ⊆ B.carrier) (a : B) :
    a.val ∈ (milnorSlice D (h.restrict hDB)).carrier ↔
      a.val ∈ D.carrier ∧ rvU ((h a).val 0) = rvU tElem := by
  constructor
  · rintro ⟨d, hda, hrv⟩
    have he : (⟨d.val, hDB d.property⟩ : B) = a := Subtype.ext hda
    change rvU ((h ⟨d.val, hDB d.property⟩).val 0) = rvU tElem at hrv
    exact ⟨hda ▸ d.property, he ▸ hrv⟩
  · rintro ⟨ha, hrv⟩
    exact ⟨⟨a.val, ha⟩, rfl, hrv⟩

private theorem mem_edgeSet_iff (q : ℚ) (a : A) :
    a.val ∈ (edgeSet A G F q).carrier ↔
      (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        Values.vfValueHom ((F a).val 0 ^ q.den) = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) := by
  constructor
  · rintro ⟨y, hy, hG, hF, hrel⟩
    have he : y = a := Subtype.ext hy
    exact ⟨he ▸ hG, he ▸ hF, he ▸ hrel⟩
  · rintro ⟨hG, hF, hrel⟩
    exact ⟨a, rfl, hG, hF, hrel⟩

private theorem mem_edgeSlice_iff (q : ℚ) (V : Fin 2 →₀ ℕ) (a : A) :
    a.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (edgeSliceSet q V) (isRationalPolyhedralSet_edgeSliceSet q V)).carrier ↔
      (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        Values.vfValueHom ((F a).val 0 ^ q.den) = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) ∧
        Values.vfValueHom ((compMap (monoPoly V) G F a).val 0) = Values.vfValueHom tElem := by
  constructor
  · rintro ⟨b, hba, t, ⟨ht_rel, ht_val⟩, hcoord⟩
    have hb : (⟨b.val, b.property⟩ : A) = a := Subtype.ext hba
    have h0 : (t 0).val = Values.vfValueHom ((G a).val 0) := by
      have h := hcoord 0
      change (t 0).val = Values.vfValueHom ((G ⟨b.val, b.property⟩).val 0) at h
      exact hb ▸ h
    have h1 : (t 1).val = Values.vfValueHom ((F a).val 0) := by
      have h := hcoord 1
      change (t 1).val = Values.vfValueHom ((F ⟨b.val, b.property⟩).val 0) at h
      exact hb ▸ h
    have hG : (G a).val 0 ≠ 0 := by
      intro h0'
      apply (t 0).property
      rw [h0, h0', map_zero, ← Values.infinity_eq_zero]
    have hF : (F a).val 0 ≠ 0 := by
      intro h1'
      apply (t 1).property
      rw [h1, h1', map_zero, ← Values.infinity_eq_zero]
    refine ⟨hG, hF, ?_, ?_⟩
    · calc Values.vfValueHom ((F a).val 0 ^ q.den)
          = Values.vfValueHom ((F a).val 0) ^ q.den := map_pow Values.vfValueHom _ _
        _ = (t 1).val ^ q.den := by rw [← h1]
        _ = (t 1 ^ q.den).val := (gammaVal_pow (t 1) q.den).symm
        _ = (t 0 ^ q.num.natAbs).val := congrArg Subtype.val ht_rel
        _ = (t 0).val ^ q.num.natAbs := gammaVal_pow (t 0) q.num.natAbs
        _ = Values.vfValueHom ((G a).val 0) ^ q.num.natAbs := by rw [h0]
        _ = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) := (map_pow Values.vfValueHom _ _).symm
    · rw [compMap_monoPoly_apply A G F V a, map_mul, map_pow, map_pow, ← h0, ← h1,
        ← gammaVal_pow, ← gammaVal_pow, ← Values.gamma_val_mul, ht_val, ratVal_one_val]
  · rintro ⟨hG, hF, hrel, hval⟩
    let α : GammaU := ⟨Values.vfValueHom ((G a).val 0), vfValueHom_ne_infinity hG⟩
    let β : GammaU := ⟨Values.vfValueHom ((F a).val 0), vfValueHom_ne_infinity hF⟩
    refine ⟨⟨a.val, a.property⟩, rfl, ![α, β], ⟨?_, ?_⟩, fun i => ?_⟩
    · apply Subtype.ext
      change (β ^ q.den).val = (α ^ q.num.natAbs).val
      rw [gammaVal_pow, gammaVal_pow, ← map_pow Values.vfValueHom, ← map_pow Values.vfValueHom]
      exact hrel
    · apply Subtype.ext
      change (α ^ V 0 * β ^ V 1).val = (ratVal 1).val
      rw [Values.gamma_val_mul, gammaVal_pow, gammaVal_pow, ← map_pow Values.vfValueHom,
        ← map_pow Values.vfValueHom, ← map_mul Values.vfValueHom,
        ← compMap_monoPoly_apply A G F V a, hval, ratVal_one_val]
    · fin_cases i <;> rfl

private theorem mem_contactSet_rv_iff (q : ℚ) {c : ℂ} (hc : c ≠ 0) (a : A) :
    a.val ∈ (contactSet A G F q c).carrier ↔
      (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        rvU ((ratioMap A G F q a).val 0) = rvU (cVF c) := by
  rw [mem_contactSet_iff A G F q hc a, ← rvU_eq_cVF_iff hc]

private theorem valU_ratio_eq_one (q : ℚ) (a : A)
    (hG : (G a).val 0 ≠ 0)
    (hrel : Values.vfValueHom ((F a).val 0 ^ q.den) =
      Values.vfValueHom ((G a).val 0 ^ q.num.natAbs)) :
    valU ((ratioMap A G F q a).val 0) = 1 := by
  change valU ((F a).val 0 ^ q.den * ((G a).val 0 ^ q.num.natAbs)⁻¹) = 1
  rw [← div_eq_mul_inv, map_div₀, (valU_eq_iff _ _).mpr hrel]
  exact div_self ((Valuation.ne_zero_iff valU).mpr (pow_ne_zero _ hG))

/-- **Step 2 of the proof of Theorem 3.2, the edge part.** Let `(A, G, F)` be a pair and `q` an edge
slope of `P`. The part of the Milnor fiber of `h = P(G, F)` in `E_q` has the volume
`Ψ̇_q + ∑_c C_q(c)`, the sum over the distinct roots `c` of the edge polynomial: the points where the
residue of `U` is not a root lie in the slice `Σ_q`, and those where it is the root `c` form the
contact set of `c`. -/
theorem milnorOnSub_edgeSet (hpair : IsPair A G F) {q : ℚ} (hq : q ∈ edgeSlopes P) :
    milnorOnSub A (compMap P G F) (edgeSet A G F q) (edgeSet_subset A G F q) =
      edgePsiDot A G F P q +
        ∑ c ∈ (edgePoly P q).roots.toFinset, edgeContactClass A G F P q c := by
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
  have hQ : edgePoly P q ≠ 0 := edgePoly_ne_zero P hP q
  let hS := vfMapToS (mapCToS0 (compMap P G F))
  let hSliceSub := valueRestrictTuple_subset (setCToS0 A) (mapCToS0 (pairMap G F))
    (edgeSliceSet q (faceBase P q)) (isRationalPolyhedralSet_edgeSliceSet q (faceBase P q))
  let M_E := milnorSlice (mixedToS (setCToS0 (edgeSet A G F q)))
    (hS.restrict (edgeSet_subset A G F q))
  let M_slice := milnorSlice (mixedToS (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
    (edgeSliceSet q (faceBase P q)) (isRationalPolyhedralSet_edgeSliceSet q (faceBase P q))))
    (hS.restrict hSliceSub)
  let M_c (c : ℂ) := milnorSlice (mixedToS (setCToS0 (contactSet A G F q c)))
    (hS.restrict (contactSet_subset A G F q c))
  have hM_E (a : A) : a.val ∈ M_E.carrier ↔
      (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        Values.vfValueHom ((F a).val 0 ^ q.den) = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) ∧
        rvU ((compMap P G F a).val 0) = rvU tElem := by
    let aS : mixedToS (setCToS0 A) := ⟨a.val, a.property⟩
    change aS.val ∈ M_E.carrier ↔ _
    rw [mem_milnorSlice_restrict hS (edgeSet_subset A G F q) aS]
    change (a.val ∈ (edgeSet A G F q).carrier ∧ rvU ((compMap P G F a).val 0) = rvU tElem) ↔ _
    rw [mem_edgeSet_iff A G F q a]
    tauto
  have hM_slice (a : A) : a.val ∈ M_slice.carrier ↔
      (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        Values.vfValueHom ((F a).val 0 ^ q.den) = Values.vfValueHom ((G a).val 0 ^ q.num.natAbs) ∧
        Values.vfValueHom ((compMap (monoPoly (faceBase P q)) G F a).val 0) = Values.vfValueHom tElem ∧
        rvU ((compMap P G F a).val 0) = rvU tElem := by
    let aS : mixedToS (setCToS0 A) := ⟨a.val, a.property⟩
    change aS.val ∈ M_slice.carrier ↔ _
    rw [mem_milnorSlice_restrict hS hSliceSub aS]
    change (a.val ∈ (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F))
      (edgeSliceSet q (faceBase P q))
      (isRationalPolyhedralSet_edgeSliceSet q (faceBase P q))).carrier ∧
      rvU ((compMap P G F a).val 0) = rvU tElem) ↔ _
    rw [mem_edgeSlice_iff A G F q (faceBase P q) a]
    tauto
  have hM_c {c : ℂ} (hc : c ≠ 0) (a : A) : a.val ∈ (M_c c).carrier ↔
      (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        rvU ((ratioMap A G F q a).val 0) = rvU (cVF c) ∧
        rvU ((compMap P G F a).val 0) = rvU tElem := by
    let aS : mixedToS (setCToS0 A) := ⟨a.val, a.property⟩
    change aS.val ∈ (M_c c).carrier ↔ _
    rw [mem_milnorSlice_restrict hS (contactSet_subset A G F q c) aS]
    change (a.val ∈ (contactSet A G F q c).carrier ∧ rvU ((compMap P G F a).val 0) = rvU tElem) ↔ _
    rw [mem_contactSet_rv_iff A G F q hc a]
    tauto
  have hsub_A_E : M_E.carrier ⊆ A.carrier := by
    rintro _ ⟨d, rfl, _⟩
    exact edgeSet_subset A G F q d.property
  have hsub_A_slice : M_slice.carrier ⊆ A.carrier := by
    rintro _ ⟨d, rfl, _⟩
    exact hSliceSub d.property
  have hsub_A_c (c : ℂ) : (M_c c).carrier ⊆ A.carrier := by
    rintro _ ⟨d, rfl, _⟩
    exact contactSet_subset A G F q c d.property
  have hsub_slice : M_slice.carrier ⊆ M_E.carrier := by
    intro x hx
    let a : A := ⟨x, hsub_A_slice hx⟩
    obtain ⟨hG, hF, hrel, _, hrv⟩ := (hM_slice a).mp hx
    exact (hM_E a).mpr ⟨hG, hF, hrel, hrv⟩
  have hsub_c {c : ℂ} (hc : c ∈ (edgePoly P q).roots) : (M_c c).carrier ⊆ M_E.carrier := by
    intro x hx
    let a : A := ⟨x, hsub_A_c c hx⟩
    have hc0 : c ≠ 0 := edgePoly_root_ne_zero P q hc
    obtain ⟨hG, hF, hrv_u, hrv_h⟩ := (hM_c hc0 a).mp hx
    have hrel := radialDomain_value_eq A G F q hc0 a ⟨a, rfl, hG, hF, hrv_u⟩
    exact (hM_E a).mpr ⟨hG, hF, hrel, hrv_h⟩
  have hdisj_slice_c {c : ℂ} (hc : c ∈ (edgePoly P q).roots) :
      Disjoint M_slice.carrier (M_c c).carrier := by
    rw [Set.disjoint_left]
    intro x hxS hxc
    let a : A := ⟨x, hsub_A_slice hxS⟩
    have hc0 : c ≠ 0 := edgePoly_root_ne_zero P q hc
    obtain ⟨hG, hF, hrel, hval_μ, hrv_h⟩ := (hM_slice a).mp hxS
    obtain ⟨_, _, hrv_u, _⟩ := (hM_c hc0 a).mp hxc
    set μ : VFU := (compMap (monoPoly (faceBase P q)) G F a).val 0
    set u : VFU := (ratioMap A G F q a).val 0
    set hval : VFU := (compMap P G F a).val 0
    have hvu : valU u = 1 := valU_ratio_eq_one A G F q a hG hrel
    have hQ_lt : valU (Polynomial.eval₂ cVFHom u (edgePoly P q)) < 1 :=
      valU_eval₂_lt_one_of_root (edgePoly P q) u hvu hc hc0 hrv_u
    have hμ_ne : μ ≠ 0 := by
      dsimp only [μ]
      rw [compMap_monoPoly_apply A G F]
      exact mul_ne_zero (pow_ne_zero _ hG) (pow_ne_zero _ hF)
    have hμ_pos : 0 < valU μ := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hμ_ne)
    have hface_lt : valU (μ * Polynomial.eval₂ cVFHom u (edgePoly P q)) < valU μ := by
      rw [map_mul]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hQ_lt hμ_pos
    have htail_lt : valU (hval - μ * Polynomial.eval₂ cVFHom u (edgePoly P q)) < valU μ :=
      (valU_lt_iff _ _).mpr (edge_expansion A G F P hpair hq a hG hF hrel)
    have hh_lt : valU hval < valU μ := by
      have hdecomp : hval = μ * Polynomial.eval₂ cVFHom u (edgePoly P q) +
          (hval - μ * Polynomial.eval₂ cVFHom u (edgePoly P q)) := by ring
      rw [hdecomp]
      exact Valuation.map_add_lt valU hface_lt htail_lt
    have hv_h : Values.vfValueHom hval = Values.vfValueHom tElem := congrArg Values.vrv hrv_h
    have heq_valU : valU hval = valU μ := (valU_eq_iff _ _).mpr (hv_h.trans hval_μ.symm)
    exact hh_lt.ne heq_valU
  have hdisj_c {c₁ c₂ : ℂ} (hc₁ : c₁ ∈ (edgePoly P q).roots) (hc₂ : c₂ ∈ (edgePoly P q).roots)
      (hne : c₁ ≠ c₂) : Disjoint (M_c c₁).carrier (M_c c₂).carrier := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    let a : A := ⟨x, hsub_A_c c₁ hx1⟩
    obtain ⟨_, _, hrv1, _⟩ := (hM_c (edgePoly_root_ne_zero P q hc₁) a).mp hx1
    obtain ⟨_, _, hrv2, _⟩ := (hM_c (edgePoly_root_ne_zero P q hc₂) a).mp hx2
    exact hne (cVF_eq_of_rvU_eq (edgePoly_root_ne_zero P q hc₂) (hrv1.symm.trans hrv2))
  let R : Finset ℂ := (edgePoly P q).roots.toFinset
  let e : Fin (Fintype.card R) ≃ R := (Fintype.equivFin R).symm
  let pieces : Fin (Fintype.card R + 1) →
      GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0) :=
    Fin.cons M_slice (fun i => M_c (e i).val)
  have hd : ∀ i j, i ≠ j → Disjoint (pieces i).carrier (pieces j).carrier := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro hij
        exact (hij rfl).elim
      · intro _
        simpa only [pieces, Fin.cons_zero, Fin.cons_succ] using
          hdisj_slice_c (Multiset.mem_toFinset.mp (e j').property)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        simpa only [pieces, Fin.cons_zero, Fin.cons_succ] using
          (hdisj_slice_c (Multiset.mem_toFinset.mp (e i').property)).symm
      · intro hij
        have hne_idx : i' ≠ j' := fun h => hij (congrArg Fin.succ h)
        have hne_c : (e i').val ≠ (e j').val :=
          fun h => hne_idx (e.injective (Subtype.ext h))
        simpa only [pieces, Fin.cons_succ] using
          hdisj_c (Multiset.mem_toFinset.mp (e i').property)
            (Multiset.mem_toFinset.mp (e j').property) hne_c
  have hc_part : ∀ x, x ∈ (vfSetObject M_E).domain.carrier ↔ ∃ i, x ∈ (pieces i).carrier := by
    intro x
    change x ∈ M_E.carrier ↔ _
    rw [Fin.exists_fin_succ]
    simp only [pieces, Fin.cons_zero, Fin.cons_succ]
    constructor
    · intro hx
      let a : A := ⟨x, hsub_A_E hx⟩
      obtain ⟨hG, hF, hrel, hrv_h⟩ := (hM_E a).mp hx
      set u : VFU := (ratioMap A G F q a).val 0
      by_cases hroot : ∃ c ∈ (edgePoly P q).roots, rvU u = rvU (cVF c)
      · obtain ⟨c, hc, hrv_u⟩ := hroot
        right
        let cR : R := ⟨c, Multiset.mem_toFinset.mpr hc⟩
        refine ⟨e.symm cR, ?_⟩
        rw [Equiv.apply_symm_apply]
        exact (hM_c (edgePoly_root_ne_zero P q hc) a).mpr ⟨hG, hF, hrv_u, hrv_h⟩
      · left
        push Not at hroot
        set μ : VFU := (compMap (monoPoly (faceBase P q)) G F a).val 0
        set hval : VFU := (compMap P G F a).val 0
        have hvu : valU u = 1 := valU_ratio_eq_one A G F q a hG hrel
        have hQ1 : valU (Polynomial.eval₂ cVFHom u (edgePoly P q)) = 1 :=
          valU_eval₂_eq_one_of_not_root (edgePoly P q) hQ u hvu hroot
        have hface_val : valU (μ * Polynomial.eval₂ cVFHom u (edgePoly P q)) = valU μ := by
          rw [map_mul, hQ1, mul_one]
        have htail_lt : valU (hval - μ * Polynomial.eval₂ cVFHom u (edgePoly P q)) < valU μ :=
          (valU_lt_iff _ _).mpr (edge_expansion A G F P hpair hq a hG hF hrel)
        have hh_valU : valU hval = valU μ := by
          have hdecomp : hval = μ * Polynomial.eval₂ cVFHom u (edgePoly P q) +
              (hval - μ * Polynomial.eval₂ cVFHom u (edgePoly P q)) := by ring
          rw [hdecomp]
          exact (Valuation.map_add_eq_of_lt_left valU (hface_val.symm ▸ htail_lt)).trans hface_val
        have hval_h : Values.vfValueHom hval = Values.vfValueHom tElem := congrArg Values.vrv hrv_h
        have hval_μ : Values.vfValueHom μ = Values.vfValueHom tElem :=
          ((valU_eq_iff hval μ).mp hh_valU).symm.trans hval_h
        exact (hM_slice a).mpr ⟨hG, hF, hrel, hval_μ, hrv_h⟩
    · rintro (hxS | ⟨i, hxc⟩)
      · exact hsub_slice hxS
      · exact hsub_c (Multiset.mem_toFinset.mp (e i).property) hxc
  change Vol (DiamondIntegral.Section5.nativeVFClass (vfSetObject M_E)) = _
  rw [DiamondIntegral.Section5.nativeVFClass_finite_partition (vfSetObject M_E) pieces hd hc_part,
    map_sum, Fin.sum_univ_succ]
  simp only [pieces, Fin.cons_zero, Fin.cons_succ]
  congr 1
  change ∑ i : Fin (Fintype.card R), edgeContactClass A G F P q (e i).val = _
  rw [Fintype.sum_equiv e _ (fun c : R => edgeContactClass A G F P q c.val) (fun _ => rfl)]
  exact Finset.sum_coe_sort R (fun c => edgeContactClass A G F P q c)

end NewtonTree.Section3
