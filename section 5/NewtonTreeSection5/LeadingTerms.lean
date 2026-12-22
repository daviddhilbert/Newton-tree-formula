import NewtonTreeSection4

/-! # Section 5: leading terms on `Ω_{q,c}` at a non-root of the edge polynomial

Step 1 of the proof of Theorem 5.2 (b) (and Step 1 of (a)): for a nonzero `R`, a slope `q = p/r > 0`
and `c ∈ ℂ^×` with `Q_R(c) ≠ 0`, at points `(a, b)` whose leading terms lie in `Ω_{q,c}`,
`rv(R(a, b)) = Q_R(c) rv(a)^{i_R} rv(b)^{j_R}` (`edge_rv_nonroot`); in particular `R(a, b) ≠ 0`. At a
root of `Q_R` the corresponding estimate is Section 3's `edge_value_gt`, which needs `q` to be an edge
slope: a positive slope at which `Q_R` has a root is one (`mem_edgeSlopes_of_isRoot`). -/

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
open NewtonTree.Section2 NewtonTree.Section3

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private abbrev cVFHom : ℂ →+* VFU := ambientComplexFieldHom ambient.e

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_cVF_eq_one {c : ℂ} (hc : c ≠ 0) : valU (cVF c) = 1 := by
  apply le_antisymm
  · exact (Valuation.mem_valuationSubring_iff valU _).mp (complex_mem_valuationSubring c)
  · have h := (valU_le_iff 1 (cVF c)).mpr
      (by rw [map_one, DiamondIntegral.Section8.Milnor.complex_value ambient c hc])
    simpa only [map_one] using h

private theorem rvU_eq_iff_valU_sub_lt (x y : VFU) (hy : y ≠ 0) :
    rvU x = rvU y ↔ valU (x - y) < valU y := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ _
  rw [Subtype.ext_iff]
  change (iRv x.val = iRv y.val) ↔ _
  rw [CanonicalRV.encoded_eq_iff_close x.property y.property (fun h => hy (Subtype.ext h))]
  change (¬ VFValued.predV y (x - y)) ↔ _
  rw [Values.presentation_compatible, not_le]

private theorem omegaSet_data {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) {a b : VFU}
    (hab : ![rvU a, rvU b] ∈ omegaSet q c) :
    a ≠ 0 ∧ b ≠ 0 ∧ 0 < valU a ∧ valU a < 1 ∧
      valU b ^ q.den = valU a ^ q.num.natAbs ∧
      valU (b ^ q.den / a ^ q.num.natAbs - cVF c) < 1 ∧
      valU (b ^ q.den / a ^ q.num.natAbs) = 1 := by
  have ha : a ≠ 0 := (RVOperations.rv_ne_zero a).mp (hab.1 0).1
  have hb : b ≠ 0 := (RVOperations.rv_ne_zero b).mp (hab.1 1).1
  have hva0 : 0 < valU a := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr ha)
  have hvb1 : valU b < 1 := by
    rw [← map_one valU, lt_iff_not_ge, valU_le_iff, map_one, not_le]
    exact (hab.1 1).2
  set u : VFU := b ^ q.den / a ^ q.num.natAbs
  have hcV : cVF c ≠ 0 := (map_ne_zero cVFHom).mpr hc
  have hru : rvU u = rvU (cVF c) := by
    let rv := RVOperations.rvHom (M := 𝕌)
    have haRV : rv a ≠ 0 := (RVOperations.rv_ne_zero a).mpr ha
    change rv (b ^ q.den / a ^ q.num.natAbs) = rv (cVF c)
    rw [map_div₀, map_pow, map_pow, div_eq_iff (pow_ne_zero _ haRV)]
    exact hab.2
  have hsub : valU (u - cVF c) < 1 := by
    simpa only [valU_cVF_eq_one hc] using (rvU_eq_iff_valU_sub_lt u (cVF c) hcV).mp hru
  have hvu : valU u = 1 := by
    calc
      valU u = valU (cVF c + (u - cVF c)) := by rw [add_sub_cancel]
      _ = valU (cVF c) := Valuation.map_add_eq_of_lt_left valU (by rwa [valU_cVF_eq_one hc])
      _ = 1 := valU_cVF_eq_one hc
  have hrel : valU b ^ q.den = valU a ^ q.num.natAbs := by
    have hdiv : valU b ^ q.den / valU a ^ q.num.natAbs = 1 := by
      simpa only [u, map_div₀, map_pow] using hvu
    rwa [div_eq_iff (pow_ne_zero _ hva0.ne'), one_mul] at hdiv
  have hp : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq).ne'
  have hva1 : valU a < 1 := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le hp).mp
    rw [one_pow, ← hrel]
    exact pow_lt_one₀ zero_le hvb1 q.den_nz
  exact ⟨ha, hb, hva0, hva1, hrel, hsub, hvu⟩

private theorem edge_monomial_pow {q : ℚ} {α β : Values.presentationType (M := 𝕌)}
    (hrel : β ^ q.den = α ^ q.num.natAbs) (m : Fin 2 →₀ ℕ) :
    (α ^ m 0 * β ^ m 1) ^ q.den = α ^ slopeWeight q m := by
  calc
    (α ^ m 0 * β ^ m 1) ^ q.den = (α ^ m 0) ^ q.den * (β ^ m 1) ^ q.den := mul_pow _ _ _
    _ = α ^ (q.den * m 0) * (β ^ q.den) ^ m 1 := by
      rw [← pow_mul, mul_comm (m 0), pow_right_comm]
    _ = α ^ (q.den * m 0) * (α ^ q.num.natAbs) ^ m 1 := by rw [hrel]
    _ = α ^ (q.den * m 0 + q.num.natAbs * m 1) := by rw [← pow_mul, ← pow_add]

private theorem edge_monomial_valU_lt {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0)
    {q : ℚ} {a b : VFU} (hva0 : 0 < valU a) (hva1 : valU a < 1)
    (hrel : valU b ^ q.den = valU a ^ q.num.natAbs)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ R.support) (hnot : m ∉ newtonFace R q) :
    valU (a ^ m 0 * b ^ m 1) < valU (a ^ faceBase R q 0 * b ^ faceBase R q 1) := by
  simp only [map_mul, map_pow]
  rw [← pow_lt_pow_iff_left₀ zero_le zero_le q.den_nz,
    edge_monomial_pow hrel, edge_monomial_pow hrel,
    pow_lt_pow_iff_right_of_lt_one₀ hva0 hva1]
  have hbase {m' : Fin 2 →₀ ℕ} (hm' : m' ∈ R.support) :
      slopeWeight q (faceBase R q) ≤ slopeWeight q m' :=
    slopeWeight_le_of_mem_newtonFace R (faceBase_mem R hR q) hm'
  refine lt_of_le_of_ne (hbase hm) ?_
  intro heq
  apply hnot
  exact Finset.mem_filter.mpr ⟨hm, fun m' hm' => heq ▸ hbase hm'⟩

private theorem cEval_eq_sum (R : MvPolynomial (Fin 2) ℂ) (a b : VFU) :
    cEval R ![a, b] = ∑ m ∈ R.support, cVF (R.coeff m) * (a ^ m 0 * b ^ m 1) := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- A polynomial with complex coefficients preserves equality of residues on the valuation ring. -/
private theorem valU_eval₂_sub_lt_one (Q : Polynomial ℂ) {u : VFU} {c : ℂ}
    (hu : valU u ≤ 1) (hsub : valU (u - cVF c) < 1) :
    valU (Polynomial.eval₂ cVFHom u Q - cVF (Q.eval c)) < 1 := by
  let A := valU.valuationSubring
  let ρ := IsLocalRing.residue A
  let i : ℂ →+* A := cVFHom.codRestrict A complex_mem_valuationSubring
  let uA : A := ⟨u, (Valuation.mem_valuationSubring_iff valU u).mpr hu⟩
  have hρu : ρ uA = ρ (i c) := by
    have hmem : uA - i c ∈ IsLocalRing.maximalIdeal A :=
      (Valuation.mem_maximalIdeal_iff VFU valU).mpr hsub
    have hzero : ρ (uA - i c) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    simpa only [map_sub, sub_eq_zero] using hzero
  let z : A := Polynomial.eval₂ i uA Q - i (Q.eval c)
  have hz : (z : VFU) = Polynomial.eval₂ cVFHom u Q - cVF (Q.eval c) := by
    change A.subtype (Polynomial.eval₂ i uA Q - i (Q.eval c)) = _
    rw [map_sub, Polynomial.hom_eval₂]
    rfl
  rw [← hz]
  apply (Valuation.mem_maximalIdeal_iff VFU valU).mp
  apply (IsLocalRing.residue_eq_zero_iff z).mp
  change ρ (Polynomial.eval₂ i uA Q - i (Q.eval c)) = 0
  rw [map_sub, Polynomial.hom_eval₂, hρu]
  change Polynomial.eval₂ (ρ.comp i) ((ρ.comp i) c) Q - (ρ.comp i) (Q.eval c) = 0
  rw [Polynomial.eval₂_hom, sub_self]

/-- **The leading term at a non-root (Step 1 of the proof of Theorem 5.2).** Let `R ≠ 0`, `q > 0` and
`c ∈ ℂ^×` with `Q_R(c) ≠ 0`, where `Q_R = edgePoly R q` and `(i_R, j_R) = faceBase R q`. If
`(rv(a), rv(b)) ∈ Ω_{q,c}`, then `rv(R(a, b)) = rv(Q_R(c)) rv(a^{i_R} b^{j_R})`. -/
theorem edge_rv_nonroot {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) {q : ℚ} (hq : 0 < q) {c : ℂ}
    (hc : c ≠ 0) (hQ : (edgePoly R q).eval c ≠ 0) {a b : VFU}
    (hab : ![rvU a, rvU b] ∈ omegaSet q c) :
    rvU (cEval R ![a, b]) =
      rvU (cVF ((edgePoly R q).eval c)) * rvU (a ^ faceBase R q 0 * b ^ faceBase R q 1) := by
  obtain ⟨ha, hb, hva0, hva1, hrel, hsub, hvu⟩ := omegaSet_data hq hc hab
  let B : VFU := a ^ faceBase R q 0 * b ^ faceBase R q 1
  let u : VFU := b ^ q.den / a ^ q.num.natAbs
  let Q := edgePoly R q
  let d := cVF (Q.eval c)
  have hB : B ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  have hvB : 0 < valU B := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hB)
  have hd : d ≠ 0 := (map_ne_zero cVFHom).mpr hQ
  let term (m : Fin 2 →₀ ℕ) := cVF (R.coeff m) * (a ^ m 0 * b ^ m 1)
  have hsplit : cEval R ![a, b] - B * d =
      B * (Polynomial.eval₂ cVFHom u Q - d) + ∑ m ∈ R.support \ newtonFace R q, term m := by
    have hface : ∑ m ∈ newtonFace R q, term m = B * Polynomial.eval₂ cVFHom u Q :=
      sum_newtonFace_eq R cVFHom q a b ha
    rw [cEval_eq_sum]
    change (∑ m ∈ R.support, term m) - B * d = _
    rw [← Finset.sum_sdiff (newtonFace_subset R q), hface, mul_sub]
    abel
  have herr : valU (cEval R ![a, b] - B * d) < valU (B * d) := by
    rw [map_mul, valU_cVF_eq_one hQ, mul_one, hsplit]
    apply Valuation.map_add_lt
    · rw [map_mul]
      simpa only [mul_one] using mul_lt_mul_of_pos_left
        (valU_eval₂_sub_lt_one Q hvu.le hsub) hvB
    · apply Valuation.map_sum_lt' valU hvB
      intro m hm
      obtain ⟨hmS, hmF⟩ := Finset.mem_sdiff.mp hm
      have hcoeff := MvPolynomial.mem_support_iff.mp hmS
      change valU (cVF (R.coeff m) * (a ^ m 0 * b ^ m 1)) < valU B
      rw [map_mul, valU_cVF_eq_one hcoeff, one_mul]
      exact edge_monomial_valU_lt hR hva0 hva1 hrel hmS hmF
  calc
    rvU (cEval R ![a, b]) = rvU (B * d) :=
      (rvU_eq_iff_valU_sub_lt _ _ (mul_ne_zero hB hd)).mpr herr
    _ = rvU d * rvU B := by rw [mul_comm B d]; exact RVOperations.rv_mul d B

/-- A positive slope at which the edge polynomial of a nonzero `R` has a root is an edge slope of `R`
(at a slope whose face is a single point, the edge polynomial is a nonzero constant). -/
theorem mem_edgeSlopes_of_isRoot {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) {q : ℚ} (hq : 0 < q)
    {c : ℂ} (hc : (edgePoly R q).IsRoot c) : q ∈ edgeSlopes R := by
  refine (mem_edgeSlopes R).mpr ⟨hq, ?_⟩
  by_contra! hcard
  have hbase := faceBase_mem R hR q
  have hface : newtonFace R q = {faceBase R q} := by
    ext m
    rw [Finset.mem_singleton]
    exact ⟨fun hm => Finset.card_le_one.mp hcard m hm _ hbase, fun h => h ▸ hbase⟩
  have hpoly : edgePoly R q = Polynomial.C (R.coeff (faceBase R q)) := by
    rw [edgePoly, hface, Finset.sum_singleton]
    simp only [faceStep, Nat.sub_self, Nat.zero_div, Polynomial.monomial_zero_left]
  have hcoeff := MvPolynomial.mem_support_iff.mp (newtonFace_subset R q hbase)
  exact hcoeff (by simpa only [hpoly, Polynomial.eval_C] using hc.eq_zero)

end NewtonTree.Section5
