import NewtonTreeSection3.NewtonData

/-! # Section 3: the equation for the second function (Step 5 of the proof of Theorem 3.2)

Let `q = p/r` be an edge slope of `P`, `(i, j) = V = faceBase P q` the base point of its face,
`m(u, w) = i vrv(u) + j vrv(w)` for `u, w ∈ RV`, and `c` a root of the edge polynomial `Q_q`.

* `edge_value_gt`: for `(rv(a), rv(b)) ∈ Ω_{q,c}`, the value of `P(a, b)` is larger than
  `m(rv(a), rv(b))`.
* `edge_hensel`: if `c` is a simple root, then for `(rv(a), rv(b₀)) ∈ Ω_{q,c}` and every `z` with
  `v(z) > m(rv(a), rv(b₀))` there is exactly one `b` with `rv(b) = rv(b₀)` and `P(a, b) = z`: the map
  `b ↦ P(a, b)` is a bijection from `rv(b₀)^♯` onto the ball `{z : v(z) > m(rv(a), rv(b₀))}`.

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

variable (P : MvPolynomial (Fin 2) ℂ)

/-! ## Valuation, edge dominance, and Hensel lift helpers -/

private abbrev valU : Valuation VFU (Values.presentationType (M := 𝕌)) :=
  Values.presentationValuation (M := 𝕌)

private abbrev cVFHom : ℂ →+* VFU :=
  DiamondIntegral.Section5.PuiseuxOriginal.ambientComplexFieldHom ambient.e

private theorem valU_le_iff (x y : VFU) :
    valU x ≤ valU y ↔ Values.vfValueHom y ≤ Values.vfValueHom x :=
  (Values.presentation_compatible x y).symm.trans (Values.vf_pred_iff_gamma_le x y)

private theorem valU_lt_iff (x y : VFU) :
    valU x < valU y ↔ Values.vfValueHom y < Values.vfValueHom x := by
  rw [← not_le, ← not_le]
  exact not_congr (valU_le_iff y x)

private theorem valU_lt_one_iff (x : VFU) :
    valU x < 1 ↔ 1 < Values.vfValueHom x := by
  have h := valU_lt_iff x 1
  simpa only [map_one] using h

private theorem valU_cVF_eq_one {c : ℂ} (hc : c ≠ 0) : valU (cVF c) = 1 := by
  apply le_antisymm
  · exact (Valuation.mem_valuationSubring_iff valU _).mp (complex_mem_valuationSubring c)
  · have h := (valU_le_iff 1 (cVF c)).mpr
      (by rw [map_one, DiamondIntegral.Section8.Milnor.complex_value ambient c hc])
    simpa only [map_one] using h

private theorem rvU_eq_iff_valU_sub_lt {x y : VFU} (hx : x ≠ 0) (hy : y ≠ 0) :
    rvU x = rvU y ↔ valU (x - y) < valU x := by
  change CanonicalRV.encodedRv x = CanonicalRV.encodedRv y ↔ valU (x - y) < valU x
  rw [← CanonicalRV.same_fibers valU Values.presentation_compatible x y,
    _root_.RVCalc.rv_eq_iff hx hy]

private def cTerm (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) (m : Fin 2 →₀ ℕ) : VFU :=
  cVF (P.coeff m) * (ab 0 ^ m 0 * ab 1 ^ m 1)

private theorem cEval_eq_sum (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval P ab = ∑ m ∈ P.support, cTerm P ab m := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [cTerm, Fin.prod_univ_two]

private theorem valU_cTerm (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    valU (cTerm P ab m) = valU (ab 0) ^ m 0 * valU (ab 1) ^ m 1 := by
  have hcoeff : P.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  simp only [cTerm, map_mul, map_pow, valU_cVF_eq_one hcoeff, one_mul]

private theorem ne_zero_of_edgeSlopes {q : ℚ} (hq : q ∈ edgeSlopes P) : P ≠ 0 := by
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m, hm⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  exact MvPolynomial.support_nonempty.mp ⟨m, newtonFace_subset P q hm⟩

private theorem omegaSet_data {q : ℚ} {c : ℂ} (hc : c ≠ 0) {a b : VFU}
    (hab : ![rvU a, rvU b] ∈ omegaSet q c) :
    a ≠ 0 ∧ b ≠ 0 ∧ 0 < valU a ∧ valU a < 1 ∧
      valU b ^ q.den = valU a ^ q.num.natAbs ∧
      valU (b ^ q.den / a ^ q.num.natAbs - cVF c) < 1 ∧
      valU (b ^ q.den / a ^ q.num.natAbs) = 1 := by
  have ha0 : rvU a ≠ 0 := (hab.1 0).1
  have hb0 : rvU b ≠ 0 := (hab.1 1).1
  have ha : a ≠ 0 := (RVOperations.rv_ne_zero a).mp ha0
  have hb : b ≠ 0 := (RVOperations.rv_ne_zero b).mp hb0
  have hva0 : 0 < valU a := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr ha)
  have hva1 : valU a < 1 := (valU_lt_one_iff a).mpr (hab.1 0).2
  set u : VFU := b ^ q.den / a ^ q.num.natAbs
  have hu : u ≠ 0 := div_ne_zero (pow_ne_zero _ hb) (pow_ne_zero _ ha)
  have hcV : cVF c ≠ 0 := (map_ne_zero cVFHom).mpr hc
  have hru : rvU u = rvU (cVF c) := by
    let R := RVOperations.rvHom (M := 𝕌)
    have hRa0 : R a ≠ 0 := (RVOperations.rv_ne_zero a).mpr ha
    change R (b ^ q.den / a ^ q.num.natAbs) = R (cVF c)
    rw [map_div₀, map_pow, map_pow, div_eq_iff (pow_ne_zero _ hRa0)]
    exact hab.2
  have hsub : valU (u - cVF c) < 1 := by
    rw [← valU_cVF_eq_one hc, Valuation.map_sub_swap]
    exact (rvU_eq_iff_valU_sub_lt hcV hu).mp hru.symm
  have hvu : valU u = 1 := by
    have hsum : u = cVF c + (u - cVF c) := by ring
    rw [hsum, Valuation.map_add_eq_of_lt_left valU (by rwa [valU_cVF_eq_one hc]),
      valU_cVF_eq_one hc]
  have hrel : valU b ^ q.den = valU a ^ q.num.natAbs := by
    have hdiv : valU b ^ q.den / valU a ^ q.num.natAbs = 1 := by
      simpa only [u, map_div₀, map_pow] using hvu
    rwa [div_eq_iff (pow_ne_zero _ hva0.ne'), one_mul] at hdiv
  exact ⟨ha, hb, hva0, hva1, hrel, hsub, hvu⟩

private theorem edge_monomial_pow {q : ℚ} {α β : Values.presentationType (M := 𝕌)}
    (hrel : β ^ q.den = α ^ q.num.natAbs) (m : Fin 2 →₀ ℕ) :
    (α ^ m 0 * β ^ m 1) ^ q.den = α ^ slopeWeight q m := by
  calc (α ^ m 0 * β ^ m 1) ^ q.den
      = (α ^ m 0) ^ q.den * (β ^ m 1) ^ q.den := mul_pow _ _ _
    _ = α ^ (q.den * m 0) * (β ^ q.den) ^ m 1 := by
        rw [← pow_mul, mul_comm (m 0), pow_right_comm]
    _ = α ^ (q.den * m 0) * (α ^ q.num.natAbs) ^ m 1 := by rw [hrel]
    _ = α ^ (q.den * m 0 + q.num.natAbs * m 1) := by rw [← pow_mul, ← pow_add]

private theorem edge_monomial_valU_le (hP : P ≠ 0) {q : ℚ} {a b : VFU}
    (hva0 : 0 < valU a) (hva1 : valU a < 1) (hrel : valU b ^ q.den = valU a ^ q.num.natAbs)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    valU (a ^ m 0 * b ^ m 1) ≤ valU (a ^ faceBase P q 0 * b ^ faceBase P q 1) := by
  simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le q.den_nz,
    edge_monomial_pow hrel, edge_monomial_pow hrel,
    pow_le_pow_iff_right_of_lt_one₀ hva0 hva1]
  exact slopeWeight_le_of_mem_newtonFace P (faceBase_mem P hP q) hm

private theorem edge_monomial_valU_lt (hP : P ≠ 0) {q : ℚ} {a b : VFU}
    (hva0 : 0 < valU a) (hva1 : valU a < 1) (hrel : valU b ^ q.den = valU a ^ q.num.natAbs)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) (hnot : m ∉ newtonFace P q) :
    valU (a ^ m 0 * b ^ m 1) < valU (a ^ faceBase P q 0 * b ^ faceBase P q 1) := by
  simp only [map_mul, map_pow]
  rw [← pow_lt_pow_iff_left₀ zero_le zero_le q.den_nz,
    edge_monomial_pow hrel, edge_monomial_pow hrel,
    pow_lt_pow_iff_right_of_lt_one₀ hva0 hva1]
  refine lt_of_le_of_ne (slopeWeight_le_of_mem_newtonFace P (faceBase_mem P hP q) hm) ?_
  intro heq
  apply hnot
  exact Finset.mem_filter.mpr ⟨hm, fun m' hm' =>
    heq ▸ slopeWeight_le_of_mem_newtonFace P (faceBase_mem P hP q) hm'⟩

private theorem contact_pderiv_toMvPolynomial {R : Type*} [CommRing R]
    (F : Polynomial R) (i : Fin 1) :
    MvPolynomial.pderiv i (F.toMvPolynomial i) = F.derivative.toMvPolynomial i := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul_X_pow]
    simp [mul_assoc]

private theorem contact_simpleRoot_lift {R : Type*} [CommRing R] [HenselianLocalRing R]
    (F : Polynomial R) (hF : F.eval 1 ∈ IsLocalRing.maximalIdeal R)
    (hJ : IsUnit (F.derivative.eval 1)) :
    ∃! b : R, F.eval b = 0 ∧ b - 1 ∈ IsLocalRing.maximalIdeal R := by
  let G : Fin 1 → MvPolynomial (Fin 1) R := fun _ => F.toMvPolynomial 0
  have heval (a : Fin 1 → R) (i : Fin 1) : (G i).eval a = F.eval (a 0) :=
    MvPolynomial.eval_toMvPolynomial a 0 F
  have hG (i : Fin 1) : (G i).eval (fun _ => 1) ∈ IsLocalRing.maximalIdeal R := by
    rw [heval (fun _ => 1) i]
    exact hF
  have hJac : IsUnit ((SpecialTransformations.Section7.jacobianPolynomial G).eval (fun _ => 1)) := by
    rw [SpecialTransformations.Section7.jacobianPolynomial, Matrix.det_fin_one]
    change IsUnit (MvPolynomial.eval (fun _ : Fin 1 => (1 : R)) (MvPolynomial.pderiv 0 (G 0)))
    rw [show G 0 = F.toMvPolynomial 0 from rfl, contact_pderiv_toMvPolynomial,
      MvPolynomial.eval_toMvPolynomial]
    exact hJ
  obtain ⟨b, hb, huniq⟩ := SpecialTransformations.Section7.multivariate_simpleRoot_lift
    G (fun _ => 1) hG hJac
  refine ⟨b 0, ⟨(heval b 0).symm ▸ hb.1 0, hb.2 0⟩, ?_⟩
  intro c hc
  have h := huniq (fun _ => c) ⟨fun i => (heval (fun _ => c) i).trans hc.1, fun _ => hc.2⟩
  exact congrFun h 0

private theorem simpleRoot_eval_and_deriv {Q : Polynomial ℂ} {c : ℂ}
    (hQ : Q ≠ 0) (hc : Q.rootMultiplicity c = 1) :
    Q.IsRoot c ∧ Q.derivative.eval c ≠ 0 := by
  have hroot : Q.IsRoot c := (Polynomial.rootMultiplicity_pos hQ).mp (by omega)
  refine ⟨hroot, ?_⟩
  obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hderiv : Q.derivative.eval c = S.eval c := by
    rw [hS, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
  intro h0
  rw [hderiv] at h0
  obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr h0
  have hdvd2 : (Polynomial.X - Polynomial.C c) ^ 2 ∣ Q := ⟨T, by rw [hS, hT, sq]; ring⟩
  have hle2 : 2 ≤ Q.rootMultiplicity c := (Polynomial.le_rootMultiplicity_iff hQ).mpr hdvd2
  omega

/-! ## Step 5: value on `Ω_{q,c}` and the Hensel bijection -/

/-- **Step 5 of the proof of Theorem 3.2, the value on `Ω_{q,c}`.** Let `q` be an edge slope of `P`,
`(i, j) = faceBase P q` and `c` a root of the edge polynomial. If `(rv(a), rv(b)) ∈ Ω_{q,c}`, then
`v(P(a, b)) > i v(a) + j v(b)`. -/
theorem edge_value_gt {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ} (hc : (edgePoly P q).IsRoot c)
    {a b : VFU} (hab : ![rvU a, rvU b] ∈ omegaSet q c) :
    Values.vfValueHom (a ^ faceBase P q 0 * b ^ faceBase P q 1) <
      Values.vfValueHom (cEval P ![a, b]) := by
  have hP : P ≠ 0 := ne_zero_of_edgeSlopes P hq
  have hc0 : c ≠ 0 := edgePoly_root_ne_zero P q
    ((Polynomial.mem_roots (edgePoly_ne_zero P hP q)).mpr hc)
  obtain ⟨ha, hb, hva0, hva1, hrel, hsub, hvu⟩ := omegaSet_data hc0 hab
  set μ : VFU := a ^ faceBase P q 0 * b ^ faceBase P q 1
  set u : VFU := b ^ q.den / a ^ q.num.natAbs
  have hμ : μ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)
  have hvμ : 0 < valU μ := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hμ)
  rw [← valU_lt_iff]
  have hsplit : cEval P ![a, b] =
      (∑ m ∈ newtonFace P q, cTerm P ![a, b] m) +
        (∑ m ∈ P.support \ newtonFace P q, cTerm P ![a, b] m) := by
    rw [cEval_eq_sum, ← Finset.sum_sdiff (newtonFace_subset P q), add_comm]
  rw [hsplit]
  apply Valuation.map_add_lt
  · have hface : ∑ m ∈ newtonFace P q, cTerm P ![a, b] m =
        μ * Polynomial.eval₂ cVFHom u (edgePoly P q) := by
      simpa only [cTerm, cVFHom, μ, u, Matrix.cons_val_zero, Matrix.cons_val_one] using
        sum_newtonFace_eq P cVFHom q a b ha
    rw [hface, map_mul]
    have hQlt : valU (Polynomial.eval₂ cVFHom u (edgePoly P q)) < 1 := by
      let R := valU.valuationSubring
      let ρ := IsLocalRing.residue R
      let i : ℂ →+* R := cVFHom.codRestrict R complex_mem_valuationSubring
      let uR : R := ⟨u, (Valuation.mem_valuationSubring_iff valU u).mpr hvu.le⟩
      have hρu : ρ uR = ρ (i c) := by
        have hmem : uR - i c ∈ IsLocalRing.maximalIdeal R :=
          (Valuation.mem_maximalIdeal_iff VFU valU).mpr hsub
        have h0 : ρ (uR - i c) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
        simpa only [map_sub, sub_eq_zero] using h0
      let zR : R := Polynomial.eval₂ i uR (edgePoly P q)
      have hzR_val : (zR : VFU) = Polynomial.eval₂ cVFHom u (edgePoly P q) := by
        change R.subtype (Polynomial.eval₂ i uR (edgePoly P q)) = _
        rw [Polynomial.hom_eval₂]
        rfl
      rw [← hzR_val]
      apply (Valuation.mem_maximalIdeal_iff VFU valU).mp
      apply (IsLocalRing.residue_eq_zero_iff zR).mp
      change ρ (Polynomial.eval₂ i uR (edgePoly P q)) = 0
      rw [Polynomial.hom_eval₂, hρu]
      change Polynomial.eval₂ (ρ.comp i) ((ρ.comp i) c) (edgePoly P q) = 0
      rw [← Polynomial.eval_map, Polynomial.eval_map_apply, hc.eq_zero, map_zero]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hQlt hvμ
  · apply Valuation.map_sum_lt' valU hvμ
    intro m hm
    rw [Finset.mem_sdiff] at hm
    rw [valU_cTerm P ![a, b] hm.1]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, μ] using
      edge_monomial_valU_lt P hP hva0 hva1 hrel hm.1 hm.2

/-- **Step 5 of the proof of Theorem 3.2, the equation for the second function.** Let `q` be an edge
slope of `P`, `(i, j) = faceBase P q` and `c` a simple root of the edge polynomial. If
`(rv(a), rv(b₀)) ∈ Ω_{q,c}` and `v(z) > i v(a) + j v(b₀)`, there is exactly one `b` with
`rv(b) = rv(b₀)` and `P(a, b) = z`; that is, `b ↦ P(a, b)` is a bijection from `rv(b₀)^♯` onto the
ball `{z : v(z) > m(rv(a), rv(b₀))}` (by `edge_value_gt`, it maps into the ball). -/
theorem edge_hensel {q : ℚ} (hq : q ∈ edgeSlopes P) {c : ℂ}
    (hc : (edgePoly P q).rootMultiplicity c = 1)
    {a b₀ z : VFU} (hab : ![rvU a, rvU b₀] ∈ omegaSet q c)
    (hz : Values.vfValueHom (a ^ faceBase P q 0 * b₀ ^ faceBase P q 1) < Values.vfValueHom z) :
    ∃! b : VFU, rvU b = rvU b₀ ∧ cEval P ![a, b] = z := by
  have hP : P ≠ 0 := ne_zero_of_edgeSlopes P hq
  have hQne : edgePoly P q ≠ 0 := edgePoly_ne_zero P hP q
  obtain ⟨hroot, hderiv⟩ := simpleRoot_eval_and_deriv hQne hc
  have hc0 : c ≠ 0 := edgePoly_root_ne_zero P q ((Polynomial.mem_roots hQne).mpr hroot)
  obtain ⟨ha, hb₀, hva0, hva1, hrel, hsub, hvu⟩ := omegaSet_data hc0 hab
  set V := faceBase P q
  set p := q.num.natAbs
  set r := q.den
  set μ : VFU := a ^ V 0 * b₀ ^ V 1
  set u : VFU := b₀ ^ r / a ^ p
  have hμ : μ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb₀)
  have hvμ : 0 < valU μ := zero_lt_iff.mpr ((Valuation.ne_zero_iff valU).mpr hμ)
  let v := valU
  let R := v.valuationSubring
  let : IsAlgClosed VFU := VFAlgClosed.isAlgClosed_vfType
  let : HenselianLocalRing R := SpecialTransformations.Section7.valuationRing_henselian v
  let ν := RVOperations.rvHom (M := 𝕌)
  have hRV (x : VFU) : ν x = ν 1 ↔ v (x - 1) < 1 := by
    change CanonicalRV.encodedRv x = CanonicalRV.encodedRv (1 : VFU) ↔ _
    rw [← CanonicalRV.same_fibers v Values.presentation_compatible x 1]
    exact SpecialTransformations.Section7.rv_eq_one_iff_sub_lt_one v x
  have hle (x : VFU) (hx : v (x - 1) < 1) : x ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    calc
      v x = v ((x - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ max (v (x - 1)) (v 1) := v.map_add _ _
      _ ≤ 1 := max_le hx.le (le_of_eq (map_one v))
  let i : ℂ →+* R := cVFHom.codRestrict R complex_mem_valuationSubring
  let ρ := IsLocalRing.residue R
  let uR : R := ⟨u, (Valuation.mem_valuationSubring_iff v u).mpr hvu.le⟩
  have hρu : ρ uR = ρ (i c) := by
    have hmem : uR - i c ∈ IsLocalRing.maximalIdeal R :=
      (Valuation.mem_maximalIdeal_iff VFU v).mpr hsub
    have h0 : ρ (uR - i c) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr hmem
    simpa only [map_sub, sub_eq_zero] using h0
  have hterm_mem (m : Fin 2 →₀ ℕ) : cTerm P ![a, b₀] m / μ ∈ R := by
    rw [Valuation.mem_valuationSubring_iff]
    by_cases hm : m ∈ P.support
    · rw [map_div₀, valU_cTerm P ![a, b₀] hm, div_le_one₀ hvμ]
      simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, μ] using
        edge_monomial_valU_le P hP hva0 hva1 hrel hm
    · have h0 : P.coeff m = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp [cTerm, h0]
  let coeffR (m : Fin 2 →₀ ℕ) : R := ⟨cTerm P ![a, b₀] m / μ, hterm_mem m⟩
  have hzlt : v (z / μ) < 1 := by
    rw [map_div₀, div_lt_one₀ hvμ]
    exact (valU_lt_iff z μ).mpr hz
  let zR : R := ⟨z / μ, (Valuation.mem_valuationSubring_iff v _).mpr hzlt.le⟩
  have hρz : ρ zR = 0 := (IsLocalRing.residue_eq_zero_iff zR).mpr
    ((Valuation.mem_maximalIdeal_iff VFU v).mpr hzlt)
  let F : Polynomial R :=
    (∑ m ∈ P.support, Polynomial.monomial (m 1) (coeffR m)) - Polynomial.C zR
  let G : Polynomial ℂ :=
    Polynomial.X ^ V 1 * (edgePoly P q).comp (Polynomial.C c * Polynomial.X ^ r)
  have hρF : F.map ρ = G.map (ρ.comp i) := by
    have hmapF : F.map ρ = ∑ m ∈ P.support, Polynomial.monomial (m 1) (ρ (coeffR m)) := by
      simp only [F, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_monomial,
        Polynomial.map_C, hρz, map_zero, sub_zero]
    have hsplitF :
        ∑ m ∈ P.support, Polynomial.monomial (m 1) (ρ (coeffR m)) =
          ∑ m ∈ newtonFace P q, Polynomial.monomial (m 1) (ρ (coeffR m)) := by
      rw [← Finset.sum_sdiff (newtonFace_subset P q)]
      have hoff : ∑ m ∈ P.support \ newtonFace P q, Polynomial.monomial (m 1) (ρ (coeffR m)) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        rw [Finset.mem_sdiff] at hm
        have hlt : v (cTerm P ![a, b₀] m / μ) < 1 := by
          rw [map_div₀, valU_cTerm P ![a, b₀] hm.1, div_lt_one₀ hvμ]
          simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow, μ] using
            edge_monomial_valU_lt P hP hva0 hva1 hrel hm.1 hm.2
        have hρ0 : ρ (coeffR m) = 0 := (IsLocalRing.residue_eq_zero_iff (coeffR m)).mpr
          ((Valuation.mem_maximalIdeal_iff VFU v).mpr hlt)
        simp [hρ0]
      rw [hoff, zero_add]
    have hG_eq : G = ∑ m ∈ newtonFace P q,
        Polynomial.monomial (m 1) (P.coeff m * c ^ faceStep P q m) := by
      simp only [G, edgePoly, Polynomial.sum_comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      obtain ⟨h1, _⟩ := faceStep_spec P hm
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← Polynomial.C_pow, ← pow_mul,
        ← Polynomial.C_mul_X_pow_eq_monomial, h1, pow_add, mul_comm (faceStep P q m) r, map_mul]
      ring
    rw [hmapF, hsplitF, hG_eq, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Polynomial.map_monomial]
    congr 1
    have hcoeff_eq : coeffR m = i (P.coeff m) * uR ^ faceStep P q m := by
      apply Subtype.ext
      change cTerm P ![a, b₀] m / μ = cVF (P.coeff m) * u ^ faceStep P q m
      obtain ⟨h1, h0⟩ := faceStep_spec P hm
      have hap : a ^ (faceStep P q m * p) ≠ 0 := pow_ne_zero _ ha
      have hmon : a ^ m 0 * b₀ ^ m 1 = μ * u ^ faceStep P q m := by
        dsimp only [μ, u, V, p, r]
        rw [div_pow, ← pow_mul, ← pow_mul, h0, h1, pow_add, pow_add,
          mul_comm q.den (faceStep P q m), mul_comm q.num.natAbs (faceStep P q m)]
        field_simp [hap]
      simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, hmon]
      field_simp [hμ]
    rw [hcoeff_eq, map_mul, map_pow, hρu]
    simp only [RingHom.comp_apply, map_mul, map_pow]
  have hF : F.eval 1 ∈ IsLocalRing.maximalIdeal R := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    change ρ (F.eval 1) = 0
    rw [← Polynomial.eval_map_apply ρ, hρF]
    have h1 : ρ 1 = (ρ.comp i) 1 := by simp only [map_one]
    rw [h1, Polynomial.eval_map_apply]
    have hG1 : G.eval 1 = 0 := by
      simp [G, Polynomial.eval_comp, hroot.eq_zero]
    rw [hG1, map_zero]
  have hJ : IsUnit (F.derivative.eval 1) := by
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change ρ (F.derivative.eval 1) ≠ 0
    rw [← Polynomial.eval_map_apply ρ, ← Polynomial.derivative_map, hρF,
      Polynomial.derivative_map]
    have h1 : ρ 1 = (ρ.comp i) 1 := by simp only [map_one]
    rw [h1, Polynomial.eval_map_apply]
    have hGd : G.derivative.eval 1 ≠ 0 := by
      have hval : G.derivative.eval 1 =
          (edgePoly P q).derivative.eval c * (c * (r : ℂ)) := by
        simp only [G, Polynomial.derivative_mul, Polynomial.derivative_comp,
          Polynomial.derivative_C, Polynomial.derivative_X_pow, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_C,
          Polynomial.eval_X, Polynomial.eval_zero, one_pow, mul_one, hroot.eq_zero]
        ring
      rw [hval]
      exact mul_ne_zero hderiv (mul_ne_zero hc0 (Nat.cast_ne_zero.mpr q.den_nz))
    simpa only [map_zero] using (ρ.comp i).injective.ne hGd
  have heval (y : R) : (↑(F.eval y) : VFU) = cEval P ![a, b₀ * (y : VFU)] / μ - z / μ := by
    let ι : R →+* VFU := R.subtype
    change ι (F.eval y) = _
    rw [← Polynomial.eval_map_apply ι]
    simp only [F, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_monomial,
      Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_finsetSum,
      Polynomial.eval_monomial, Polynomial.eval_C]
    rw [cEval_eq_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    change (cTerm P ![a, b₀] m / μ) * (y : VFU) ^ m 1 = cTerm P ![a, b₀ * (y : VFU)] m / μ
    simp only [cTerm, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
    ring
  have hnorm (y : R) : F.eval y = 0 ↔ cEval P ![a, b₀ * (y : VFU)] = z := by
    rw [← Subtype.val_injective.eq_iff, show ((0 : R) : VFU) = 0 from rfl, heval, sub_eq_zero,
      div_left_inj' hμ]
  obtain ⟨y, hy, hunique⟩ := contact_simpleRoot_lift F hF hJ
  have hyrv : ν (y : VFU) = ν 1 := (hRV y).mpr
    ((Valuation.mem_maximalIdeal_iff VFU v).mp hy.2)
  refine ⟨b₀ * y, ⟨?_, (hnorm y).mp hy.1⟩, ?_⟩
  · change ν (b₀ * (y : VFU)) = ν b₀
    rw [map_mul, hyrv, map_one, mul_one]
  · intro b hb
    have hbrv : ν (b / b₀) = ν 1 := by
      rw [map_div₀, (show ν b = ν b₀ from hb.1), map_one,
        div_self (show ν b₀ ≠ 0 from (RVOperations.rv_ne_zero b₀).mpr hb₀)]
    have hbclose := (hRV _).mp hbrv
    let y' : R := ⟨b / b₀, hle _ hbclose⟩
    have he : b₀ * (y' : VFU) = b := mul_div_cancel₀ b hb₀
    have hy' : y' = y := hunique y' ⟨(hnorm y').mpr (he.symm ▸ hb.2),
      (Valuation.mem_maximalIdeal_iff VFU v).mpr hbclose⟩
    rw [← hy', he]

end NewtonTree.Section3
