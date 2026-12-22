import NewtonTreeSection4.ChildPoly

/-! # Section 4: the Newton substitution (Lemma 4.2 (a), (b))

Let `(A, G, F)` be a pair, `q = p/r` a positive slope in lowest terms with the Bezout pair `(a_0, b_0)`
of Convention 4.1, `U = F^r/G^p` ([TS] `ratioMap`) and `c ∈ ℂ^×`.

* The set of the child is [TS] `contactSet A G F q c = {x ∈ A : G(x) ≠ 0, v(U(x) − c) > 0}`, which for
  `c ≠ 0` is the set `A_1 = {x ∈ A : GF ≠ 0, v(U(x) − c) > 0}` of Lemma 4.2 (Section 3,
  `mem_contactSet_iff`); `contactIncl` is its inclusion into `A`.
* `childG A G F q c = G_1 = U − c` and `childF A G F q c = F_1 = G^{a_0} F^{b_0}` (an integer power) on
  `A_1`, both definable over `ℂ`.

**Lemma 4.2.**

* (a) `lemma_4_2_a`: `(A_1, G_1, F_1)` is a pair, `F_1` has no zeros on `A_1`, and
  `G^i F^j = F_1^{ir + jp} U^{j a_0 − i b_0}` on `A_1` for all integers `i`, `j`.
* (b) `lemma_4_2_b`: `P(G, F) = (U/c)^{k_0} P_1(G_1, F_1)` and `rv(U/c) = 1` on `A_1`, and the contact
  class `C_q(c)` of Definition 3.1 is the class `𝒮_{P_1(G_1, F_1)}([A_1])`.

The algebraic part (c) is in `ChildNewton`. -/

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

/-! ## Definable maps over `ℂ` (copied, with adaptations, from [TS] Section 7, `Basic`) -/

private def vfMulMapS4 (S : Set 𝕌) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 2) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 2
  let Q := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : Q.Carrier := fun _ => x 0 * x 1
  let F (z : Fin 2 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFMul (z 0) (z 1)
  have hF : S.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfMul)).comp
      (show S.DefinableMap LRV (fun z : Fin 2 → 𝕌 => ![z 0, z 1]) from by
        intro j
        fin_cases j <;> exact Set.DefinableFun.proj LRV)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change iVFMul (vfValues (P.decode c) 0) (vfValues (P.decode c) 1) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

private def vfInvMapS4 (S : Set 𝕌) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) S) := by
  let P := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : P.Carrier := fun _ => (x 0)⁻¹
  let F (z : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => DiamondIntegral.Section2.rawVFInverse (z 0)
  have hF : S.DefinableMap LRV F := fun _ =>
    DiamondIntegral.Section2.rawVFInverse_definable S (0 : Fin 1)
  have hcode (c : P.domain) : vfValues (f (P.decode c)) = F c.val := by
    funext i
    change ((P.decode c 0)⁻¹).val = F c.val i
    rw [← DiamondIntegral.Section2.rawVFInverse_vf (P.decode c 0)]
    change DiamondIntegral.Section2.rawVFInverse (vfValues (P.decode c) 0) = F c.val i
    rw [vfValues_decode c]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun c => ⟨f (P.decode c), hcode c⟩)
    (fun c => vfValues_injective ((vfValues_decode _).trans (hcode c).symm))

private def vfSubConstMapS4 (c : ℂ) :
    SpecialTransformations.DefinableGeometry.Map
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real)
      (SpecialTransformations.DefinableGeometry.DefSet.univ (rawVFSpace (M := 𝕌) 1) C_base.real) := by
  let P := rawVFSpace (M := 𝕌) 1
  let f (x : P.Carrier) : P.Carrier := fun _ => x 0 - cVF c
  let F (z : Fin 1 → 𝕌) : Fin 1 → 𝕌 := fun _ => iVFAdd (z 0) (cVF (-c)).val
  have hF : C_base.real.DefinableMap LRV F := by
    intro _
    exact (Set.DefinableFun.of_empty
      (Set.DefinableFun.fun_symbol (M := 𝕌) (L := LRV) Fn.vfAdd)).comp
      (show C_base.real.DefinableMap LRV (fun z : Fin 1 → 𝕌 => ![z 0, (cVF (-c)).val]) from by
        intro j
        fin_cases j
        · exact Set.DefinableFun.proj LRV
        · exact LRV.definableFun_const _
            (DiamondIntegral.Section8.Remark815.CC_complex ambient (-c)))
  have hcode (x : P.domain) : vfValues (f (P.decode x)) = F x.val := by
    funext i
    let y : Fin 1 → VFU := P.decode x
    have hsub : y 0 - cVF c = y 0 + cVF (-c) := by
      simp [sub_eq_add_neg, cVF]
    change (y 0 - cVF c).val = F x.val i
    rw [hsub]
    change iVFAdd (vfValues (P.decode x) 0) (cVF (-c)).val = F x.val i
    rw [vfValues_decode x]
  exact SpecialTransformations.DefinableGeometry.Map.ofCodes _ f F hF
    (fun x => ⟨f (P.decode x), hcode x⟩)
    (fun x => vfValues_injective ((vfValues_decode _).trans (hcode x).symm))

private def pairMapC4 {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2)) :=
  let V := GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)
  let append := GammaGroundMap.ofGlobal (V.prod V)
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (vfAppendMap C_base.real 1 1) (fun _ => Set.mem_univ _)
  append.comp (h₁.pair h₂)

private def mulMapC4 {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h₁ h₂ : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let mul := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 2))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfMulMapS4 C_base.real) (fun _ => Set.mem_univ _)
  mul.comp (pairMapC4 h₁ h₂)

private def invMapC4 {n : ℕ} {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let inv := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfInvMapS4 C_base.real) (fun _ => Set.mem_univ _)
  inv.comp h

private def subConstMapC4 {n : ℕ}
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (c : ℂ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) :=
  let sub := GammaGroundMap.ofGlobal
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1))
    (vfSubConstMapS4 c) (fun _ => Set.mem_univ _)
  sub.comp h

/-- The graph of `x ↦ h(x)^k`, for an integer `k`, is definable over `ℂ` (with `0^k = 0` for
`k < 0`). -/
private theorem zpowMap_graph_definable {n : ℕ}
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (k : ℤ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ a : D, a.val = z.1 ∧ (fun _ : Fin 1 => (h a).val 0 ^ k) = z.2} := by
  cases k with
  | ofNat m =>
    apply (powMap h m).graph_definable.congr
    intro z
    simp only [Set.mem_ofPred_eq, Int.ofNat_eq_natCast, zpow_natCast]
    rfl
  | negSucc m =>
    apply (invMapC4 (powMap h (m + 1))).graph_definable.congr
    intro z
    simp only [Set.mem_ofPred_eq, zpow_negSucc]
    rfl

/-- The map `x ↦ h(x)^k`, for an integer `k`. -/
private def zpowMapC4 {n : ℕ}
    {D : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (k : ℤ) :
    GammaGroundMap D (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun a := ⟨fun _ => (h a).val 0 ^ k, Set.mem_univ _⟩
  graph_definable := zpowMap_graph_definable h k

/-! ## The child pair -/

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))

/-- The inclusion of `A_1 = contactSet A G F q c` into `A`. -/
def contactIncl {q : ℚ} {c : ℂ} (x : contactSet A G F q c) : A :=
  ⟨x.val, contactSet_subset A G F q c x.property⟩

/-- The graph of `G_1 = U − c` on `A_1` is definable over `ℂ`. -/
theorem childG_graph_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ x : contactSet A G F q c, x.val = z.1 ∧
        (fun _ : Fin 1 => (ratioMap A G F q (contactIncl A G F x)).val 0 - cVF c) = z.2} := by
  exact ((subConstMapC4 (ratioMap A G F q) c).restrict
    (contactSet_subset A G F q c)).graph_definable

/-- The function `G_1 = U − c` on `A_1 = contactSet A G F q c`, `U = F^r/G^p`. -/
def childG (q : ℚ) (c : ℂ) :
    GammaGroundMap (contactSet A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun x := ⟨fun _ => (ratioMap A G F q (contactIncl A G F x)).val 0 - cVF c, Set.mem_univ _⟩
  graph_definable := childG_graph_definable A G F q c

/-- The graph of `F_1 = G^{a_0} F^{b_0}` on `A_1` is definable over `ℂ`. -/
theorem childF_graph_definable (q : ℚ) (c : ℂ) :
    GammaGroundDefinable ambient.hc C_base ((rawMixedSpace (M := 𝕌) n 0).prod (rawVFSpace (M := 𝕌) 1))
      {z | ∃ x : contactSet A G F q c, x.val = z.1 ∧
        (fun _ : Fin 1 => (G (contactIncl A G F x)).val 0 ^ slopeA q *
          (F (contactIncl A G F x)).val 0 ^ slopeB q) = z.2} := by
  exact ((mulMapC4 (powMap G (slopeA q)) (zpowMapC4 F (slopeB q))).restrict
    (contactSet_subset A G F q c)).graph_definable

/-- The function `F_1 = G^{a_0} F^{b_0}` on `A_1 = contactSet A G F q c` (an integer power of `F`; on
`A_1` the function `F` has no zeros when `c ≠ 0`). -/
def childF (q : ℚ) (c : ℂ) :
    GammaGroundMap (contactSet A G F q c)
      (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)) where
  toFun x := ⟨fun _ => (G (contactIncl A G F x)).val 0 ^ slopeA q *
    (F (contactIncl A G F x)).val 0 ^ slopeB q, Set.mem_univ _⟩
  graph_definable := childF_graph_definable A G F q c

/-! ## Lemma 4.2 (a), (b) -/

private theorem contact_substitution {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0)
    (x : contactSet A G F q c) :
    (childF A G F q c x).val 0 ≠ 0 ∧
      (ratioMap A G F q (contactIncl A G F x)).val 0 ≠ 0 ∧
      ∀ i j : ℤ,
        (G (contactIncl A G F x)).val 0 ^ i * (F (contactIncl A G F x)).val 0 ^ j =
          (childF A G F q c x).val 0 ^ (i * q.den + j * q.num.natAbs) *
            (ratioMap A G F q (contactIncl A G F x)).val 0 ^ (j * slopeA q - i * slopeB q) := by
  obtain ⟨hg, hf, _⟩ := (mem_contactSet_iff A G F q hc (contactIncl A G F x)).mp x.property
  let g := (G (contactIncl A G F x)).val 0
  let f := (F (contactIncl A G F x)).val 0
  change g ≠ 0 at hg
  change f ≠ 0 at hf
  refine ⟨?_, ?_, ?_⟩
  · change g ^ slopeA q * f ^ slopeB q ≠ 0
    exact mul_ne_zero (pow_ne_zero _ hg) (zpow_ne_zero _ hf)
  · change f ^ q.den * (g ^ q.num.natAbs)⁻¹ ≠ 0
    exact mul_ne_zero (pow_ne_zero _ hf) (inv_ne_zero (pow_ne_zero _ hg))
  · intro i j
    let m : ℤ := i * q.den + j * q.num.natAbs
    let k : ℤ := j * slopeA q - i * slopeB q
    change g ^ i * f ^ j =
      (g ^ slopeA q * f ^ slopeB q) ^ m * (f ^ q.den * (g ^ q.num.natAbs)⁻¹) ^ k
    have hbezout := (slope_bezout hq).1
    have hgExp : (slopeA q : ℤ) * m + -(q.num.natAbs : ℤ) * k = i := by
      dsimp only [m, k]
      linear_combination i * hbezout
    have hfExp : slopeB q * m + (q.den : ℤ) * k = j := by
      dsimp only [m, k]
      linear_combination j * hbezout
    simp only [← zpow_natCast, ← zpow_neg, mul_zpow, ← zpow_mul]
    rw [mul_comm (f ^ ((q.den : ℤ) * k)), mul_mul_mul_comm,
      ← zpow_add₀ hg, ← zpow_add₀ hf, hgExp, hfExp]

private theorem rvU_eq_cVF_of_close {u : VFU} {c : ℂ} (hc : c ≠ 0)
    (hclose : 1 < Values.vfValueHom (u - cVF c)) : rvU u = rvU (cVF c) := by
  have hcV : cVF c ≠ 0 := (map_ne_zero (ambientComplexFieldHom ambient.e)).mpr hc
  apply DiamondIntegral.Section6.rv_eq_of_value_close hcV
  change Values.vfValueHom (cVF c) < Values.vfValueHom (u - cVF c)
  rwa [DiamondIntegral.Section8.Milnor.complex_value ambient c hc]

private theorem cEval_eq_eval₂ (P : MvPolynomial (Fin 2) ℂ) (ab : Fin 2 → VFU) :
    cEval P ab = MvPolynomial.eval₂ (ambientComplexFieldHom ambient.e) ab P := by
  rw [cEval, DiamondIntegral.Section8.Milnor.fN, MvPolynomial.eval_map]

private theorem volObj_eq_of_carrier_eq
    {D₁ D₂ : GammaGroundDefSet ambient.hc S_base (rawMixedSpace (M := 𝕌) n 0)}
    (h : D₁.carrier = D₂.carrier) :
    VolObj (vfSetObject D₁) = VolObj (vfSetObject D₂) := by
  unfold VolObj Vol vfClass
  congr 2
  exact DiamondIntegral.Section5.nativePositiveVFClass_bijection
    (GammaGroundBijection.ofCarrierEq h)

/-- **Lemma 4.2 (a).** Let `(A, G, F)` be a pair, `q = p/r > 0` and `c ≠ 0`. Then `(A_1, G_1, F_1)` is a
pair, `F_1` has no zeros on `A_1`, and on `A_1`, for all integers `i` and `j`,
`G^i F^j = F_1^{ir + jp} U^{j a_0 − i b_0}`. -/
theorem lemma_4_2_a (hpair : IsPair A G F) {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) :
    IsPair (contactSet A G F q c) (childG A G F q c) (childF A G F q c) ∧
      (∀ x : contactSet A G F q c, (childF A G F q c x).val 0 ≠ 0) ∧
      ∀ (x : contactSet A G F q c) (i j : ℤ),
        (G (contactIncl A G F x)).val 0 ^ i * (F (contactIncl A G F x)).val 0 ^ j =
          (childF A G F q c x).val 0 ^ (i * q.den + j * q.num.natAbs) *
            (ratioMap A G F q (contactIncl A G F x)).val 0 ^ (j * slopeA q - i * slopeB q) := by
  refine ⟨⟨?_, ?_⟩, fun x => (contact_substitution A G F hq hc x).1,
    fun x => (contact_substitution A G F hq hc x).2.2⟩
  · intro x
    exact ((mem_contactSet_iff A G F q hc (contactIncl A G F x)).mp x.property).2.2
  · intro x
    let g := (G (contactIncl A G F x)).val 0
    let u := (ratioMap A G F q (contactIncl A G F x)).val 0
    let w := (childF A G F q c x).val 0
    have hclose := ((mem_contactSet_iff A G F q hc (contactIncl A G F x)).mp x.property).2.2
    have hu : Values.vfValueHom u = 1 :=
      (vfValue_eq_of_rv_eq ambient (rvU_eq_cVF_of_close hc hclose)).trans
        (DiamondIntegral.Section8.Milnor.complex_value ambient c hc)
    have hg : g = w ^ q.den * u ^ (-slopeB q) := by
      simpa only [one_mul, zero_mul, add_zero, zero_sub, zpow_zero, zpow_one, mul_one, zpow_natCast]
        using (contact_substitution A G F hq hc x).2.2 1 0
    have hgPos : 1 < Values.vfValueHom g := hpair.1 (contactIncl A G F x)
    rw [hg, map_mul, map_zpow₀, hu, one_zpow, mul_one, map_pow] at hgPos
    exact lt_of_not_ge fun hle => hgPos.not_ge (Left.pow_le_one_of_le hle q.den)

/-- **Lemma 4.2 (b).** Let `P` be a complex polynomial in two variables, `q = p/r > 0` and `c ≠ 0`. On
`A_1`, `P(G, F) = (U/c)^{k_0} P_1(G_1, F_1)` and `rv(U/c) = 1`; and the contact class `C_q(c)` of
Definition 3.1 (the class of `P(G, F)` on `A_1`) is the class `𝒮_{P_1(G_1, F_1)}([A_1])`. -/
theorem lemma_4_2_b (P : MvPolynomial (Fin 2) ℂ) {q : ℚ} (hq : 0 < q) {c : ℂ} (hc : c ≠ 0) :
    (∀ x : contactSet A G F q c,
      (compMap P G F (contactIncl A G F x)).val 0 =
          ((ratioMap A G F q (contactIncl A G F x)).val 0 / cVF c) ^ childShift P q *
            (compMap (childPoly P q c) (childG A G F q c) (childF A G F q c) x).val 0 ∧
        rvU ((ratioMap A G F q (contactIncl A G F x)).val 0 / cVF c) = rvU 1) ∧
      edgeContactClass A G F P q c =
        milnorOpC (contactSet A G F q c)
          (compMap (childPoly P q c) (childG A G F q c) (childF A G F q c)) := by
  have hpoint (x : contactSet A G F q c) :
      (compMap P G F (contactIncl A G F x)).val 0 =
          ((ratioMap A G F q (contactIncl A G F x)).val 0 / cVF c) ^ childShift P q *
            (compMap (childPoly P q c) (childG A G F q c) (childF A G F q c) x).val 0 ∧
        rvU ((ratioMap A G F q (contactIncl A G F x)).val 0 / cVF c) = rvU 1 := by
    let u := (ratioMap A G F q (contactIncl A G F x)).val 0
    let w := (childF A G F q c x).val 0
    obtain ⟨hw, hu, hmono⟩ := contact_substitution A G F hq hc x
    change w ≠ 0 at hw
    change u ≠ 0 at hu
    constructor
    · have hg : (G (contactIncl A G F x)).val 0 = w ^ q.den * u ^ (-slopeB q) := by
        simpa only [one_mul, zero_mul, add_zero, zero_sub, zpow_zero, zpow_one, mul_one, zpow_natCast]
          using hmono 1 0
      have hf : (F (contactIncl A G F x)).val 0 = w ^ q.num.natAbs * u ^ slopeA q := by
        simpa only [one_mul, zero_mul, zero_add, sub_zero, zpow_zero, zpow_one, zpow_natCast]
          using hmono 0 1
      have heval := childPoly_eval P (ambientComplexFieldHom ambient.e) q hc hu hw
      rw [← hg, ← hf] at heval
      simp only [compMap_apply, cEval_eq_eval₂]
      exact heval
    · have hclose := ((mem_contactSet_iff A G F q hc (contactIncl A G F x)).mp x.property).2.2
      have hrv := rvU_eq_cVF_of_close hc hclose
      let rv := RVOperations.rvHom (M := 𝕌)
      change rv u = rv (cVF c) at hrv
      change rv (u / cVF c) = rv 1
      have hcV : cVF c ≠ 0 := (map_ne_zero (ambientComplexFieldHom ambient.e)).mpr hc
      rw [map_div₀, hrv, map_one, div_self ((map_ne_zero rv).mpr hcV)]
  refine ⟨hpoint, ?_⟩
  unfold edgeContactClass milnorOnSub milnorOpC milnorOp
  apply volObj_eq_of_carrier_eq
  ext y
  refine exists_congr fun x => and_congr_right fun _ => ?_
  let pt : contactSet A G F q c := ⟨x.val, x.property⟩
  change rvU ((compMap P G F (contactIncl A G F pt)).val 0) = rvU tElem ↔
    rvU ((compMap (childPoly P q c) (childG A G F q c) (childF A G F q c) pt).val 0) = rvU tElem
  obtain ⟨heval, hrv⟩ := hpoint pt
  let rv := RVOperations.rvHom (M := 𝕌)
  change rv _ = rv 1 at hrv
  rw [heval]
  change rv (_ ^ childShift P q * _) = rv tElem ↔ rv _ = rv tElem
  rw [map_mul, map_zpow₀, hrv, map_one, one_zpow, one_mul]

end NewtonTree.Section4
