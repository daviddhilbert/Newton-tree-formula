import NewtonTreeSection5.Products

/-! # Section 5: factorizations and the reduced tree (Theorem 5.4, algebraic part)

A factorization of a nonzero `P ∈ ℂ[G, F]` as in Theorem 5.4 (`Factorization P`):
`P = P_0 ∏_l P_l^{μ_l}` with `P_0(0, 0) ≠ 0`, pairwise nonassociated irreducible polynomials `P_l`
with `P_l(0, 0) = 0`, and multiplicities `μ_l ≥ 1`, the factors indexed by a finite type. Every
nonzero `P` has one (`exists_factorization`), and the theorem holds for every one of them.

* `Factorization.red = P_red = ∏_l P_l`, squarefree (`Factorization.squarefree_red`), so its Newton tree
  `𝒯_red` is finite by Proposition 4.5 (b) (`Factorization.finite_tree`; `Factorization.tree` is the
  finite set of its nodes); `Factorization.main = ∏_l P_l^{μ_l}`.
* At a node `v` of `𝒯_red`: `P_v = nodePoly Φ.main v`, `(P_l)_v = nodePoly (Φ.factor l) v`,
  `(P_red)_v = nodePoly Φ.red v`, and these are products of the transforms of the factors
  (`Factorization.nodePoly_main`, `Factorization.nodePoly_red`).
* **Theorem 5.4 (a), the algebraic assertions**: `P_v` and `(P_red)_v` have the same edge slopes
  (`theorem_5_4_a_slopes`) and their edge polynomials have the same roots (`theorem_5_4_a_roots`); at a
  root `c` of an edge polynomial that is simple for `(P_red)_v`, exactly one factor `(P_l)_v` has the
  root `c` on that edge (`theorem_5_4_a_factor`); it is a simple root of its edge polynomial, the edge
  polynomials of the other factors do not vanish at `c`, and that factor vanishes at the origin
  (`theorem_5_4_a_factor_simple`).
* `Factorization.rootMult Φ v q c = μ^v_q(c)` and `Factorization.rootCofactor Φ v q c = P''_{v,q,c}`:
  the multiplicity of the factor whose transform has the root `c` on the edge of slope `q`, and the
  product of the powers `(P_{l'})_v^{μ_{l'}}` of the other factors; then
  `P_v = (P_l)_v^{μ_l} P''_{v,q,c}` (`theorem_5_4_a_factor_simple`). -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section5

open Classical
open NewtonTree.Section3 NewtonTree.Section4

/-- **Theorem 5.4, the factorization.** A factorization `P = P_0 ∏_l P_l^{μ_l}` of `P`, with
`P_0(0, 0) ≠ 0`, pairwise nonassociated irreducible polynomials `P_l` vanishing at the origin, and
multiplicities `μ_l ≥ 1`; the factors `P_l` are indexed by a finite type `ι`. -/
structure Factorization (P : MvPolynomial (Fin 2) ℂ) where
  /-- The index set of the factors vanishing at the origin. -/
  ι : Type
  /-- The index set is finite. -/
  [fintype : Fintype ι]
  /-- The factor `P_0`, with `P_0(0, 0) ≠ 0`. -/
  unitPart : MvPolynomial (Fin 2) ℂ
  /-- The irreducible factors `P_l` vanishing at the origin. -/
  factor : ι → MvPolynomial (Fin 2) ℂ
  /-- Their multiplicities `μ_l`. -/
  mult : ι → ℕ
  eq : P = unitPart * ∏ l, factor l ^ mult l
  unitPart_constantCoeff : MvPolynomial.constantCoeff unitPart ≠ 0
  irreducible : ∀ l, Irreducible (factor l)
  factor_constantCoeff : ∀ l, MvPolynomial.constantCoeff (factor l) = 0
  not_associated : ∀ l l', l ≠ l' → ¬ Associated (factor l) (factor l')
  mult_pos : ∀ l, 1 ≤ mult l

attribute [instance] Factorization.fintype

variable {P : MvPolynomial (Fin 2) ℂ}

/-- Every nonzero complex polynomial in two variables has a factorization as in Theorem 5.4 (unique
factorization in `ℂ[G, F]`). -/
theorem exists_factorization (hP : P ≠ 0) : Nonempty (Factorization P) := by
  classical
  let : StrongNormalizationMonoid (MvPolynomial (Fin 2) ℂ) :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let factors := UniqueFactorizationMonoid.normalizedFactors P
  let vanishes (f : MvPolynomial (Fin 2) ℂ) : Prop := MvPolynomial.constantCoeff f = 0
  let atOrigin := factors.toFinset.filter vanishes
  let awayFromOrigin := factors.toFinset.filter (fun f => ¬ vanishes f)
  let power (f : MvPolynomial (Fin 2) ℂ) := f ^ factors.count f
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hP
  have hmem (l : atOrigin) : l.val ∈ factors :=
    Multiset.mem_toFinset.mp (Finset.mem_filter.mp l.property).1
  refine ⟨{
    ι := atOrigin
    fintype := inferInstance
    unitPart := ↑u * ∏ f ∈ awayFromOrigin, power f
    factor := Subtype.val
    mult := fun l => factors.count l.val
    eq := ?_
    unitPart_constantCoeff := ?_
    irreducible := fun l => UniqueFactorizationMonoid.irreducible_of_normalized_factor _ (hmem l)
    factor_constantCoeff := fun l => (Finset.mem_filter.mp l.property).2
    not_associated := ?_
    mult_pos := fun l => Multiset.count_pos.mpr (hmem l) }⟩
  · change P = (↑u * ∏ f ∈ awayFromOrigin, power f) * ∏ l : atOrigin, power l.val
    rw [Finset.prod_coe_sort, mul_assoc]
    rw [show (∏ f ∈ awayFromOrigin, power f) * ∏ f ∈ atOrigin, power f = factors.prod by
      rw [Finset.prod_filter_not_mul_prod_filter, ← Finset.prod_multiset_count]]
    exact hu.symm.trans (mul_comm _ _)
  · rw [map_mul, map_prod]
    refine mul_ne_zero (u.isUnit.map MvPolynomial.constantCoeff).ne_zero ?_
    apply Finset.prod_ne_zero_iff.mpr
    intro f hf
    rw [show power f = f ^ factors.count f from rfl, map_pow]
    exact pow_ne_zero _ (Finset.mem_filter.mp hf).2
  · intro l l' hne hassoc
    apply hne
    apply Subtype.ext
    have h := normalize_eq_normalize_iff_associated.mpr hassoc
    rwa [UniqueFactorizationMonoid.normalize_normalized_factor _ (hmem l),
      UniqueFactorizationMonoid.normalize_normalized_factor _ (hmem l')] at h

namespace Factorization

variable (Φ : Factorization P)

/-- The reduced polynomial `P_red = ∏_l P_l` of the factors of `P` that vanish at the origin. -/
def red : MvPolynomial (Fin 2) ℂ := ∏ l, Φ.factor l

/-- The polynomial `∏_l P_l^{μ_l}`. -/
def main : MvPolynomial (Fin 2) ℂ := ∏ l, Φ.factor l ^ Φ.mult l

/-- `P_red` is squarefree: a product of pairwise nonassociated irreducible polynomials. -/
theorem squarefree_red : Squarefree Φ.red := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro l _ l' _ hne
    exact (Φ.irreducible l).isRelPrime_iff_not_dvd.mpr fun hd =>
      Φ.not_associated l l' hne ((Φ.irreducible l).associated_of_dvd (Φ.irreducible l') hd)
  · exact fun l _ => (Φ.irreducible l).squarefree

/-- The Newton tree `𝒯_red` of `P_red` is finite (Proposition 4.5 (b)). -/
theorem finite_tree : (newtonTree Φ.red).Finite :=
  proposition_4_5_b Φ.squarefree_red

/-- The finite set of nodes of `𝒯_red`. -/
def tree : Finset (List (ℚ × ℂ)) := Φ.finite_tree.toFinset

theorem mem_tree {v : List (ℚ × ℂ)} : v ∈ Φ.tree ↔ v ∈ newtonTree Φ.red :=
  Φ.finite_tree.mem_toFinset

/-- At a node `v` of `𝒯_red`, `P_v` is the product of the powers `(P_l)_v^{μ_l}` of the transforms of
the factors. -/
theorem nodePoly_main {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree Φ.red) :
    nodePoly Φ.main v = ∏ l, nodePoly (Φ.factor l) v ^ Φ.mult l := by
  have hsteps := step_pos_of_mem_newtonTree hv
  rw [main, nodePoly_prod _ _ (fun l _ => pow_ne_zero _ (Φ.irreducible l).ne_zero) hsteps]
  exact Finset.prod_congr rfl fun l _ => nodePoly_pow (Φ.irreducible l).ne_zero _ hsteps

/-- At a node `v` of `𝒯_red`, `(P_red)_v` is the product of the transforms `(P_l)_v` of the
factors. -/
theorem nodePoly_red {v : List (ℚ × ℂ)} (hv : v ∈ newtonTree Φ.red) :
    nodePoly Φ.red v = ∏ l, nodePoly (Φ.factor l) v := by
  exact nodePoly_prod _ _ (fun l _ => (Φ.irreducible l).ne_zero) (step_pos_of_mem_newtonTree hv)

/-- The multiplicity `μ^v_q(c)`: the sum of the multiplicities `μ_l` of the factors whose transform
`(P_l)_v` has `c` as a root of its edge polynomial of slope `q`; at a root that is simple for
`(P_red)_v` there is exactly one such factor (`theorem_5_4_a_factor`), and this is its multiplicity. -/
def rootMult (v : List (ℚ × ℂ)) (q : ℚ) (c : ℂ) : ℕ :=
  ∑ l ∈ Finset.univ.filter (fun l => (edgePoly (nodePoly (Φ.factor l) v) q).IsRoot c), Φ.mult l

/-- The polynomial `P''_{v,q,c}`: the product of the powers `(P_{l'})_v^{μ_{l'}}` of the transforms of
the factors whose edge polynomial of slope `q` does not vanish at `c` (at a root that is simple for
`(P_red)_v`, all factors but one). -/
def rootCofactor (v : List (ℚ × ℂ)) (q : ℚ) (c : ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∏ l ∈ Finset.univ.filter (fun l => ¬ (edgePoly (nodePoly (Φ.factor l) v) q).IsRoot c),
    nodePoly (Φ.factor l) v ^ Φ.mult l

end Factorization

open Factorization

private theorem edgePoly_of_constantCoeff_ne_zero {R : MvPolynomial (Fin 2) ℂ}
    (hR : MvPolynomial.constantCoeff R ≠ 0) {q : ℚ} (hq : 0 < q) :
    edgePoly R q = Polynomial.C (MvPolynomial.constantCoeff R) := by
  have hface : newtonFace R q = {0} := by
    ext m
    rw [Finset.mem_singleton]
    constructor
    · intro hm
      by_contra hne
      have hcoeff : (initialForm R q).coeff m = R.coeff m := by
        simp only [initialForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          Finset.sum_ite_eq_of_mem' _ _ _ hm]
      rw [definition_5_1_constant hR hq, MvPolynomial.coeff_C_of_ne_zero hne] at hcoeff
      exact MvPolynomial.mem_support_iff.mp (newtonFace_subset R q hm) hcoeff.symm
    · rintro rfl
      exact Finset.mem_filter.mpr ⟨MvPolynomial.mem_support_iff.mpr hR,
        fun m _ => by simp [slopeWeight]⟩
  simp only [edgePoly, hface, Finset.sum_singleton, faceStep, Finsupp.zero_apply, Nat.zero_sub,
    Nat.zero_div, Polynomial.monomial_zero_left, MvPolynomial.constantCoeff_eq]

private theorem edgePoly_prod {ι : Type*} (s : Finset ι) (R : ι → MvPolynomial (Fin 2) ℂ)
    (hR : ∀ l ∈ s, R l ≠ 0) {q : ℚ} (hq : 0 < q) :
    edgePoly (∏ l ∈ s, R l) q = ∏ l ∈ s, edgePoly (R l) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using edgePoly_of_constantCoeff_ne_zero (R := 1) (by simp) hq
  | insert l s hl ih =>
    have htail : ∀ i ∈ s, R i ≠ 0 := fun i hi => hR i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hl, Finset.prod_insert hl,
      lemma_5_3_a (hR l (Finset.mem_insert_self l s)) (Finset.prod_ne_zero_iff.mpr htail) hq,
      ih htail]

private theorem edgePoly_pow {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0) (n : ℕ)
    {q : ℚ} (hq : 0 < q) : edgePoly (R ^ n) q = edgePoly R q ^ n := by
  induction n with
  | zero => simpa using edgePoly_of_constantCoeff_ne_zero (R := 1) (by simp) hq
  | succ n ih => rw [pow_succ, pow_succ, lemma_5_3_a (pow_ne_zero n hR) hR hq, ih]

private theorem nodePoly_factor_ne_zero (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) (l : Φ.ι) : nodePoly (Φ.factor l) v ≠ 0 :=
  nodePoly_ne_zero_of_steps (Φ.irreducible l).ne_zero (step_pos_of_mem_newtonTree hv)

private theorem edgePoly_nodePoly_products (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) {q : ℚ} (hq : 0 < q) :
    edgePoly (nodePoly Φ.main v) q = ∏ l, edgePoly (nodePoly (Φ.factor l) v) q ^ Φ.mult l ∧
    edgePoly (nodePoly Φ.red v) q = ∏ l, edgePoly (nodePoly (Φ.factor l) v) q := by
  have hn := nodePoly_factor_ne_zero Φ hv
  constructor
  · rw [Φ.nodePoly_main hv, edgePoly_prod _ _ (fun l _ => pow_ne_zero _ (hn l)) hq]
    exact Finset.prod_congr rfl fun l _ => edgePoly_pow (hn l) _ hq
  · rw [Φ.nodePoly_red hv, edgePoly_prod _ _ (fun l _ => hn l) hq]

private theorem mem_edgeSlopes_iff_natDegree_pos {R : MvPolynomial (Fin 2) ℂ} (hR : R ≠ 0)
    {q : ℚ} (hq : 0 < q) : q ∈ edgeSlopes R ↔ 0 < (edgePoly R q).natDegree := by
  refine ⟨edgePoly_natDegree_pos R, fun hdeg => (mem_edgeSlopes R).mpr ⟨hq, ?_⟩⟩
  rw [edgePoly_natDegree] at hdeg
  refine Finset.one_lt_card.mpr ⟨faceBase R q, faceBase_mem R hR q,
    faceTop R q, faceTop_mem R hR q, ?_⟩
  intro heq
  rw [← heq] at hdeg
  simp [faceStep] at hdeg

/-- **Theorem 5.4 (a), the edge slopes.** At every node `v` of `𝒯_red`, `P_v` and `(P_red)_v` have the
same edge slopes. -/
theorem theorem_5_4_a_slopes (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) :
    edgeSlopes (nodePoly Φ.main v) = edgeSlopes (nodePoly Φ.red v) := by
  ext q
  by_cases hq : 0 < q
  · have hn := nodePoly_factor_ne_zero Φ hv
    have hmain : nodePoly Φ.main v ≠ 0 := by
      rw [Φ.nodePoly_main hv]
      exact Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hn l)
    have hred : nodePoly Φ.red v ≠ 0 := by
      rw [Φ.nodePoly_red hv]
      exact Finset.prod_ne_zero_iff.mpr fun l _ => hn l
    have hQ (l : Φ.ι) := edgePoly_ne_zero _ (hn l) q
    obtain ⟨hm, hr⟩ := edgePoly_nodePoly_products Φ hv hq
    rw [mem_edgeSlopes_iff_natDegree_pos hmain hq, mem_edgeSlopes_iff_natDegree_pos hred hq,
      hm, hr, Polynomial.natDegree_prod _ _ (fun l _ => pow_ne_zero _ (hQ l)),
      Polynomial.natDegree_prod _ _ (fun l _ => hQ l)]
    simp only [Polynomial.natDegree_pow, Finset.sum_pos_iff, mul_pos_iff_of_pos_left
      (Nat.zero_lt_of_lt (Φ.mult_pos _))]
  · exact iff_of_false (fun h => hq (edgeSlopes_pos _ h)) (fun h => hq (edgeSlopes_pos _ h))

/-- **Theorem 5.4 (a), the roots.** At every node `v` of `𝒯_red` and for every slope `q > 0`, the edge
polynomials of slope `q` of `P_v` and of `(P_red)_v` have the same roots. -/
theorem theorem_5_4_a_roots (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) {q : ℚ} (hq : 0 < q) :
    (edgePoly (nodePoly Φ.main v) q).roots.toFinset =
      (edgePoly (nodePoly Φ.red v) q).roots.toFinset := by
  let Q (l : Φ.ι) := edgePoly (nodePoly (Φ.factor l) v) q
  have hQ (l : Φ.ι) : Q l ≠ 0 := edgePoly_ne_zero _ (nodePoly_factor_ne_zero Φ hv l) q
  have hmult (l : Φ.ι) : Φ.mult l ≠ 0 := (show 0 < Φ.mult l from Φ.mult_pos l).ne'
  obtain ⟨hm, hr⟩ := edgePoly_nodePoly_products Φ hv hq
  rw [hm, hr]
  change (∏ l, Q l ^ Φ.mult l).roots.toFinset = (∏ l, Q l).roots.toFinset
  ext c
  rw [Multiset.mem_toFinset, Multiset.mem_toFinset,
    Polynomial.mem_roots (Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hQ l)),
    Polynomial.mem_roots (Finset.prod_ne_zero_iff.mpr fun l _ => hQ l),
    Polynomial.isRoot_prod, Polynomial.isRoot_prod]
  simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, pow_eq_zero_iff']
  constructor
  · rintro ⟨l, hmem, hl, _⟩
    exact ⟨l, hmem, hl⟩
  · rintro ⟨l, hmem, hl⟩
    exact ⟨l, hmem, hl, hmult l⟩

private theorem rootMultiplicity_prod {ι : Type*} (s : Finset ι) (Q : ι → Polynomial ℂ)
    (hQ : ∀ l ∈ s, Q l ≠ 0) (c : ℂ) :
    (∏ l ∈ s, Q l).rootMultiplicity c = ∑ l ∈ s, (Q l).rootMultiplicity c := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← Polynomial.count_roots, Polynomial.roots_one]
    simp
  | insert l s hl ih =>
    have htail : ∀ i ∈ s, Q i ≠ 0 := fun i hi => hQ i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hl, Finset.sum_insert hl, Polynomial.rootMultiplicity_mul
      (mul_ne_zero (hQ l (Finset.mem_insert_self l s)) (Finset.prod_ne_zero_iff.mpr htail)), ih htail]

private theorem simpleRoot_factor (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) {q : ℚ} (hq : 0 < q) {c : ℂ}
    (hc : c ∈ simpleRoots (nodePoly Φ.red v) q) :
    ∃ l, (edgePoly (nodePoly (Φ.factor l) v) q).rootMultiplicity c = 1 ∧
      ∀ i, (edgePoly (nodePoly (Φ.factor i) v) q).IsRoot c ↔ i = l := by
  classical
  let Q (l : Φ.ι) := edgePoly (nodePoly (Φ.factor l) v) q
  have hQ (l : Φ.ι) : Q l ≠ 0 := edgePoly_ne_zero _ (nodePoly_factor_ne_zero Φ hv l) q
  have hsum : (∑ l, (Q l).rootMultiplicity c) = 1 := by
    have hc' := (Finset.mem_filter.mp hc).2
    rw [(edgePoly_nodePoly_products Φ hv hq).2,
      rootMultiplicity_prod _ _ (fun l _ => hQ l)] at hc'
    exact hc'
  have hpos : 0 < ∑ l, (Q l).rootMultiplicity c := by rw [hsum]; decide
  obtain ⟨l, hl, hlpos⟩ := Finset.sum_pos_iff.mp hpos
  have hsplit := Finset.sum_erase_add Finset.univ (fun i => (Q i).rootMultiplicity c) hl
  rw [hsum] at hsplit
  have hlone : (Q l).rootMultiplicity c = 1 := by omega
  have hrest : (∑ i ∈ Finset.univ.erase l, (Q i).rootMultiplicity c) = 0 := by omega
  refine ⟨l, hlone, fun i => (Polynomial.rootMultiplicity_pos (hQ i)).symm.trans ?_⟩
  constructor
  · intro hi
    by_contra hne
    have himem : i ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
    have hle := Finset.single_le_sum (f := fun i => (Q i).rootMultiplicity c)
      (fun i _ => Nat.zero_le _) himem
    omega
  · rintro rfl
    exact hlpos

/-- **Theorem 5.4 (a), the factor of a simple root.** At a node `v` of `𝒯_red`, for an edge slope `q`
of `P_v` and a root `c` of its edge polynomial that is simple for `(P_red)_v`, exactly one factor
`(P_l)_v` has the root `c` on the edge of slope `q`. -/
theorem theorem_5_4_a_factor (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) {q : ℚ} (hq : q ∈ edgeSlopes (nodePoly Φ.main v)) {c : ℂ}
    (hc : c ∈ simpleRoots (nodePoly Φ.red v) q) :
    ∃! l, (edgePoly (nodePoly (Φ.factor l) v) q).IsRoot c := by
  obtain ⟨l, _, hl⟩ := simpleRoot_factor Φ hv (edgeSlopes_pos _ hq) hc
  exact ⟨l, (hl l).mpr rfl, fun i hi => (hl i).mp hi⟩

/-- **Theorem 5.4 (a), the factor of a simple root, continued.** In the situation of
`theorem_5_4_a_factor`, the factor `(P_l)_v` with the root `c` is nonzero, vanishes at the origin, has
`c` as a simple root of its edge polynomial of slope `q`, and `μ^v_q(c) = μ_l`; the polynomial
`P''_{v,q,c}` is nonzero, its edge polynomial of slope `q` does not vanish at `c`, and
`P_v = (P_l)_v^{μ_l} P''_{v,q,c}`. -/
theorem theorem_5_4_a_factor_simple (Φ : Factorization P) {v : List (ℚ × ℂ)}
    (hv : v ∈ newtonTree Φ.red) {q : ℚ} (hq : q ∈ edgeSlopes (nodePoly Φ.main v)) {c : ℂ}
    (hc : c ∈ simpleRoots (nodePoly Φ.red v) q) {l : Φ.ι}
    (hl : (edgePoly (nodePoly (Φ.factor l) v) q).IsRoot c) :
    nodePoly (Φ.factor l) v ≠ 0 ∧
      MvPolynomial.constantCoeff (nodePoly (Φ.factor l) v) = 0 ∧
      (edgePoly (nodePoly (Φ.factor l) v) q).rootMultiplicity c = 1 ∧
      Φ.rootMult v q c = Φ.mult l ∧
      Φ.rootCofactor v q c ≠ 0 ∧
      (edgePoly (Φ.rootCofactor v q c) q).eval c ≠ 0 ∧
      nodePoly Φ.main v = nodePoly (Φ.factor l) v ^ Φ.mult l * Φ.rootCofactor v q c := by
  classical
  have hqpos := edgeSlopes_pos _ hq
  have hn := nodePoly_factor_ne_zero Φ hv
  obtain ⟨i, hi, hroot⟩ := simpleRoot_factor Φ hv hqpos hc
  have hli : l = i := (hroot l).mp hl
  subst i
  have hfilter : Finset.univ.filter
      (fun i => (edgePoly (nodePoly (Φ.factor i) v) q).IsRoot c) = {l} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, hroot i, true_and, Finset.mem_singleton]
  have hcofactor (i : Φ.ι) : nodePoly (Φ.factor i) v ^ Φ.mult i ≠ 0 := pow_ne_zero _ (hn i)
  refine ⟨hn l, ?_, hi, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    rw [edgePoly_of_constantCoeff_ne_zero h0 hqpos, Polynomial.IsRoot.def, Polynomial.eval_C] at hl
    exact h0 hl
  · rw [rootMult, hfilter, Finset.sum_singleton]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => hcofactor i
  · rw [rootCofactor, edgePoly_prod _ _ (fun i _ => hcofactor i) hqpos, Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i himem
    rw [edgePoly_pow (hn i) _ hqpos, Polynomial.eval_pow]
    exact pow_ne_zero _ (Finset.mem_filter.mp himem).2
  · rw [Φ.nodePoly_main hv, rootCofactor, ← Finset.prod_filter_mul_prod_filter_not _
      (fun i => (edgePoly (nodePoly (Φ.factor i) v) q).IsRoot c), hfilter, Finset.prod_singleton]

end NewtonTree.Section5
