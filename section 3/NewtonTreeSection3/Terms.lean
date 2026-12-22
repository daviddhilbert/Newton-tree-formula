import NewtonTreeSection3.NewtonDefs

/-! # Section 3: regions and terms (Definition 3.1)

For a pair `(A, G, F)` and a complex polynomial `P` in two variables, with `h = P(G, F)`
(`compMap P G F`) and the slope-indexed Newton data of `NewtonData`:

* `newtonRegion A G F a b`: the region of the open slope interval `(a, b)`, `0 ≤ a`, `b ∈ ℚ ∪ {⊤}`:
  the points with `GF ≠ 0` and `a v(G) < v(F) < b v(G)`, the lower condition void for `a = 0` and the
  upper one for `b = ⊤`, together with `Z_F ∖ Z_G` when `b = ⊤` and `Z_G ∖ Z_F` when `a = 0`. With
  `v(0) = ∞` this is the set of points not in `Z_G ∩ Z_F` that satisfy the two strict inequalities,
  written `v(G^p) < v(F^r)` for `a = p/r` and `v(F^{r'}) < v(G^{p'})` for `b = p'/r'`. The region
  `R_κ` of the paper is `newtonRegion A G F q_{κ+1} q_κ`.
* `edgeSliceSet q m`: the set of `(v(G), v(F)) ∈ Γ²` with `r v(F) = p v(G)` and `i v(G) + j v(F) = 1`,
  for `q = p/r` and `m = (i, j)`; with `m = V_{κ−1}` it cuts out the slice `Σ_κ` of `E_κ`.
* `edgeRootDomain A G F P q`: the points with `GF ≠ 0` at which the residue of `U = F^r/G^p` is a
  root of the edge polynomial, that is, `rv(U(x)) = rv(c)` for a complex root `c` of `Q_q` (the roots
  of `Q_q` in the residue field are complex, since `ℂ` is algebraically closed).

**Definition 3.1** (the terms):

* `vertexTerm A G F P a = T_κ = 𝒮_{G^{i_κ} F^{j_κ}}([R_κ])`, for the slope interval with lower end
  `a = q_{κ+1}` and vertex `V_κ = faceBase P a`;
* `edgePsiDot A G F P q = Ψ̇_κ = 𝒮_h([Σ_κ])` and
  `edgePsiDdot A G F P q = Ψ̈_κ = Vol({x ∈ Σ_κ : Q_κ(res(U_κ(x))) = 0})`, for an edge slope `q = q_κ`;
* `edgeContactClass A G F P q c = C_κ(c) = 𝒮_h([A ∩ {GF ≠ 0, v(U_κ − c) > 0}])` (written with [TS]
  `contactSet`, which is the same set for `c ≠ 0`, see `mem_contactSet_iff`),
  `edgeContactTerm A G F P q c = K_κ(c) = C_κ(c) + D^A_{q_κ}(c)` and
  `edgeContactSum A G F P q = K_κ = ∑_c K_κ(c)`, the sum over the distinct roots of `Q_κ`. -/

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

/-- The monomial `X₀^i X₁^j` of exponent `m = (i, j)`; composed with a pair it is `G^i F^j`. -/
def monoPoly (m : Fin 2 →₀ ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1

variable {n : ℕ} (A : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0))
  (G F : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
  (P : MvPolynomial (Fin 2) ℂ)

/-! ## The regions -/

private theorem powLt_definable
    (h₁ h₂ : GammaGroundMap A (GammaGroundDefSet.univ ambient.hc C_base (rawVFSpace (M := 𝕌) 1)))
    (p q : ℕ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧
        Values.vfValueHom ((h₁ y).val 0 ^ p) < Values.vfValueHom ((h₂ y).val 0 ^ q)} := by
  apply (regionLt_definable A (powMap h₁ p) (powMap h₂ q) 1 1).congr
  intro x
  change (∃ y : A, y.val = x ∧
      Values.vfValueHom (((h₁ y).val 0 ^ p) ^ (1 : ℕ)) <
        Values.vfValueHom (((h₂ y).val 0 ^ q) ^ (1 : ℕ))) ↔ _
  simp only [pow_one]
  rfl

/-- The region of a slope interval is definable over `ℂ`. -/
theorem newtonRegion_definable (a : ℚ) (b : WithTop ℚ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧ ¬((G y).val 0 = 0 ∧ (F y).val 0 = 0) ∧
        (a = 0 ∨ Values.vfValueHom ((G y).val 0 ^ a.num.natAbs) <
          Values.vfValueHom ((F y).val 0 ^ a.den)) ∧
        ∀ r : ℚ, b = r → Values.vfValueHom ((F y).val 0 ^ r.den) <
          Values.vfValueHom ((G y).val 0 ^ r.num.natAbs)} := by
  have hnotboth : GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧ ¬((G y).val 0 = 0 ∧ (F y).val 0 = 0)} := by
    apply (A.definable.inter ((zeroLocusC_definable A G).inter (zeroLocusC_definable A F)).compl).congr
    intro x
    constructor
    · rintro ⟨hx, hnot⟩
      exact ⟨⟨x, hx⟩, rfl, fun ⟨hG, hF⟩ => hnot ⟨⟨⟨x, hx⟩, rfl, hG⟩, ⟨⟨x, hx⟩, rfl, hF⟩⟩⟩
    · rintro ⟨y, rfl, hnot⟩
      refine ⟨y.property, ?_⟩
      rintro ⟨⟨y₁, hy₁, hG⟩, ⟨y₂, hy₂, hF⟩⟩
      have h1 : y₁ = y := Subtype.ext hy₁
      have h2 : y₂ = y := Subtype.ext hy₂
      exact hnot ⟨h1 ▸ hG, h2 ▸ hF⟩
  have hlower : GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧
        (a = 0 ∨ Values.vfValueHom ((G y).val 0 ^ a.num.natAbs) <
          Values.vfValueHom ((F y).val 0 ^ a.den))} := by
    by_cases ha : a = 0
    · apply A.definable.congr
      intro x
      exact ⟨fun hx => ⟨⟨x, hx⟩, rfl, Or.inl ha⟩, fun ⟨y, hy, _⟩ => hy ▸ y.property⟩
    · apply (powLt_definable A G F a.num.natAbs a.den).congr
      intro x
      constructor
      · rintro ⟨y, hy, hlt⟩
        exact ⟨y, hy, Or.inr hlt⟩
      · rintro ⟨y, hy, h0 | hlt⟩
        · exact absurd h0 ha
        · exact ⟨y, hy, hlt⟩
  have hupper : GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ y : A, y.val = x ∧
        ∀ r : ℚ, b = r → Values.vfValueHom ((F y).val 0 ^ r.den) <
          Values.vfValueHom ((G y).val 0 ^ r.num.natAbs)} := by
    cases b with
    | top =>
      apply A.definable.congr
      intro x
      exact ⟨fun hx => ⟨⟨x, hx⟩, rfl, fun _ hr => absurd hr WithTop.top_ne_coe⟩,
        fun ⟨y, hy, _⟩ => hy ▸ y.property⟩
    | coe r =>
      apply (powLt_definable A F G r.den r.num.natAbs).congr
      intro x
      constructor
      · rintro ⟨y, hy, hlt⟩
        refine ⟨y, hy, fun r' hr' => ?_⟩
        have hrr' : r = r' := WithTop.coe_eq_coe.mp hr'
        exact hrr' ▸ hlt
      · rintro ⟨y, hy, hall⟩
        exact ⟨y, hy, hall r rfl⟩
  apply ((hnotboth.inter hlower).inter hupper).congr
  intro x
  constructor
  · rintro ⟨⟨⟨y, rfl, h1⟩, ⟨y₂, hy₂, h2⟩⟩, ⟨y₃, hy₃, h3⟩⟩
    have h2eq : y₂ = y := Subtype.ext hy₂
    have h3eq : y₃ = y := Subtype.ext hy₃
    exact ⟨y, rfl, h1, h2eq ▸ h2, h3eq ▸ h3⟩
  · rintro ⟨y, rfl, h1, h2, h3⟩
    exact ⟨⟨⟨y, rfl, h1⟩, ⟨y, rfl, h2⟩⟩, ⟨y, rfl, h3⟩⟩

/-- The region of the open slope interval `(a, b)`, `a ≥ 0`, `b ∈ ℚ ∪ {⊤}`: the points `x ∈ A` not in
`Z_G ∩ Z_F` with `a v(G(x)) < v(F(x))` (void for `a = 0`) and `v(F(x)) < b v(G(x))` (void for
`b = ⊤`), with `v(0) = ∞`. For `a > 0` and `b < ⊤` these are points with `GF ≠ 0`; the region
contains `Z_F ∖ Z_G` exactly when `b = ⊤`, and `Z_G ∖ Z_F` exactly when `a = 0`. -/
def newtonRegion (a : ℚ) (b : WithTop ℚ) :
    GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ y : A, y.val = x ∧ ¬((G y).val 0 = 0 ∧ (F y).val 0 = 0) ∧
    (a = 0 ∨ Values.vfValueHom ((G y).val 0 ^ a.num.natAbs) <
      Values.vfValueHom ((F y).val 0 ^ a.den)) ∧
    ∀ r : ℚ, b = r → Values.vfValueHom ((F y).val 0 ^ r.den) <
      Values.vfValueHom ((G y).val 0 ^ r.num.natAbs)}
  definable := newtonRegion_definable A G F a b

theorem newtonRegion_subset (a : ℚ) (b : WithTop ℚ) :
    (newtonRegion A G F a b).carrier ⊆ A.carrier := by
  rintro _ ⟨y, rfl, _⟩
  exact y.property

/-! ## The edge slices -/

/-- The set of `t = (v(G), v(F)) ∈ Γ²` with `r v(F) = p v(G)` and `i v(G) + j v(F) = 1`, for
`q = p/r` in lowest terms and `m = (i, j)` (in the multiplicative notation of `Γ`:
`t₁^r = t₀^p` and `t₀^i t₁^j = 1`, the value of `t`). -/
def edgeSliceSet (q : ℚ) (m : Fin 2 →₀ ℕ) : Set (Fin 2 → GammaU) :=
  {t | t 1 ^ q.den = t 0 ^ q.num.natAbs ∧ t 0 ^ m 0 * t 1 ^ m 1 = ratVal 1}

private theorem ratVal_neg (q : ℚ) : ratVal (-q) = (ratVal q)⁻¹ := by
  have h := DiamondIntegral.Section8.Truncation.qpow_add' ambient q (-q)
  rw [add_neg_cancel, DiamondIntegral.Section8.Hm.qpow_zero' ambient] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem isRationalPolyhedralSet_edgeSliceSet (q : ℚ) (m : Fin 2 →₀ ℕ) :
    IsRationalPolyhedralSet (edgeSliceSet q m) := by
  have hzero : ratVal 0 = 1 := DiamondIntegral.Section8.Hm.qpow_zero' ambient
  have hneg : ratVal (-1) = (ratVal 1)⁻¹ := ratVal_neg 1
  refine ⟨4,
    ![![-(q.num.natAbs : ℤ), (q.den : ℤ)],
      ![(q.num.natAbs : ℤ), -(q.den : ℤ)],
      ![(m 0 : ℤ), (m 1 : ℤ)],
      ![-(m 0 : ℤ), -(m 1 : ℤ)] ],
    ![0, 0, 1, -1],
    fun b => b 0 && b 1 && b 2 && b 3, ?_⟩
  ext t
  simp only [edgeSliceSet, ratHalfspace, monomial, Set.mem_ofPred_eq, Fin.prod_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Bool.and_eq_true,
    decide_eq_true_eq, hzero, hneg, zpow_neg, zpow_natCast]
  have h0 : (t 0 ^ q.num.natAbs)⁻¹ * t 1 ^ q.den ≤ 1 ↔ t 1 ^ q.den ≤ t 0 ^ q.num.natAbs := by
    rw [inv_mul_le_iff_le_mul, mul_one]
  have h1 : t 0 ^ q.num.natAbs * (t 1 ^ q.den)⁻¹ ≤ 1 ↔ t 0 ^ q.num.natAbs ≤ t 1 ^ q.den := by
    rw [mul_inv_le_iff_le_mul, one_mul]
  have h3 : (t 0 ^ m 0)⁻¹ * (t 1 ^ m 1)⁻¹ ≤ (ratVal 1)⁻¹ ↔ ratVal 1 ≤ t 0 ^ m 0 * t 1 ^ m 1 := by
    rw [← mul_inv, inv_le_inv_iff]
  rw [h0, h1, h3]
  exact ⟨fun ⟨he1, he2⟩ => ⟨⟨⟨he1.le, he1.ge⟩, he2.le⟩, he2.ge⟩,
    fun ⟨⟨⟨h1l, h1g⟩, h2l⟩, h2g⟩ => ⟨le_antisymm h1l h1g, le_antisymm h2l h2g⟩⟩

private theorem finset_bUnion_definable {α : Type*} (s : Finset α)
    (D : α → Set (rawMixedSpace (M := 𝕌) n 0).Carrier)
    (hD : ∀ c ∈ s, GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) (D c)) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ c ∈ s, x ∈ D c} := by
  induction s using Finset.induction_on with
  | empty =>
    apply (GammaGroundDefSet.univ ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)).definable.compl.congr
    intro x
    exact ⟨fun hx => absurd (Set.mem_univ x) hx, fun ⟨_, hc, _⟩ => absurd hc (Finset.notMem_empty _)⟩
  | insert c s _ ih =>
    have hc := hD c (Finset.mem_insert_self c s)
    have hs := ih (fun c' hc' => hD c' (Finset.mem_insert_of_mem hc'))
    apply (hc.union hs).congr
    intro x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert, exists_eq_or_imp]

/-- The set of points with `GF ≠ 0` at which `rv(U(x)) = rv(c)` for a complex root `c` of the edge
polynomial of slope `q = p/r`, where `U = F^r/G^p`: the points where `Q_q(res(U(x))) = 0`. -/
theorem edgeRootDomain_definable (q : ℚ) :
    GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ a : A, a.val = x ∧ (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
        ∃ c ∈ (edgePoly P q).roots, rvU ((ratioMap A G F q a).val 0) = rvU (cVF c)} := by
  have hunion : GammaGroundDefinable ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0)
      {x | ∃ c ∈ (edgePoly P q).roots.toFinset, x ∈ (radialDomain A G F q c).carrier} :=
    finset_bUnion_definable (edgePoly P q).roots.toFinset
      (fun c => (radialDomain A G F q c).carrier)
      (fun c _ => radialDomain_definable A G F q c)
  apply hunion.congr
  intro x
  constructor
  · rintro ⟨c, hc, a, ha, hG, hF, hrv⟩
    exact ⟨a, ha, hG, hF, c, Multiset.mem_toFinset.mp hc, hrv⟩
  · rintro ⟨a, ha, hG, hF, c, hc, hrv⟩
    exact ⟨c, Multiset.mem_toFinset.mpr hc, a, ha, hG, hF, hrv⟩

/-- The points `x ∈ A` with `GF ≠ 0` and `Q_q(res(U(x))) = 0`, `U = F^r/G^p`: the residue of `U(x)`
is a (complex) root `c` of the edge polynomial, that is, `rv(U(x)) = rv(c)`. -/
def edgeRootDomain (q : ℚ) : GammaGroundDefSet ambient.hc C_base (rawMixedSpace (M := 𝕌) n 0) where
  carrier := {x | ∃ a : A, a.val = x ∧ (G a).val 0 ≠ 0 ∧ (F a).val 0 ≠ 0 ∧
    ∃ c ∈ (edgePoly P q).roots, rvU ((ratioMap A G F q a).val 0) = rvU (cVF c)}
  definable := edgeRootDomain_definable A G F P q

/-- The part of the slice `Σ_q` where `Q_q(res(U)) = 0`. -/
def edgeRootSet (q : ℚ) : GammaGroundDefSet ambient.hc S0_base (rawMixedSpace (M := 𝕌) n 0) :=
  (valueRestrictTuple (setCToS0 A) (mapCToS0 (pairMap G F)) (edgeSliceSet q (faceBase P q))
    (isRationalPolyhedralSet_edgeSliceSet q (faceBase P q))).inter
    (setCToS0 (edgeRootDomain A G F P q))

/-! ## Definition 3.1 -/

/-- **Definition 3.1, the vertex terms.** For the slope interval with lower end `a = q_{κ+1}` (and
upper end `upperSlope P a = q_κ`) and its vertex `V_κ = (i_κ, j_κ) = faceBase P a`,
`T_κ = 𝒮_{G^{i_κ} F^{j_κ}}([R_κ])`. -/
def vertexTerm (a : ℚ) : KMuHatVar :=
  milnorOnSub A (compMap (monoPoly (faceBase P a)) G F) (newtonRegion A G F a (upperSlope P a))
    (newtonRegion_subset A G F a (upperSlope P a))

/-- **Definition 3.1, the edge term `Ψ̇`.** For an edge slope `q = q_κ`, `Ψ̇_κ = 𝒮_h([Σ_κ])`, with
`h = P(G, F)` and `Σ_κ = {x ∈ A : GF ≠ 0, r v(F) = p v(G), i_{κ−1} v(G) + j_{κ−1} v(F) = 1}`. -/
def edgePsiDot (q : ℚ) : KMuHatVar :=
  milnorOnValuesTuple (setCToS0 A) (mapCToS0 (compMap P G F)) (mapCToS0 (pairMap G F))
    (edgeSliceSet q (faceBase P q)) (isRationalPolyhedralSet_edgeSliceSet q (faceBase P q))

/-- **Definition 3.1, the edge term `Ψ̈`.** For an edge slope `q = q_κ`,
`Ψ̈_κ = Vol({x ∈ Σ_κ : Q_κ(res(U_κ(x))) = 0})`. -/
def edgePsiDdot (q : ℚ) : KMuHatVar :=
  VolObj (vfSetObject (mixedToS (edgeRootSet A G F P q)))

/-- For `c ≠ 0`, the set [TS] `contactSet A G F q c = {G ≠ 0, v(U − c) > 0}` is the set
`A ∩ {GF ≠ 0, v(U − c) > 0}` of Definition 3.1. -/
theorem mem_contactSet_iff (q : ℚ) {c : ℂ} (hc : c ≠ 0) (x : A) :
    x.val ∈ (contactSet A G F q c).carrier ↔
      (G x).val 0 ≠ 0 ∧ (F x).val 0 ≠ 0 ∧
        1 < Values.vfValueHom ((ratioMap A G F q x).val 0 - cVF c) := by
  constructor
  · rintro ⟨a, ha, hGa, hlt⟩
    have heq : a = x := Subtype.ext ha
    rw [heq] at hGa hlt
    refine ⟨hGa, ?_, hlt⟩
    intro hF0
    have hratio : (ratioMap A G F q x).val 0 = 0 := by
      change (F x).val 0 ^ q.den * ((G x).val 0 ^ q.num.natAbs)⁻¹ = 0
      rw [hF0, zero_pow q.den_nz, zero_mul]
    rw [hratio, zero_sub] at hlt
    have hneg : -cVF c = cVF (-c) := (map_neg (ambientComplexFieldHom ambient.e) c).symm
    rw [hneg, DiamondIntegral.Section8.Milnor.complex_value ambient (-c) (neg_ne_zero.mpr hc)] at hlt
    exact lt_irrefl 1 hlt
  · rintro ⟨hG, _, hlt⟩
    exact ⟨x, rfl, hG, hlt⟩

/-- **Definition 3.1, the contact classes.** For an edge slope `q = q_κ` and a root `c` of `Q_κ`,
`C_κ(c) = 𝒮_h([A ∩ {GF ≠ 0, v(U_κ − c) > 0}])`, with `h = P(G, F)`. -/
def edgeContactClass (q : ℚ) (c : ℂ) : KMuHatVar :=
  milnorOnSub A (compMap P G F) (contactSet A G F q c) (contactSet_subset A G F q c)

/-- **Definition 3.1, the contact terms.** `K_κ(c) = C_κ(c) + D^A_{q_κ}(c)`. -/
def edgeContactTerm (q : ℚ) (c : ℂ) : KMuHatVar :=
  edgeContactClass A G F P q c + radialClass A G F q c

/-- **Definition 3.1, the contact term of an edge.** `K_κ = ∑_c K_κ(c)`, the sum over the distinct
roots of the edge polynomial `Q_κ`. -/
def edgeContactSum (q : ℚ) : KMuHatVar :=
  ∑ c ∈ (edgePoly P q).roots.toFinset, edgeContactTerm A G F P q c

end NewtonTree.Section3
