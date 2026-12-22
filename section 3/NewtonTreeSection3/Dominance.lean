import NewtonTreeSection3.NewtonData

/-! # Section 3: dominant monomials (Step 1 of the proof of Theorem 3.2)

For a point `x` of a pair with `G(x) F(x) ≠ 0`, the monomial `G^i F^j` has the value
`i v(G(x)) + j v(F(x))`. In the multiplicative notation of the value group, with `α`, `β` standing
for the values of `G(x)` and `F(x)`, this is `monoValue α β (i, j) = α^i β^j`. The two statements of
this module hold in any linearly ordered commutative group, written multiplicatively, where `1 < α`
means a positive value:

* `dominant_region`: if `(α, β)` lies in the open slope interval with lower end `a` (that is,
  `a v(G) < v(F) < b v(G)` with `b = upperSlope P a`, the lower condition void for `a = 0` and the
  upper one for `b = ⊤`), the vertex `faceBase P a` is the only point of the support at which the
  value is minimal;
* `dominant_edge`: if `r v(F) = p v(G)` for an edge slope `q = p/r`, the value is minimal exactly on
  the face of slope `q`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section3

open Classical

variable (P : MvPolynomial (Fin 2) ℂ)
variable {Γ : Type*} [CommGroup Γ] [LinearOrder Γ] [IsOrderedMonoid Γ]

/-- The value `α^i β^j` of the monomial of exponent `m = (i, j)`, written multiplicatively. -/
def monoValue (α β : Γ) (m : Fin 2 →₀ ℕ) : Γ := α ^ m 0 * β ^ m 1

private theorem one_lt_mul_inv_iff' {x y : Γ} : 1 < y * x⁻¹ ↔ x < y := by
  rw [lt_mul_inv_iff_mul_lt, one_mul]

private theorem pow_strictMono_pos {n : ℕ} (hn : 0 < n) :
    StrictMono (fun x : Γ => x ^ n) :=
  pow_left_strictMono hn.ne'

private theorem one_lt_pow_mul_pow {A B : Γ} (hA : 1 < A) (hB : 1 < B) {u v : ℕ}
    (huv : u ≠ 0 ∨ v ≠ 0) : 1 < A ^ u * B ^ v := by
  rcases huv with hu | hv
  · have h1 : 1 < A ^ u := by
      simpa using pow_strictMono_pos (Γ := Γ) (Nat.pos_of_ne_zero hu) hA
    have h2 : 1 ≤ B ^ v := one_le_pow_of_one_le' hB.le v
    simpa using mul_lt_mul_of_lt_of_le h1 h2
  · have h1 : 1 ≤ A ^ u := one_le_pow_of_one_le' hA.le u
    have h2 : 1 < B ^ v := by
      simpa using pow_strictMono_pos (Γ := Γ) (Nat.pos_of_ne_zero hv) hB
    simpa using mul_lt_mul_of_le_of_lt h1 h2

private theorem exp_eq_of_sub_eq_zero {m V : Fin 2 →₀ ℕ}
    (h0 : (m 0 : ℤ) - (V 0 : ℤ) = 0) (h1 : (m 1 : ℤ) - (V 1 : ℤ) = 0) : m = V := by
  ext i
  fin_cases i
  · exact_mod_cast sub_eq_zero.mp h0
  · exact_mod_cast sub_eq_zero.mp h1

private theorem slopeWeight_sub_cast (q : ℚ) {m V : Fin 2 →₀ ℕ}
    (hle : slopeWeight q V ≤ slopeWeight q m) :
    ((slopeWeight q m - slopeWeight q V : ℕ) : ℤ) =
      (q.den : ℤ) * ((m 0 : ℤ) - (V 0 : ℤ)) + (q.num.natAbs : ℤ) * ((m 1 : ℤ) - (V 1 : ℤ)) := by
  rw [Nat.cast_sub hle]
  simp only [slopeWeight, Nat.cast_add, Nat.cast_mul]
  ring

private theorem rat_cross_mul_lt {a b : ℚ} (ha : 0 ≤ a) (hab : a < b) :
    b.den * a.num.natAbs < a.den * b.num.natAbs := by
  have hb : 0 ≤ b := ha.trans hab.le
  have ha_num : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr ha)]
  have hb_num : ((b.num.natAbs : ℕ) : ℚ) = (b.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hb)]
  have hdiv : (a.num : ℚ) / (a.den : ℚ) < (b.num : ℚ) / (b.den : ℚ) := by
    rwa [Rat.num_div_den, Rat.num_div_den]
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr a.pos) (Nat.cast_pos.mpr b.pos), ← ha_num, ← hb_num] at hdiv
  have hq : ((b.den * a.num.natAbs : ℕ) : ℚ) < ((a.den * b.num.natAbs : ℕ) : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hq

omit [LinearOrder Γ] [IsOrderedMonoid Γ] in
private theorem monoValue_pow_eq_of_rel {q : ℚ} {α β : Γ}
    (hrel : β ^ q.den = α ^ q.num.natAbs) (m : Fin 2 →₀ ℕ) :
    monoValue α β m ^ q.den = α ^ slopeWeight q m := by
  unfold monoValue slopeWeight
  rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (m 1) q.den, pow_mul β, hrel, ← pow_mul,
    mul_comm (m 0) q.den, ← pow_add]

/-- **Dominant monomials on a slope interval** (Step 1 of the proof of Theorem 3.2). Let `P ≠ 0`,
`a` the lower end of a slope interval and `b = upperSlope P a` its upper end. If `α, β > 1` satisfy
`a·α < β` (void for `a = 0`) and `β < b·α` (void for `b = ⊤`), written `α^p < β^r` and
`β^{r'} < α^{p'}` for `a = p/r`, `b = p'/r'`, then the vertex `faceBase P a` lies in the support and
is the only point of the support at which `α^i β^j` is minimal. -/
theorem dominant_region (hP : P ≠ 0) {a : ℚ} (ha : a ∈ regionLowers P) {α β : Γ}
    (hα : 1 < α) (hβ : 1 < β) (hlo : a = 0 ∨ α ^ a.num.natAbs < β ^ a.den)
    (hhi : ∀ b : ℚ, upperSlope P a = b → β ^ b.den < α ^ b.num.natAbs) :
    faceBase P a ∈ P.support ∧
      ∀ m ∈ P.support, m ≠ faceBase P a → monoValue α β (faceBase P a) < monoValue α β m := by
  set V := faceBase P a
  have hVF : V ∈ newtonFace P a := faceBase_mem P hP a
  refine ⟨newtonFace_subset P a hVF, fun m hm hne => ?_⟩
  have hlo' : α ^ a.num.natAbs < β ^ a.den := by
    rcases hlo with rfl | hlt
    · simpa using hβ
    · exact hlt
  have hB : 1 < β ^ a.den * (α ^ a.num.natAbs)⁻¹ := one_lt_mul_inv_iff'.mpr hlo'
  set x : ℤ := (m 0 : ℤ) - (V 0 : ℤ)
  set y : ℤ := (m 1 : ℤ) - (V 1 : ℤ)
  set X : Γ := α ^ x * β ^ y
  have hratio : monoValue α β m * (monoValue α β V)⁻¹ = X := by
    simp only [monoValue, X, x, y, zpow_sub, zpow_natCast, mul_inv]
    exact mul_mul_mul_comm _ _ _ _
  suffices hX : 1 < X by
    rw [← hratio] at hX
    exact one_lt_mul_inv_iff'.mp hX
  have hle_a : slopeWeight a V ≤ slopeWeight a m := slopeWeight_le_of_mem_newtonFace P hVF hm
  set u : ℕ := slopeWeight a m - slopeWeight a V
  have hu : (u : ℤ) = (a.den : ℤ) * x + (a.num.natAbs : ℤ) * y :=
    slopeWeight_sub_cast a hle_a
  cases hup : upperSlope P a with
  | top =>
    have hle1 : V 1 ≤ m 1 := (faceBase_top P ha hup hm).1
    set v : ℕ := m 1 - V 1
    have hv : (v : ℤ) = y := by
      dsimp only [v, y]
      exact Nat.cast_sub hle1
    have hx_eq : x * (a.den : ℤ) = (u : ℤ) + -(a.num.natAbs : ℤ) * (v : ℤ) := by
      rw [hu, hv]; ring
    have hy_eq : y * (a.den : ℤ) = (a.den : ℤ) * (v : ℤ) := by
      rw [hv]; ring
    have hpow : X ^ a.den = α ^ u * (β ^ a.den * (α ^ a.num.natAbs)⁻¹) ^ v := by
      have h1 : X ^ a.den = α ^ (x * (a.den : ℤ)) * β ^ (y * (a.den : ℤ)) := by
        dsimp only [X]
        rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul]
      have h2 : α ^ u * (β ^ a.den * (α ^ a.num.natAbs)⁻¹) ^ v =
          α ^ ((u : ℤ) + -(a.num.natAbs : ℤ) * (v : ℤ)) * β ^ ((a.den : ℤ) * (v : ℤ)) := by
        rw [← zpow_natCast α u, ← zpow_natCast _ v, ← zpow_natCast β a.den,
          ← zpow_natCast α a.num.natAbs, ← zpow_neg, mul_zpow, ← zpow_mul, ← zpow_mul,
          mul_left_comm, ← zpow_add, mul_comm (α ^ _)]
      rw [h1, h2, hx_eq, hy_eq]
    have huv : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨hu0, hv0⟩ := hboth
      have hy0 : y = 0 := by rw [← hv, hv0]; rfl
      have hx0 : x = 0 := by
        have hxd : x * (a.den : ℤ) = 0 := by rw [hx_eq, hu0, hv0]; simp
        exact (mul_eq_zero.mp hxd).resolve_right (Int.natCast_ne_zero.mpr a.den_nz)
      exact hne (exp_eq_of_sub_eq_zero hx0 hy0)
    have hXpow : 1 < X ^ a.den := by
      rw [hpow]
      exact one_lt_pow_mul_pow hα hB huv
    exact (pow_strictMono_pos a.pos).lt_iff_lt.mp (by simpa using hXpow)
  | coe b =>
    obtain ⟨_, hab⟩ := upperSlope_mem P hup
    have hhi' : β ^ b.den < α ^ b.num.natAbs := hhi b hup
    have hA : 1 < α ^ b.num.natAbs * (β ^ b.den)⁻¹ := one_lt_mul_inv_iff'.mpr hhi'
    have hVb : V ∈ newtonFace P b := by
      have htop : faceTop P b = V := faceTop_upperSlope P ha hup
      rw [← htop]
      exact faceTop_mem P hP b
    have hle_b : slopeWeight b V ≤ slopeWeight b m := slopeWeight_le_of_mem_newtonFace P hVb hm
    set u' : ℕ := slopeWeight b m - slopeWeight b V
    have hu' : (u' : ℤ) = (b.den : ℤ) * x + (b.num.natAbs : ℤ) * y :=
      slopeWeight_sub_cast b hle_b
    have hcross : b.den * a.num.natAbs < a.den * b.num.natAbs :=
      rat_cross_mul_lt (regionLowers_nonneg P ha) hab
    set D : ℕ := a.den * b.num.natAbs - b.den * a.num.natAbs
    have hDpos : 0 < D := Nat.sub_pos_of_lt hcross
    have hD : (D : ℤ) = (a.den : ℤ) * (b.num.natAbs : ℤ) - (b.den : ℤ) * (a.num.natAbs : ℤ) := by
      dsimp only [D]
      rw [Nat.cast_sub hcross.le, Nat.cast_mul, Nat.cast_mul]
    have hx_eq : x * (D : ℤ) = (b.num.natAbs : ℤ) * (u : ℤ) + -(a.num.natAbs : ℤ) * (u' : ℤ) := by
      rw [hD, hu, hu']; ring
    have hy_eq : y * (D : ℤ) = -(b.den : ℤ) * (u : ℤ) + (a.den : ℤ) * (u' : ℤ) := by
      rw [hD, hu, hu']; ring
    have hpow : X ^ D =
        (α ^ b.num.natAbs * (β ^ b.den)⁻¹) ^ u * (β ^ a.den * (α ^ a.num.natAbs)⁻¹) ^ u' := by
      have h1 : X ^ D = α ^ (x * (D : ℤ)) * β ^ (y * (D : ℤ)) := by
        dsimp only [X]
        rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul]
      have h2 : (α ^ b.num.natAbs * (β ^ b.den)⁻¹) ^ u *
            (β ^ a.den * (α ^ a.num.natAbs)⁻¹) ^ u' =
          α ^ ((b.num.natAbs : ℤ) * (u : ℤ) + -(a.num.natAbs : ℤ) * (u' : ℤ)) *
            β ^ (-(b.den : ℤ) * (u : ℤ) + (a.den : ℤ) * (u' : ℤ)) := by
        rw [← zpow_natCast _ u, ← zpow_natCast _ u',
          ← zpow_natCast α b.num.natAbs, ← zpow_natCast β b.den, ← zpow_neg,
          ← zpow_natCast β a.den, ← zpow_natCast α a.num.natAbs, ← zpow_neg,
          mul_zpow, mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
          mul_comm (β ^ ((a.den : ℤ) * (u' : ℤ))), mul_mul_mul_comm, ← zpow_add, ← zpow_add]
      rw [h1, h2, hx_eq, hy_eq]
    have huv : u ≠ 0 ∨ u' ≠ 0 := by
      by_contra hboth
      push Not at hboth
      obtain ⟨hu0, hu'0⟩ := hboth
      have hDne : (D : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hDpos.ne'
      have hx0 : x = 0 := by
        have hxd : x * (D : ℤ) = 0 := by rw [hx_eq, hu0, hu'0]; simp
        exact (mul_eq_zero.mp hxd).resolve_right hDne
      have hy0 : y = 0 := by
        have hyd : y * (D : ℤ) = 0 := by rw [hy_eq, hu0, hu'0]; simp
        exact (mul_eq_zero.mp hyd).resolve_right hDne
      exact hne (exp_eq_of_sub_eq_zero hx0 hy0)
    have hXpow : 1 < X ^ D := by
      rw [hpow]
      exact one_lt_pow_mul_pow hA hB huv
    exact (pow_strictMono_pos hDpos).lt_iff_lt.mp (by simpa using hXpow)

/-- **Dominant monomials on an edge** (Step 1 of the proof of Theorem 3.2). For an edge slope
`q = p/r` and `α > 1`, `β` with `β^r = α^p` (that is, `r v(F) = p v(G)`), the value `α^i β^j` takes
its least value on the support exactly at the points of the face of slope `q`. -/
theorem dominant_edge {q : ℚ} (hq : q ∈ edgeSlopes P) {α β : Γ} (hα : 1 < α)
    (hrel : β ^ q.den = α ^ q.num.natAbs) :
    faceBase P q ∈ newtonFace P q ∧
      ∀ m ∈ P.support,
        (m ∈ newtonFace P q → monoValue α β m = monoValue α β (faceBase P q)) ∧
          (m ∉ newtonFace P q → monoValue α β (faceBase P q) < monoValue α β m) := by
  have hcard : 1 < (newtonFace P q).card := ((mem_edgeSlopes P).mp hq).2
  obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hcard)
  have hP : P ≠ 0 := MvPolynomial.support_nonempty.mp ⟨m₀, newtonFace_subset P q hm₀⟩
  set V := faceBase P q
  have hVF : V ∈ newtonFace P q := faceBase_mem P hP q
  refine ⟨hVF, fun m hm => ⟨fun hmF => ?_, fun hmNotF => ?_⟩⟩
  · have hw : slopeWeight q m = slopeWeight q V :=
      le_antisymm
        (slopeWeight_le_of_mem_newtonFace P hmF (newtonFace_subset P q hVF))
        (slopeWeight_le_of_mem_newtonFace P hVF hm)
    apply (pow_strictMono_pos (Γ := Γ) q.pos).injective
    dsimp only
    rw [monoValue_pow_eq_of_rel hrel, monoValue_pow_eq_of_rel hrel, hw]
  · have hle : slopeWeight q V ≤ slopeWeight q m :=
      slopeWeight_le_of_mem_newtonFace P hVF hm
    have hlt : slopeWeight q V < slopeWeight q m := by
      apply lt_of_le_of_ne hle
      intro heq
      apply hmNotF
      exact Finset.mem_filter.mpr ⟨hm, fun m' hm' => heq ▸ slopeWeight_le_of_mem_newtonFace P hVF hm'⟩
    apply (pow_strictMono_pos (Γ := Γ) q.pos).lt_iff_lt.mp
    rw [monoValue_pow_eq_of_rel hrel, monoValue_pow_eq_of_rel hrel]
    exact pow_lt_pow_right' hα hlt

end NewtonTree.Section3
