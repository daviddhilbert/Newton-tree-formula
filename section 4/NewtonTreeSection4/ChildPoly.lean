import NewtonTreeSection3
import NewtonTreeSection4.Bezout

/-! # Section 4: the polynomial of the Newton substitution

For a complex polynomial `P = ∑_{(i, j) ∈ S} c_{ij} G^i F^j` (`P : MvPolynomial (Fin 2) ℂ`, an
exponent `m : Fin 2 →₀ ℕ` standing for `(i, j) = (m 0, m 1)`), a slope `q = p/r` in lowest terms with
the Bezout pair `(a_0, b_0)` of Convention 4.1, and `c ∈ ℂ`:

* `uExp q m = j a_0 − i b_0`, the exponent of `U` in `G^i F^j = F_1^{ir + jp} U^{j a_0 − i b_0}`;
* `childShift P q = k_0`, the least `j a_0 − i b_0` over the support `S` (`0` for `P = 0`);
* `childPoly P q c = P_1`, the polynomial
  `c^{k_0} ∑_{(i, j) ∈ S} c_{ij} X_1^{ir + jp} (c + X_0)^{j a_0 − i b_0 − k_0}`
  in the variables `X_0 = G_1` and `X_1 = F_1` (the exponents `j a_0 − i b_0 − k_0` are nonnegative);
* `childPoly_eval`: the algebraic identity behind Lemma 4.2 (b), in any field: for `u, w ≠ 0`,
  `P(w^r u^{−b_0}, w^p u^{a_0}) = (u/c)^{k_0} P_1(u − c, w)`; `childPoly_eval_units`, the same identity
  over any commutative ring, for units `u`, `w`.

The algebraic part (c) of Lemma 4.2 is in `ChildNewton`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace NewtonTree.Section4

open Classical
open NewtonTree.Section3

variable (P : MvPolynomial (Fin 2) ℂ)

/-- The exponent `j a_0 − i b_0` of `U` attached to the exponent `m = (i, j)` and the slope `q`. -/
def uExp (q : ℚ) (m : Fin 2 →₀ ℕ) : ℤ := (m 1 : ℤ) * slopeA q - (m 0 : ℤ) * slopeB q

/-- The integer `k_0 = min_{(i, j) ∈ S} (j a_0 − i b_0)` of Lemma 4.2 (`0` when `P = 0`). -/
def childShift (q : ℚ) : ℤ :=
  if h : P.support.Nonempty then P.support.inf' h (uExp q) else 0

/-- The polynomial `P_1 = c^{k_0} ∑_{(i, j) ∈ S} c_{ij} X_1^{ir + jp} (c + X_0)^{j a_0 − i b_0 − k_0}`
of Lemma 4.2, in the variables `X_0 = G_1`, `X_1 = F_1` (`ir + jp = slopeWeight q (i, j)`; the
exponents `j a_0 − i b_0 − k_0` are nonnegative by the choice of `k_0`). -/
def childPoly (q : ℚ) (c : ℂ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (c ^ childShift P q) *
    ∑ m ∈ P.support, MvPolynomial.C (P.coeff m) * MvPolynomial.X 1 ^ slopeWeight q m *
      (MvPolynomial.C c + MvPolynomial.X 0) ^ (uExp q m - childShift P q).toNat

/-- The exponents `j a_0 − i b_0 − k_0` in the definition of `P_1` are nonnegative. -/
theorem childShift_le {q : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) :
    childShift P q ≤ uExp q m := by
  have hne : P.support.Nonempty := ⟨m, hm⟩
  unfold childShift
  split_ifs
  exact Finset.inf'_le _ hm

/-- In the group of units, `(w^r u^{−b_0})^i (w^p u^{a_0})^j = w^{ir + jp} u^{j a_0 − i b_0}`. -/
private theorem units_monomial {R : Type*} [CommRing R] (u w : Rˣ) (q : ℚ) (m : Fin 2 →₀ ℕ) :
    ((w ^ q.den * u ^ (-slopeB q)) ^ m 0 * (w ^ q.num.natAbs * u ^ (slopeA q : ℤ)) ^ m 1 : Rˣ) =
      w ^ slopeWeight q m * u ^ uExp q m := by
  unfold slopeWeight uExp
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← zpow_natCast (u ^ (-slopeB q)) (m 0), ← zpow_mul,
    ← zpow_natCast (u ^ (slopeA q : ℤ)) (m 1), ← zpow_mul, pow_add, mul_mul_mul_comm, ← zpow_add]
  congr 2
  ring

/-- The identity of `childPoly_eval` over any commutative ring `R` with a ring map `φ` from `ℂ`, for
units `u`, `w` of `R` and a unit `γ` with `γ = φ(c)`:
`P(w^r u^{−b_0}, w^p u^{a_0}) = (u γ^{−1})^{k_0} P_1(u − φ(c), w)` (integer powers in the group of
units). -/
theorem childPoly_eval_units {R : Type*} [CommRing R] (φ : ℂ →+* R) (q : ℚ) (c : ℂ)
    (u w γ : Rˣ) (hγ : (γ : R) = φ c) :
    MvPolynomial.eval₂ φ
        ![((w ^ q.den * u ^ (-slopeB q) : Rˣ) : R), ((w ^ q.num.natAbs * u ^ (slopeA q : ℤ) : Rˣ) : R)]
        P =
      (((u * γ⁻¹) ^ childShift P q : Rˣ) : R) *
        MvPolynomial.eval₂ φ ![(u : R) - φ c, (w : R)] (childPoly P q c) := by
  by_cases hc : c = 0
  · have h0 : (γ : R) = 0 := by rw [hγ, hc, map_zero]
    have h01 : (0 : R) = 1 := by
      have h := γ.mul_inv
      rwa [h0, zero_mul] at h
    have : Subsingleton R := subsingleton_of_zero_eq_one h01
    exact Subsingleton.elim _ _
  set cu : ℂˣ := Units.mk0 c hc with hcu
  have hmap : Units.map φ.toMonoidHom cu = γ := Units.ext (by simp [cu, hγ])
  have hcz : φ (c ^ childShift P q) = ((γ ^ childShift P q : Rˣ) : R) := by
    have h1 : c ^ childShift P q = ((cu ^ childShift P q : ℂˣ) : ℂ) := by
      rw [Units.val_zpow_eq_zpow_val, hcu, Units.val_mk0]
    rw [h1, ← hmap, ← map_zpow, Units.coe_map]
    rfl
  conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
  unfold childPoly
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, MvPolynomial.eval₂_add, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hcz, add_sub_cancel, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    units_monomial u w q m]
  have ht : (u : R) ^ (uExp q m - childShift P q).toNat =
      ((u ^ (uExp q m - childShift P q) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast,
      Int.toNat_of_nonneg (sub_nonneg.mpr (childShift_le P hm))]
  have hunit : (u * γ⁻¹) ^ childShift P q * γ ^ childShift P q *
      (w ^ slopeWeight q m * u ^ (uExp q m - childShift P q)) =
        w ^ slopeWeight q m * u ^ uExp q m := by
    rw [mul_zpow, mul_assoc (u ^ childShift P q), inv_zpow, inv_mul_cancel, mul_one,
      mul_left_comm, ← zpow_add, show childShift P q + (uExp q m - childShift P q) = uExp q m by ring]
  rw [ht, ← Units.val_pow_eq_pow_val, ← hunit]
  simp only [Units.val_mul]
  ring

/-- The algebraic identity behind Lemma 4.2 (b): in a field `K` with a ring map `φ` from `ℂ`, for a
slope `q = p/r` (in lowest terms), `c ≠ 0` and `u, w ≠ 0`,
`P(w^r u^{−b_0}, w^p u^{a_0}) = (u/c)^{k_0} P_1(u − c, w)`. -/
theorem childPoly_eval {K : Type*} [Field K] (φ : ℂ →+* K) (q : ℚ) {c : ℂ}
    (hc : c ≠ 0) {u w : K} (hu : u ≠ 0) (hw : w ≠ 0) :
    MvPolynomial.eval₂ φ ![w ^ q.den * u ^ (-slopeB q), w ^ q.num.natAbs * u ^ slopeA q] P =
      (u / φ c) ^ childShift P q * MvPolynomial.eval₂ φ ![u - φ c, w] (childPoly P q c) := by
  have hφc : φ c ≠ 0 := (map_ne_zero φ).mpr hc
  have h := childPoly_eval_units P φ q c (Units.mk0 u hu) (Units.mk0 w hw) (Units.mk0 (φ c) hφc) rfl
  simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0,
    Units.val_inv_eq_inv_val, zpow_natCast] at h
  rw [div_eq_mul_inv]
  exact h

end NewtonTree.Section4
