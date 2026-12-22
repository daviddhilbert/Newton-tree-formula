import NewtonTreeSection3.NewtonDefs

/-! # Section 4: the Bezout choice (Convention 4.1)

For coprime integers `p ≥ 1` and `r ≥ 0`, the pair `(a_0, b_0) = (bezoutA p r, bezoutB p r)` is the
unique pair of integers with `a_0 r + b_0 p = 1` and `0 ≤ a_0 < p` (`convention_4_1`,
`convention_4_1_unique`); for `p = 1` it is `(0, 1)` (`convention_4_1_one`). For a slope `q = p/r` in
lowest terms (`p = |num q|`, `r = den q`) we write `slopeA q = a_0` and `slopeB q = b_0`. This choice is
made at every node of the Newton tree, so that the tree depends only on the polynomial. -/

set_option autoImplicit false

noncomputable section

namespace NewtonTree.Section4

/-- The integer `a_0 ∈ [0, p)` of Convention 4.1: the residue modulo `p` of a Bezout coefficient of
`r` in `gcd(r, p) = 1`. -/
def bezoutA (p r : ℕ) : ℕ := (Nat.gcdA r p % (p : ℤ)).toNat

/-- The integer `b_0 = (1 − a_0 r)/p` of Convention 4.1. -/
def bezoutB (p r : ℕ) : ℤ := (1 - (bezoutA p r : ℤ) * r) / p

/-- **Convention 4.1 (the Bezout choice).** For coprime integers `p ≥ 1` and `r`, the pair
`(a_0, b_0)` satisfies `a_0 r + b_0 p = 1` and `0 ≤ a_0 < p`. -/
theorem convention_4_1 {p r : ℕ} (hp : 0 < p) (hpr : Nat.Coprime p r) :
    (bezoutA p r : ℤ) * r + bezoutB p r * p = 1 ∧ bezoutA p r < p := by
  have hg : ((Nat.gcd r p : ℕ) : ℤ) = r * Nat.gcdA r p + p * Nat.gcdB r p := Nat.gcd_eq_gcd_ab r p
  rw [Nat.Coprime.gcd_eq_one hpr.symm, Nat.cast_one] at hg
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have ha0 : 0 ≤ Nat.gcdA r p % (p : ℤ) := Int.emod_nonneg _ hp'.ne'
  have hlt : Nat.gcdA r p % (p : ℤ) < p := Int.emod_lt_of_pos _ hp'
  have hA : (bezoutA p r : ℤ) = Nat.gcdA r p % (p : ℤ) := Int.toNat_of_nonneg ha0
  have e1 := Int.emod_def (Nat.gcdA r p) p
  have hdiv : 1 - Nat.gcdA r p % (p : ℤ) * r =
      p * (Nat.gcdB r p + Nat.gcdA r p / p * r) := by
    linear_combination hg - (r : ℤ) * e1
  have hB : bezoutB p r = Nat.gcdB r p + Nat.gcdA r p / p * r := by
    unfold bezoutB
    rw [hA, hdiv, Int.mul_ediv_cancel_left _ hp'.ne']
  refine ⟨?_, ?_⟩
  · rw [hA, hB]
    linear_combination -hdiv
  · have : (bezoutA p r : ℤ) < p := hA ▸ hlt
    exact_mod_cast this

/-- **Convention 4.1, uniqueness.** For coprime integers `p ≥ 1` and `r`, the pair `(a_0, b_0)` is the
only pair of integers `(a, b)` with `a r + b p = 1` and `0 ≤ a < p`. -/
theorem convention_4_1_unique {p r : ℕ} (hp : 0 < p) (hpr : Nat.Coprime p r) {a : ℕ} {b : ℤ}
    (hab : (a : ℤ) * r + b * p = 1) (ha : a < p) :
    a = bezoutA p r ∧ b = bezoutB p r := by
  obtain ⟨hAB, hlt⟩ := convention_4_1 hp hpr
  have hcop : IsCoprime (p : ℤ) (r : ℤ) := Nat.isCoprime_iff_coprime.mpr hpr
  have hdvd : (p : ℤ) ∣ ((a : ℤ) - bezoutA p r) * r :=
    ⟨bezoutB p r - b, by linear_combination hab - hAB⟩
  have hdvd' : (p : ℤ) ∣ (a : ℤ) - bezoutA p r := hcop.dvd_of_dvd_mul_right hdvd
  have habs : |(a : ℤ) - bezoutA p r| < p := by
    rw [abs_lt]
    constructor <;> omega
  have hzero := Int.eq_zero_of_abs_lt_dvd hdvd' habs
  have haA : a = bezoutA p r := by omega
  refine ⟨haA, ?_⟩
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
  have hmul : b * p = bezoutB p r * p := by
    rw [haA] at hab
    linear_combination hab - hAB
  exact mul_right_cancel₀ hp' hmul

/-- **Convention 4.1, the case `p = 1`.** For `p = 1` the pair is `(a_0, b_0) = (0, 1)`. -/
theorem convention_4_1_one (r : ℕ) : bezoutA 1 r = 0 ∧ bezoutB 1 r = 1 := by
  have hA : bezoutA 1 r = 0 := by simp [bezoutA]
  refine ⟨hA, ?_⟩
  simp [bezoutB, hA]

/-- The integer `a_0` of Convention 4.1 for the slope `q = p/r` in lowest terms. -/
def slopeA (q : ℚ) : ℕ := bezoutA q.num.natAbs q.den

/-- The integer `b_0` of Convention 4.1 for the slope `q = p/r` in lowest terms. -/
def slopeB (q : ℚ) : ℤ := bezoutB q.num.natAbs q.den

/-- For a positive slope `q = p/r` in lowest terms, `a_0 r + b_0 p = 1` and `0 ≤ a_0 < p`. -/
theorem slope_bezout {q : ℚ} (hq : 0 < q) :
    (slopeA q : ℤ) * q.den + slopeB q * q.num.natAbs = 1 ∧ slopeA q < q.num.natAbs :=
  convention_4_1 (Int.natAbs_pos.mpr (Rat.num_pos.mpr hq).ne') q.reduced

end NewtonTree.Section4
