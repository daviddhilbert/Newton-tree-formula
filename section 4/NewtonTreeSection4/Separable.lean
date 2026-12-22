import NewtonTreeSection4.Bezout

/-! # Section 4: a Bezout identity for a squarefree polynomial in two variables

If `P ∈ ℂ[G, F]` has no multiple factor, then `P` and its derivative in `G` are coprime over `ℂ(F)`:
there are `A, B ∈ ℂ[G, F]` and a nonzero `Δ ∈ ℂ[F]` with `A P + B ∂P/∂G = Δ(F)`. Used in the proof of
Proposition 4.5 (b). -/

set_option autoImplicit false

noncomputable section

namespace NewtonTree.Section4

/-- Regard a polynomial in `G, F` as a polynomial in `G` with coefficients in `ℂ[F]`. -/
private def asPolynomialInG : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  (MvPolynomial.finSuccEquiv ℂ 1).trans
    (Polynomial.mapAlgEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)))

private theorem asPolynomialInG_X_one :
    asPolynomialInG (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  have h : MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X 1) =
      Polynomial.C (MvPolynomial.X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 1))
  rw [asPolynomialInG, AlgEquiv.trans_apply, h, Polynomial.coe_mapAlgEquiv, Polynomial.map_C]
  change Polynomial.C ((MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)) (MvPolynomial.X 0)) = _
  rw [MvPolynomial.uniqueAlgEquiv_apply, MvPolynomial.eval₂_X]

/-- Under the change of presentation, the partial derivative in `G` is the ordinary derivative. -/
private theorem asPolynomialInG_pderiv (Q : MvPolynomial (Fin 2) ℂ) :
    asPolynomialInG (MvPolynomial.pderiv 0 Q) = (asPolynomialInG Q).derivative := by
  have hX (i : Fin 2) :
      asPolynomialInG (MvPolynomial.pderiv 0 (MvPolynomial.X i)) =
        (asPolynomialInG (MvPolynomial.X i)).derivative := by
    fin_cases i
    · change asPolynomialInG (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) =
        (asPolynomialInG (MvPolynomial.X 0)).derivative
      simp [asPolynomialInG, MvPolynomial.finSuccEquiv_X_zero, Polynomial.coe_mapAlgEquiv]
    · change asPolynomialInG (MvPolynomial.pderiv 0 (MvPolynomial.X 1)) =
        (asPolynomialInG (MvPolynomial.X 1)).derivative
      rw [MvPolynomial.pderiv_X_of_ne (by decide)]
      simp [asPolynomialInG_X_one]
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.pderiv_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_eq]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [MvPolynomial.pderiv_mul, map_add, map_mul, Polynomial.derivative_mul, hp, hX]

/-- Clear the coefficient denominators of a polynomial over a fraction field. -/
private theorem clear_fraction_polynomial {R : Type*} [CommRing R] [IsDomain R]
    (f : Polynomial (FractionRing R)) :
    ∃ (a : R) (u : Polynomial R), a ≠ 0 ∧
      u.map (algebraMap R (FractionRing R)) = Polynomial.C (algebraMap R (FractionRing R) a) * f := by
  obtain ⟨a, ha, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) f
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h
  exact ⟨a, _, nonZeroDivisors.ne_zero ha, h⟩

/-- A polynomial that is squarefree over a unique factorization domain stays squarefree over
its fraction field. -/
private theorem squarefree_map_fraction {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {p : Polynomial R} (hp : Squarefree p) :
    Squarefree (p.map (algebraMap R (FractionRing R))) := by
  let ι := algebraMap R (FractionRing R)
  have hι := IsFractionRing.injective R (FractionRing R)
  intro g
  rintro ⟨h, hg⟩
  obtain ⟨a, u, ha, hu⟩ := clear_fraction_polynomial g
  obtain ⟨b, w, hb, hw⟩ := clear_fraction_polynomial h
  change u.map ι = Polynomial.C (ι a) * g at hu
  change w.map ι = Polynomial.C (ι b) * h at hw
  have hmul : Polynomial.C (a * a * b) * p = u * u * w := by
    apply Polynomial.map_injective ι hι
    simp only [Polynomial.map_mul, Polynomial.map_C, hu, hw, map_mul]
    rw [hg]
    ring
  have hdvd : u ∣ Polynomial.C (a * a * b) :=
    hp.dvd_of_squarefree_of_mul_dvd_mul_left ⟨w, hmul⟩
  have hmap : u.map ι ∣ Polynomial.C (ι (a * a * b)) := by
    simpa only [Polynomial.coe_mapRingHom, Polynomial.map_C] using
      (map_dvd (Polynomial.mapRingHom ι) hdvd)
  have hnonzero : ι (a * a * b) ≠ 0 :=
    (map_ne_zero_iff ι hι).mpr (mul_ne_zero (mul_ne_zero ha ha) hb)
  have hunit : IsUnit (u.map ι) :=
    isUnit_of_dvd_unit hmap (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hnonzero))
  rw [hu] at hunit
  exact isUnit_of_mul_isUnit_right hunit

/-- In characteristic zero, a squarefree polynomial and its derivative have a Bézout combination
equal to a nonzero constant after clearing denominators. -/
private theorem exists_bezout_derivative_of_squarefree {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CharZero R] {p : Polynomial R} (hp : Squarefree p) :
    ∃ (A B : Polynomial R) (d : R), d ≠ 0 ∧ A * p + B * p.derivative = Polynomial.C d := by
  let ι := algebraMap R (FractionRing R)
  have hsep : (p.map ι).Separable :=
    PerfectField.separable_iff_squarefree.mpr (squarefree_map_fraction hp)
  obtain ⟨α, β, hab⟩ := (Polynomial.separable_def' _).mp hsep
  obtain ⟨a, u, ha, hu⟩ := clear_fraction_polynomial α
  obtain ⟨b, w, hb, hw⟩ := clear_fraction_polynomial β
  change u.map ι = Polynomial.C (ι a) * α at hu
  change w.map ι = Polynomial.C (ι b) * β at hw
  refine ⟨Polynomial.C b * u, Polynomial.C a * w, a * b, mul_ne_zero ha hb, ?_⟩
  apply Polynomial.map_injective ι (IsFractionRing.injective R (FractionRing R))
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hu, hw,
    ← Polynomial.derivative_map, map_mul]
  linear_combination Polynomial.C (ι a) * Polynomial.C (ι b) * hab

/-- For a squarefree `P ∈ ℂ[G, F]` (`G = X 0`, `F = X 1`) there are `A, B ∈ ℂ[G, F]` and a nonzero
`Δ ∈ ℂ[F]` with `A P + B ∂P/∂G = Δ(F)`. -/
theorem exists_bezout_of_squarefree {P : MvPolynomial (Fin 2) ℂ} (hP : Squarefree P) :
    ∃ (A B : MvPolynomial (Fin 2) ℂ) (Δ : Polynomial ℂ), Δ ≠ 0 ∧
      A * P + B * MvPolynomial.pderiv 0 P = Polynomial.aeval (MvPolynomial.X 1) Δ := by
  have hp : Squarefree (asPolynomialInG P) := by
    intro g hg
    obtain ⟨Q, rfl⟩ := asPolynomialInG.surjective g
    rw [← map_mul, map_dvd_iff asPolynomialInG] at hg
    exact (hP Q hg).map asPolynomialInG
  obtain ⟨A, B, Δ, hΔ, hbezout⟩ := exists_bezout_derivative_of_squarefree hp
  refine ⟨asPolynomialInG.symm A, asPolynomialInG.symm B, Δ, hΔ, ?_⟩
  apply asPolynomialInG.injective
  rw [map_add, map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply,
    asPolynomialInG_pderiv, hbezout, ← Polynomial.aeval_algHom_apply asPolynomialInG,
    asPolynomialInG_X_one]
  let Cₐ := IsScalarTower.toAlgHom ℂ (Polynomial ℂ) (Polynomial (Polynomial ℂ))
  change Cₐ Δ = Polynomial.aeval (Cₐ Polynomial.X) Δ
  rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_X_left_apply]

end NewtonTree.Section4
