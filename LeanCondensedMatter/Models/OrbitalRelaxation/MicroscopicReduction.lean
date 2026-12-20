import LeanCondensedMatter.Models.OrbitalRelaxation.KineticEnergy
import LeanCondensedMatter.Models.OrbitalRelaxation.ForcedDynamicClosure

set_option linter.style.header false

/-!
# Fixed-radius orbital kinetic projection with a residual

The polarization and precession-generated quadrupole are moments of the matrix trajectory,
not independent coordinates postulated to solve a two-mode model. The residual retains the
part of the twice-precessed probe omitted by the polarization ansatz. Even when the
collision operator is exactly diagonal on the first two probe modes, the residual need
not vanish. We compare against any homogeneous two-mode trajectory on a finite interval.

This is a finite angular model of the commutator and elastic gain/loss collision terms in
Sohn, Lee & Lee (PRL 132, 246301), Eqs. (2)–(4). Neither a derivation of the collision
operator nor a bound on the residual from continuous microscopic scattering is assumed.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open AngularKernel
open scoped BigOperators Matrix

variable {Ω : Type*} [Fintype Ω]

/-- An angular sample gives the same coupling as the normalized sphere if its pure and
mixed coordinate fourth moments agree. These are quadrature conditions, not a claim
that the selected angular probe span is invariant. -/
theorem orbitalRate_eq_weightedShellDoubleCommutator (axis : Fin 3) (ℏ c₁ c₂ r : ℝ)
    (k : Ω → Fin 3 → ℝ) (weight : Ω → ℝ)
    (hfour : ∀ i, ∑ p, weight p * k p i ^ 4 = r ^ 4 / 5)
    (hmixed : ∀ i j, i ≠ j → ∑ p, weight p * (k p i ^ 2 * k p j ^ 2) = r ^ 4 / 15) :
    orbitalRate axis ℏ 1 c₁ c₂ r =
      (∑ p, weight p * orbitalDoubleCommutator axis c₁ c₂ (k p)) / ℏ ^ 2 := by
  let i := axis + 1
  let j := axis + 2
  have hij : i ≠ j := by fin_cases axis <;> decide
  have hi : i ≠ axis := by fin_cases axis <;> decide
  have hj : j ≠ axis := by fin_cases axis <;> decide
  have hex (p : Ω) :
      weight p * orbitalDoubleCommutator axis c₁ c₂ (k p) =
        c₁ ^ 2 * (weight p * k p i ^ 4) +
        c₁ ^ 2 * (weight p * k p j ^ 4) +
        (4 * c₂ ^ 2 - 2 * c₁ ^ 2) * (weight p * (k p i ^ 2 * k p j ^ 2)) +
        c₂ ^ 2 * (weight p * (k p i ^ 2 * k p axis ^ 2)) +
        c₂ ^ 2 * (weight p * (k p j ^ 2 * k p axis ^ 2)) := by
    rw [orbitalDoubleCommutator_eq_polynomial]
    simp only [orbitalPolynomial, i, j]
    ring
  simp_rw [orbitalRate_eq, hex, Finset.sum_add_distrib, ← Finset.mul_sum,
    hfour, hmixed i j hij, hmixed i axis hi, hmixed j axis hj]
  ring

/-- Dimensionless Cartesian orbital dipole moment of the angular matrix density. -/
noncomputable def shellDipoleMoment (axis : Fin 3) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  angularTraceMoment (fun _ => cartesianAngularMomentum 1 axis) X

/-- The probe actually generated from the constant dipole by orbital precession.
It is a matrix-valued quadratic angular mode. -/
noncomputable def orbitalDipolePrecessionProbe (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) (p : Ω) : ComplexOrbitalMatrix :=
  orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p)
    (cartesianAngularMomentum 1 axis)

/-- The moment of the precession-generated probe in the two-mode normalization. -/
noncomputable def shellQuadrupoleMoment (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  angularTraceMoment (orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r) X /
    orbitalRate axis ℏ 1 c₁ c₂ r

private noncomputable def shellFeedbackProbe (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) (p : Ω) : ComplexOrbitalMatrix :=
  -orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p)
    (orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r p) -
    orbitalRate axis ℏ 1 c₁ c₂ r • cartesianAngularMomentum 1 axis

/-- The exact normalized feedback not captured by replacing the second precession
probe with the constant Cartesian dipole times the sphere-averaged coupling.
For a general finite angular sample this includes any discretization error in that
replacement, as well as contributions from discarded angular and matrix modes. -/
noncomputable def shellQuadrupoleFeedback (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  angularTraceMoment (shellFeedbackProbe data axis ℏ c₁ c₂ r) X /
    orbitalRate axis ℏ 1 c₁ c₂ r

/-- A trajectory of the specified matrix equation obeys the exact two scalar moment equations
with the explicit quadrupole feedback. No smallness, vanishing residual, or invariant
two-mode span is needed. -/
theorem hasDerivAt_shellDipole_and_quadrupole_of_matrixKinetics
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ)
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) (t : ℝ)
    (hρ : ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ t) p i j) t) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let Q := shellQuadrupoleMoment data axis ℏ c₁ c₂ r
    HasDerivAt (fun s => shellDipoleMoment axis (ρ s)) (-A * Q (ρ t)) t ∧
      HasDerivAt (fun s => Q (ρ s))
        (shellDipoleMoment axis (ρ t) - data.degreeTwoRate * Q (ρ t) +
          shellQuadrupoleFeedback data axis ℏ c₁ c₂ r (ρ t)) t := by
  let H := fixedRadiusOrbitalHamiltonian data c₁ c₂ r
  let L : Ω → ComplexOrbitalMatrix := fun _ => cartesianAngularMomentum 1 axis
  let K := orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r
  let A := orbitalRate axis ℏ 1 c₁ c₂ r
  let Z (p : Ω) := -orbitalPrecession ℏ (H p) (K p) - A • L p
  have hAn : A ≠ 0 := hA.ne'
  have hL :=
    hasDerivAt_angularTraceMoment_of_orbitalKinetic ℏ data hsym H L ρ t hρ
  have hK :=
    hasDerivAt_angularTraceMoment_of_orbitalKinetic ℏ data hsym H K ρ t hρ
  have hzero (p : Ω) : matrixAngularCollision data L p = 0 :=
    matrixAngularCollision_const data _ p
  have hdecay (p : Ω) : matrixAngularCollision data K p = -data.degreeTwoRate • K p :=
    matrixAngularCollision_precession_fixedRadius ℏ data c₁ c₂ r (cartesianAngularMomentum 1 axis) p
  change HasDerivAt (fun s => angularTraceMoment L (ρ s))
      (-A * (angularTraceMoment K (ρ t) / A)) t ∧
    HasDerivAt (fun s => angularTraceMoment K (ρ s) / A)
      (angularTraceMoment L (ρ t) - data.degreeTwoRate * (angularTraceMoment K (ρ t) / A) +
        angularTraceMoment Z (ρ t) / A) t
  constructor
  · apply hL.congr_deriv
    conv_lhs =>
      arg 1
      ext p
      rw [hzero, add_zero]
      change -K p
      rw [← neg_one_smul ℝ (K p)]
    rw [angularTraceMoment_smul]
    field_simp [hAn]
  · apply (hK.div_const A).congr_deriv
    have hsplit : (fun p => -orbitalPrecession ℏ (H p) (K p) + matrixAngularCollision data K p) =
        fun p => Z p + A • L p + (-data.degreeTwoRate) • K p := by
      funext p
      rw [hdecay]
      simp only [Z, sub_add_cancel]
    rw [hsplit, angularTraceMoment_add, angularTraceMoment_add,
      angularTraceMoment_smul, angularTraceMoment_smul]
    field_simp [hAn]
    ring

/-- Quantitative comparison of moments of the finite matrix kinetic equation with
the homogeneous two-mode model at the existing Sohn coupling. The error bound is
controlled on the stated window by the initial mismatch and the explicit residual;
this theorem does not assert that the residual is small. -/
theorem shellMoments_twoMode_error_le_of_matrixKinetics
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ)
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (hd : 0 ≤ data.degreeTwoRate)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) (u v : ℝ → ℝ) {R T t : ℝ}
    (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hρ : ∀ s ∈ Set.Icc 0 T, ∀ p i j, HasDerivAt (fun x => ρ x p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ s) p i j) s)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (-(orbitalRate axis ℏ 1 c₁ c₂ r) * v s) s)
    (hv : ∀ s ∈ Set.Icc 0 T, HasDerivAt v (u s - data.degreeTwoRate * v s) s)
    (hR : ∀ s ∈ Set.Icc 0 T, |shellQuadrupoleFeedback data axis ℏ c₁ c₂ r (ρ s)| ≤ R) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let P (s : ℝ) := shellDipoleMoment axis (ρ s)
    let Q (s : ℝ) := shellQuadrupoleMoment data axis ℏ c₁ c₂ r (ρ s)
    Real.sqrt ((P t - u t) ^ 2 + A * (Q t - v t) ^ 2) ≤
      Real.sqrt ((P 0 - u 0) ^ 2 + A * (Q 0 - v 0) ^ 2) + (Real.sqrt A * R) * t := by
  dsimp only
  let A := orbitalRate axis ℏ 1 c₁ c₂ r
  let P (s : ℝ) := shellDipoleMoment axis (ρ s)
  let Q (s : ℝ) := shellQuadrupoleMoment data axis ℏ c₁ c₂ r (ρ s)
  let g (s : ℝ) := shellQuadrupoleFeedback data axis ℏ c₁ c₂ r (ρ s)
  have hfP (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt P (-A * Q s + (0 : ℝ)) s := by
    rw [add_zero]
    exact (hasDerivAt_shellDipole_and_quadrupole_of_matrixKinetics
      data axis ℏ c₁ c₂ r hA hsym ρ s (hρ s hs)).1
  have hfQ (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt Q (P s - data.degreeTwoRate * Q s + g s) s :=
    (hasDerivAt_shellDipole_and_quadrupole_of_matrixKinetics
      data axis ℏ c₁ c₂ r hA hsym ρ s (hρ s hs)).2
  apply twoMode_amplitudeError_le_of_residual P Q u v (fun _ => 0) g
    hA hd ht₀ htT hfP hfQ hu hv
  intro s hs
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  rw [Real.sqrt_mul hA.le, Real.sqrt_sq_eq_abs]
  exact mul_le_mul_of_nonneg_left (hR s hs) (Real.sqrt_nonneg _)

private theorem abs_angularTraceMoment_le_of_entry_norm (Z X : Ω → ComplexOrbitalMatrix)
    (M : ℝ) (hM : ∀ p i j, ‖X p i j‖ ≤ M) :
    |angularTraceMoment Z X| ≤
      (Fintype.card Ω : ℝ)⁻¹ * (∑ p, ∑ i, ∑ j, ‖Z p i j‖) * M := by
  have h₀ : 0 ≤ (Fintype.card Ω : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [angularTraceMoment, abs_mul, abs_of_nonneg h₀, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h₀
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
  calc
    |∑ p, ∑ i, ∑ j, (Z p i j * X p j i).re| ≤
        ∑ p, ∑ i, ∑ j, (‖Z p i j‖ * M) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hM p j i) (norm_nonneg _)
    _ = (∑ p, ∑ i, ∑ j, ‖Z p i j‖) * M := by simp only [Finset.sum_mul]

/-- An a priori finite-grid feedback envelope from the initial full matrix density,
the orbital Hamiltonian, and the angular sample. It does not assume a two-mode
solution or a separate bound on the residual. This envelope need not be small on
a long relaxation timescale. -/
noncomputable def shellQuadrupoleFeedbackEnvelope (data : AngularKernelMoments Ω)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) (X₀ : Ω → ComplexOrbitalMatrix) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ *
      (∑ p, ∑ i, ∑ j, ‖shellFeedbackProbe data axis ℏ c₁ c₂ r p i j‖) *
      Real.sqrt (orbitalKineticEnergy X₀) / orbitalRate axis ℏ 1 c₁ c₂ r

/-- Fixed-shell comparison with no separately postulated smallness or residual bound:
the trajectory contractivity controls the residual by its explicit probe and initial
full density. The linear-in-time bound is a finite-window estimate, not a derivation
of the long-time microscopic relaxation rate. -/
theorem shellMoments_twoMode_error_le_of_initialKineticEnergy
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ)
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (hd : 0 ≤ data.degreeTwoRate)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) (u v : ℝ → ℝ) {T t : ℝ}
    (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hρ : ∀ s ∈ Set.Icc 0 T, ∀ p i j, HasDerivAt (fun x => ρ x p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ s) p i j) s)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (-(orbitalRate axis ℏ 1 c₁ c₂ r) * v s) s)
    (hv : ∀ s ∈ Set.Icc 0 T, HasDerivAt v (u s - data.degreeTwoRate * v s) s) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let P (s : ℝ) := shellDipoleMoment axis (ρ s)
    let Q (s : ℝ) := shellQuadrupoleMoment data axis ℏ c₁ c₂ r (ρ s)
    let R := shellQuadrupoleFeedbackEnvelope data axis ℏ c₁ c₂ r (ρ 0)
    Real.sqrt ((P t - u t) ^ 2 + A * (Q t - v t) ^ 2) ≤
      Real.sqrt ((P 0 - u 0) ^ 2 + A * (Q 0 - v 0) ^ 2) + (Real.sqrt A * R) * t := by
  dsimp only
  apply shellMoments_twoMode_error_le_of_matrixKinetics
    data axis ℏ c₁ c₂ r hA hd hsym ρ u v ht₀ htT hρ hu hv
  intro s hs
  have hH (p : Ω) : (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p)ᴴ =
      fixedRadiusOrbitalHamiltonian data c₁ c₂ r p := by
    ext i j
    simp only [Matrix.conjTranspose_apply, fixedRadiusOrbitalHamiltonian, Matrix.map_apply,
      Complex.star_def, Complex.conj_ofReal]
    exact congrArg (fun M : OrbitalMatrix => (M i j : ℂ))
      (orbitalHamiltonian_transpose c₁ c₂ (fun k => r * data.direction p k))
  have hE := orbitalKineticEnergy_antitoneOn_Icc ℏ data hsym
    (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) hH ρ hρ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht₀.trans htT⟩
  have hnorm (p : Ω) (i j : Fin 3) : ‖ρ s p i j‖ ≤ Real.sqrt (orbitalKineticEnergy (ρ 0)) :=
    (norm_matrixEntry_le_sqrt_orbitalKineticEnergy (ρ s) p i j).trans
      (Real.sqrt_le_sqrt (hE h0 hs hs.1))
  rw [shellQuadrupoleFeedback, abs_div, abs_of_pos hA, shellQuadrupoleFeedbackEnvelope]
  exact div_le_div_of_nonneg_right
    (abs_angularTraceMoment_le_of_entry_norm _ _ _ hnorm) hA.le

end QuantumTheory.Models.OrbitalRelaxation
