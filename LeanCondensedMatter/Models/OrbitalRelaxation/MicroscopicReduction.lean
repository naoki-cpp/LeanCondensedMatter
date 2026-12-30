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
theorem orbitalRate_eq_weightedShellDoubleCommutator (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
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
noncomputable def shellDipoleMoment [Nonempty Ω] (axis : Fin 3) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  angularTraceMoment (fun _ => cartesianAngularMomentum 1 axis) X

/-- The probe actually generated from the constant dipole by orbital precession.
It is a matrix-valued quadratic angular mode. -/
noncomputable def orbitalDipolePrecessionProbe (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] (p : Ω) : ComplexOrbitalMatrix :=
  orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p)
    (cartesianAngularMomentum 1 axis)

/-- The moment of the precession-generated probe in the two-mode normalization. -/
noncomputable def shellQuadrupoleMoment [Nonempty Ω] (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (_hA : orbitalRate axis ℏ 1 c₁ c₂ r ≠ 0) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  angularTraceMoment (orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r) X /
    orbitalRate axis ℏ 1 c₁ c₂ r

/-- Twice-precessed probe after subtraction of the two-mode dipole component. -/
noncomputable def shellFeedbackProbe (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] (p : Ω) : ComplexOrbitalMatrix :=
  -orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p)
    (orbitalDipolePrecessionProbe data axis ℏ c₁ c₂ r p) -
    orbitalRate axis ℏ 1 c₁ c₂ r • cartesianAngularMomentum 1 axis

/-- The exact normalized feedback not captured by replacing the second precession
probe with the constant Cartesian dipole times the sphere-averaged coupling.
For a general finite angular sample this includes any discretization error in that
replacement, as well as contributions from discarded angular and matrix modes. -/
noncomputable def shellQuadrupoleFeedback [Nonempty Ω] (data : AngularKernelMoments Ω) (axis : Fin 3)
    (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (_hA : orbitalRate axis ℏ 1 c₁ c₂ r ≠ 0) (X : Ω → ComplexOrbitalMatrix) : ℝ :=
  angularTraceMoment (shellFeedbackProbe data axis ℏ c₁ c₂ r) X /
    orbitalRate axis ℏ 1 c₁ c₂ r

/-- A trajectory of the specified matrix equation obeys the exact two scalar moment equations
with the explicit quadrupole feedback. No smallness, vanishing residual, or invariant
two-mode span is needed. -/
theorem hasDerivAt_shellDipole_and_quadrupole_of_matrixKinetics [Nonempty Ω]
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) (t : ℝ)
    (hρ : ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ t) p i j) t) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let Q := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne'
    HasDerivAt (fun s => shellDipoleMoment axis (ρ s)) (-A * Q (ρ t)) t ∧
      HasDerivAt (fun s => Q (ρ s))
        (shellDipoleMoment axis (ρ t) - data.degreeTwoRate * Q (ρ t) +
          shellQuadrupoleFeedback data axis ℏ c₁ c₂ r hA.ne' (ρ t)) t := by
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
theorem shellMoments_twoMode_error_le_of_matrixKinetics [Nonempty Ω]
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (hd : 0 ≤ data.degreeTwoRate)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) (u v : ℝ → ℝ) {R T t : ℝ}
    (ht₀ : 0 ≤ t) (htT : t ≤ T)
    (hρ : ∀ s ∈ Set.Icc 0 T, ∀ p i j, HasDerivAt (fun x => ρ x p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ s) p i j) s)
    (hu : ∀ s ∈ Set.Icc 0 T, HasDerivAt u (-(orbitalRate axis ℏ 1 c₁ c₂ r) * v s) s)
    (hv : ∀ s ∈ Set.Icc 0 T, HasDerivAt v (u s - data.degreeTwoRate * v s) s)
    (hR : ∀ s ∈ Set.Icc 0 T, |shellQuadrupoleFeedback data axis ℏ c₁ c₂ r hA.ne' (ρ s)| ≤ R) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let P (s : ℝ) := shellDipoleMoment axis (ρ s)
    let Q (s : ℝ) := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s)
    Real.sqrt ((P t - u t) ^ 2 + A * (Q t - v t) ^ 2) ≤
      Real.sqrt ((P 0 - u 0) ^ 2 + A * (Q 0 - v 0) ^ 2) + (Real.sqrt A * R) * t := by
  dsimp only
  let A := orbitalRate axis ℏ 1 c₁ c₂ r
  let P (s : ℝ) := shellDipoleMoment axis (ρ s)
  let Q (s : ℝ) := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s)
  let g (s : ℝ) := shellQuadrupoleFeedback data axis ℏ c₁ c₂ r hA.ne' (ρ s)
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

private theorem abs_angularTraceMoment_le_of_entry_norm [Nonempty Ω] (Z X : Ω → ComplexOrbitalMatrix)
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
noncomputable def shellQuadrupoleFeedbackEnvelope [Nonempty Ω] (data : AngularKernelMoments Ω)
    (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (_hA : orbitalRate axis ℏ 1 c₁ c₂ r ≠ 0) (X₀ : Ω → ComplexOrbitalMatrix) : ℝ :=
  have _hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have _he := orbitalKineticEnergy_nonneg X₀
  (Fintype.card Ω : ℝ)⁻¹ *
      (∑ p, ∑ i, ∑ j, ‖shellFeedbackProbe data axis ℏ c₁ c₂ r p i j‖) *
      Real.sqrt (orbitalKineticEnergy X₀) / orbitalRate axis ℏ 1 c₁ c₂ r

private theorem fixedRadiusHamiltonian_adjoint (data : AngularKernelMoments Ω)
    (c₁ c₂ r : ℝ) (p : Ω) : (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p)ᴴ =
      fixedRadiusOrbitalHamiltonian data c₁ c₂ r p := by
  ext i j
  simp only [Matrix.conjTranspose_apply, fixedRadiusOrbitalHamiltonian, Matrix.map_apply,
    Complex.star_def, Complex.conj_ofReal]
  exact congrArg (fun M : OrbitalMatrix => (M i j : ℂ))
    (orbitalHamiltonian_transpose c₁ c₂ (fun k => r * data.direction p k))

/-- Fixed-shell comparison with no separately postulated smallness or residual bound:
the trajectory contractivity controls the residual by its explicit probe and initial
full density. The linear-in-time bound is a finite-window estimate, not a derivation
of the long-time microscopic relaxation rate. -/
theorem shellMoments_twoMode_error_le_of_initialKineticEnergy [Nonempty Ω]
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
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
    let Q (s : ℝ) := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s)
    let R := shellQuadrupoleFeedbackEnvelope data axis ℏ c₁ c₂ r hA.ne' (ρ 0)
    Real.sqrt ((P t - u t) ^ 2 + A * (Q t - v t) ^ 2) ≤
      Real.sqrt ((P 0 - u 0) ^ 2 + A * (Q 0 - v 0) ^ 2) + (Real.sqrt A * R) * t := by
  dsimp only
  apply shellMoments_twoMode_error_le_of_matrixKinetics
    data axis ℏ c₁ c₂ r hA hd hsym ρ u v ht₀ htT hρ hu hv
  intro s hs
  have hE := orbitalKineticEnergy_antitoneOn_Icc ℏ data hsym
    (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (fixedRadiusHamiltonian_adjoint data c₁ c₂ r) ρ hρ
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht₀.trans htT⟩
  have _he := orbitalKineticEnergy_nonneg (ρ 0)
  have hnorm (p : Ω) (i j : Fin 3) : ‖ρ s p i j‖ ≤ Real.sqrt (orbitalKineticEnergy (ρ 0)) :=
    (norm_matrixEntry_le_sqrt_orbitalKineticEnergy (ρ s) p i j).trans
      (Real.sqrt_le_sqrt (hE h0 hs hs.1))
  rw [shellQuadrupoleFeedback, abs_div, abs_of_pos hA, shellQuadrupoleFeedbackEnvelope]
  exact div_le_div_of_nonneg_right
    (abs_angularTraceMoment_le_of_entry_norm _ _ _ hnorm) hA.le

private theorem feedback_sq_le_dissipation [Nonempty Ω]
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (hd : 0 < data.degreeTwoRate)
    (hcenter : ∑ p, shellFeedbackProbe data axis ℏ c₁ c₂ r p = 0)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ p q, m ≤ data.kernel p q)
    (X : Ω → ComplexOrbitalMatrix) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let B := shellFeedbackProbe data axis ℏ c₁ c₂ r
    let N : ℝ := Fintype.card Ω
    A * (shellQuadrupoleFeedback data axis ℏ c₁ c₂ r hA.ne' X) ^ 2 ≤
      2 * data.degreeTwoRate *
        (orbitalKineticEnergy B / (4 * N ^ 3 * A * data.degreeTwoRate * m)) *
          orbitalAngularDissipation data X := by
  intro A B N
  let D := orbitalAngularDissipation data X
  let d := data.degreeTwoRate
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hB : 0 ≤ orbitalKineticEnergy B := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have h := angularTraceMoment_sq_le_of_centered B X hcenter
  have hspread : m * (∑ i, ∑ j, ∑ p, ∑ q, Complex.normSq (X q i j - X p i j)) ≤ D := by
    dsimp only [D, orbitalAngularDissipation]
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
        mul_le_mul_of_nonneg_right (hlower p q) (Complex.normSq_nonneg _)
  have hbound : (2 * (Fintype.card Ω : ℝ) ^ 3 * angularTraceMoment B X ^ 2) * m ≤
      orbitalKineticEnergy B * D := by
    apply (mul_le_mul_of_nonneg_right h hm.le).trans
    rw [mul_assoc, mul_comm _ m]
    exact mul_le_mul_of_nonneg_left hspread hB
  change A * (angularTraceMoment B X / A) ^ 2 ≤
    2 * d * (orbitalKineticEnergy B / (4 * N ^ 3 * A * d * m)) * D
  have ha : 0 < A := hA
  have hd' : 0 < d := hd
  field_simp
  dsimp only [N] at *
  linarith only [hbound]

/-- If the *matrix* feedback probe sums to zero, dissipation pays for the squared
tracking error on the whole window. The bound uses the actual energy drop; no
uniform density anisotropy or pointwise decay of the feedback is assumed. -/
theorem shellMoments_twoMode_error_sq_le_energy_drop [Nonempty Ω]
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (hd : 0 < data.degreeTwoRate)
    (hcenter : ∑ p, shellFeedbackProbe data axis ℏ c₁ c₂ r p = 0)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ p q, m ≤ data.kernel p q)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) (u v : ℝ → ℝ) {a t : ℝ} (hat : a ≤ t)
    (hρ : ∀ s ∈ Set.Icc a t, ∀ p i j, HasDerivAt (fun z => ρ z p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ s) p i j) s)
    (hu : ∀ s ∈ Set.Icc a t, HasDerivAt u (-(orbitalRate axis ℏ 1 c₁ c₂ r) * v s) s)
    (hv : ∀ s ∈ Set.Icc a t, HasDerivAt v (u s - data.degreeTwoRate * v s) s) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let B := shellFeedbackProbe data axis ℏ c₁ c₂ r
    let err (s : ℝ) := (shellDipoleMoment axis (ρ s) - u s) ^ 2 +
      A * (shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s) - v s) ^ 2
    err t ≤ err a + orbitalKineticEnergy B / (4 * (Fintype.card Ω : ℝ) ^ 3 *
      A * data.degreeTwoRate * m) * (orbitalKineticEnergy (ρ a) - orbitalKineticEnergy (ρ t)) := by
  intro A B err
  let d := data.degreeTwoRate
  let N : ℝ := Fintype.card Ω
  let C := orbitalKineticEnergy B / (4 * N ^ 3 * A * d * m)
  let x s := shellDipoleMoment axis (ρ s) - u s
  let y s := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s) - v s
  let g s := shellQuadrupoleFeedback data axis ℏ c₁ c₂ r hA.ne' (ρ s)
  let D s := orbitalAngularDissipation data (ρ s)
  let E s := orbitalKineticEnergy (ρ s)
  have budget (s : ℝ) : A * g s ^ 2 ≤ 2 * d * C * D s :=
    feedback_sq_le_dissipation data axis ℏ c₁ c₂ r hA hd hcenter hm hlower (ρ s)
  let V s := err s + C * E s
  let V' s := -2 * A * d * y s ^ 2 + 2 * A * y s * g s - C * D s
  have hV (s : ℝ) (hs : s ∈ Set.Icc a t) : HasDerivAt V (V' s) s := by
    obtain ⟨hP,hQ⟩ := hasDerivAt_shellDipole_and_quadrupole_of_matrixKinetics
      data axis ℏ c₁ c₂ r hA hsym ρ s (hρ s hs)
    have hx : HasDerivAt x (-A * y s) s := ((hP.sub (hu s hs))).congr_deriv (by dsimp [A,y]; ring)
    have hy : HasDerivAt y (x s - d * y s + g s) s :=
      (hQ.sub (hv s hs)).congr_deriv (by dsimp [x,y,g,d]; ring)
    have hE := hasDerivAt_orbitalKineticEnergy ℏ data hsym _
      (fixedRadiusHamiltonian_adjoint data c₁ c₂ r) ρ s (hρ s hs)
    apply (((hx.pow 2).add ((hy.pow 2).const_mul A)).add (hE.const_mul C)).congr_deriv
    dsimp only [V', D]
    push_cast
    ring
  have hanti : AntitoneOn V (Set.Icc a t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := V')
    · exact fun s hs => (hV s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hV s (interior_subset hs)).hasDerivWithinAt
    · intro s _
      apply (le_of_mul_le_mul_left (a := 2 * d) _ (mul_pos (by norm_num) hd))
      rw [mul_zero]
      dsimp only [V']
      nlinarith only [budget s, mul_nonneg hA.le (sq_nonneg (2 * d * y s - g s))]
  have ht := hanti (Set.left_mem_Icc.mpr hat) (Set.right_mem_Icc.mpr hat) hat
  change err t + C * E t ≤ err a + C * E a at ht
  change err t ≤ err a + C * (E a - E t)
  linarith

/-- Compare the microscopic dipole directly to the exponential at rate `A/d`.
No homogeneous comparison trajectory or quasistationary closure is assumed.
The three costs are the initial quadrupole mismatch, the energy available to
discarded modes, and the finite inertia of the quadrupole. -/
theorem shellDipole_exp_error_sq_le [Nonempty Ω]
    (data : AngularKernelMoments Ω) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ]
    (hA : 0 < orbitalRate axis ℏ 1 c₁ c₂ r) (hd : 0 < data.degreeTwoRate)
    (hcenter : ∑ p, shellFeedbackProbe data axis ℏ c₁ c₂ r p = 0)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    {m : ℝ} (hm : 0 < m) (hlower : ∀ p q, m ≤ data.kernel p q)
    (ρ : ℝ → Ω → ComplexOrbitalMatrix) {a t : ℝ} (hat : a ≤ t)
    (hρ : ∀ s ∈ Set.Icc a t, ∀ p i j, HasDerivAt (fun z => ρ z p i j)
      (orbitalKineticRHS ℏ data (fixedRadiusOrbitalHamiltonian data c₁ c₂ r) (ρ s) p i j) s) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := data.degreeTwoRate
    let P s := shellDipoleMoment axis (ρ s)
    let Q s := shellQuadrupoleMoment data axis ℏ c₁ c₂ r hA.ne' (ρ s)
    let B := shellFeedbackProbe data axis ℏ c₁ c₂ r
    (P t - P a * Real.exp (-(A / d) * (t - a))) ^ 2 ≤
      A * (Q a - P a / d) ^ 2 +
      orbitalKineticEnergy B / (2 * (Fintype.card Ω : ℝ) ^ 3 * A * d * m) *
        (orbitalKineticEnergy (ρ a) - orbitalKineticEnergy (ρ t)) +
      (A / d ^ 2) ^ 2 / 2 * (P a) ^ 2 := by
  intro A d P Q B
  let u s := P a * Real.exp (-(A / d) * (s-a))
  let x s := P s - u s
  let y s := Q s - u s / d
  let g s := shellQuadrupoleFeedback data axis ℏ c₁ c₂ r hA.ne' (ρ s)
  let D s := orbitalAngularDissipation data (ρ s)
  let E s := orbitalKineticEnergy (ρ s)
  let C := orbitalKineticEnergy B / (2 * (Fintype.card Ω : ℝ) ^ 3 * A * d * m)
  let k := A / d ^ 2
  have hd' : 0 < d := hd
  have hA' : 0 < A := hA
  let V s := x s ^ 2 + A * y s ^ 2 + C * E s + k ^ 2 / 2 * (u s) ^ 2
  let V' s := -2*A*d*y s^2 + 2*A*y s*(g s + k*u s) - C*D s - A/d*(k*u s)^2
  have hV (s : ℝ) (hs : s ∈ Set.Icc a t) : HasDerivAt V (V' s) s := by
    obtain ⟨hP,hQ⟩ := hasDerivAt_shellDipole_and_quadrupole_of_matrixKinetics
      data axis ℏ c₁ c₂ r hA hsym ρ s (hρ s hs)
    have hu : HasDerivAt u (-(A/d)*u s) s := by
      apply (((((hasDerivAt_id s).sub_const a).const_mul (-(A/d))).exp).const_mul (P a)).congr_deriv
      simp only [u, id_eq]; ring
    have hx : HasDerivAt x (-A*y s) s := (hP.sub hu).congr_deriv (by dsimp [y,Q,A]; ring)
    have hy : HasDerivAt y (x s - d*y s + g s + k*u s) s := by
      apply (hQ.sub (hu.div_const d)).congr_deriv
      dsimp only [x, y, g, k, P, Q]
      field_simp
      ring
    have hE := hasDerivAt_orbitalKineticEnergy ℏ data hsym _
      (fixedRadiusHamiltonian_adjoint data c₁ c₂ r) ρ s (hρ s hs)
    apply ((((hx.pow 2).add ((hy.pow 2).const_mul A)).add
      (hE.const_mul C)).add ((hu.pow 2).const_mul (k ^ 2 / 2))).congr_deriv
    dsimp only [V',D]; push_cast; ring
  have anti : AntitoneOn V (Set.Icc a t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := V')
    · exact fun s hs => (hV s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (hV s (interior_subset hs)).hasDerivWithinAt
    · intro s _
      have budget := feedback_sq_le_dissipation data axis ℏ c₁ c₂ r hA hd hcenter hm hlower (ρ s)
      have hb : A * g s ^ 2 ≤ d * C * D s := by
        convert budget using 1; dsimp [C, A, d, B, D, g]; ring
      apply le_of_mul_le_mul_left (a := d) _ hd'
      dsimp only [V']; rw [mul_zero]
      have hcancel : d * (A/d) = A := by field_simp
      rw [mul_sub d, ← mul_assoc d (A / d), hcancel]
      linear_combination hb + mul_nonneg hA'.le (sq_nonneg (d*y s - g s)) +
        mul_nonneg hA'.le (sq_nonneg (d*y s - k*u s))
  have h := anti (Set.left_mem_Icc.mpr hat) (Set.right_mem_Icc.mpr hat) hat
  have hua : u a = P a := by simp [u]
  have hxa : x a = 0 := by simp [x, hua]
  have hya : y a = Q a - P a / d := by simp [y, hua]
  dsimp only [V] at h
  rw [hxa, zero_pow (by decide : 2 ≠ 0), zero_add, hya, hua] at h
  have hdrop := (add_le_add
    (le_add_of_nonneg_right (mul_nonneg hA'.le (sq_nonneg (y t))) : x t ^ 2 ≤ _) (le_refl (C * E t))).trans
    ((le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ k^2 / 2) (sq_nonneg (u t)))).trans h)
  change (x t)^2 ≤ A * (Q a - P a / d)^2 + C * (E a - E t) + k^2/2*(P a)^2
  rw [mul_sub, ← add_sub_assoc, sub_add_eq_add_sub]
  exact le_sub_iff_add_le.mpr hdrop

end QuantumTheory.Models.OrbitalRelaxation
