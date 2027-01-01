import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent

set_option linter.style.header false

/-!
# Pauli decomposition of the massive-Dirac Green operator

The analytic core is written at a nonzero signed regulator `γ`,

```text
z = ε + iγ,
G(z) = (z I - H₀)⁻¹
     = (z I + H₀) / (z² - E²)
     = g₀ I + gₓ σₓ + gᵧ σᵧ + g_z σ_z.
```

Physical retarded/advanced branches specialize through the canonical `side.regulator η` boundary.
The object identified below is the repository's existing resolvent; this file does not introduce a
parallel Green-function formalism. No disorder data, momentum integration, angular average, Born
closure, SCBA, or vertex resummation is introduced here. The same algebraic core also supplies
radial denominators for complex effective energy and mass.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section


/-- Cartesian denominator at arbitrary complex energy and mass. -/
def massiveDiracDenominator (v px py : ℝ) (z M : ℂ) : ℂ :=
  z ^ 2 - M ^ 2 - ((v ^ 2 * (px ^ 2 + py ^ 2) : ℝ) : ℂ)

/-- Common reciprocal factor for the zero extension of the Dirac Green kernel. -/
def diracGreenReciprocal (d : ℂ) : ℂ :=
  if d = 0 then 0 else d⁻¹

theorem diracGreenReciprocal_of_eq_zero {d : ℂ} (hd : d = 0) :
    diracGreenReciprocal d = 0 :=
  ite_eq_left hd

theorem diracGreenReciprocal_of_ne_zero {d : ℂ} (hd : d ≠ 0) :
    diracGreenReciprocal d = d⁻¹ :=
  ite_eq_right hd

open InternalSpace in
/-- Green matrix for complex energy and mass, extended by zero at poles.
Only the specialization of these two parameters depends on a self-energy model. -/
def massiveDiracGreenMatrix (v px py : ℝ) (z M : ℂ) : PauliMatrix :=
  diracGreenReciprocal (massiveDiracDenominator v px py z M) •
    (z • (1 : PauliMatrix) + ((v * px : ℝ) : ℂ) • pauliX +
      ((v * py : ℝ) : ℂ) • pauliY + M • pauliZ)

/-- The momentum-dependent numerator is the massless Dirac Hamiltonian. -/
theorem hamiltonian_massless_eq_components (v x y : ℝ) :
    hamiltonian v 0 x y =
      ((v * x : ℝ) : ℂ) • InternalSpace.pauliX + ((v * y : ℝ) : ℂ) • InternalSpace.pauliY := by
  simp [hamiltonian, InternalSpace.pauliCombination_eq_components, diracPauliCoefficients,
    InternalSpace.pauliAxisComponent]

open InternalSpace in
/-- Split the Green numerator into a constant part and the massless Hamiltonian.
The identity includes poles under the zero-extension convention. -/
theorem massiveDiracGreenMatrix_eq_split (v x y : ℝ) (z M : ℂ) :
    massiveDiracGreenMatrix v x y z M =
      diracGreenReciprocal (massiveDiracDenominator v x y z M) •
        (z • (1 : PauliMatrix) + M • pauliZ + hamiltonian v 0 x y) := by
  rw [massiveDiracGreenMatrix, hamiltonian_massless_eq_components]
  congr 1
  ac_rfl

theorem massiveDiracGreenMatrix_of_denominator_eq_zero (v px py : ℝ) (z M : ℂ)
    (hd : massiveDiracDenominator v px py z M = 0) :
    massiveDiracGreenMatrix v px py z M = 0 := by
  simp only [massiveDiracGreenMatrix, diracGreenReciprocal_of_eq_zero hd, zero_smul]

open InternalSpace in
/-- The Dirac shift has the stated right inverse away from its poles. -/
theorem massiveDiracShift_mul_greenMatrix (v px py : ℝ) (z M : ℂ)
    (hd : massiveDiracDenominator v px py z M ≠ 0) :
    (z • (1 : PauliMatrix) - ((v * px : ℝ) : ℂ) • pauliX -
      ((v * py : ℝ) : ℂ) • pauliY - M • pauliZ) *
      massiveDiracGreenMatrix v px py z M = 1 := by
  have heq : z ^ 2 - ((v * px : ℝ) : ℂ) ^ 2 - ((v * py : ℝ) : ℂ) ^ 2 - M ^ 2 =
      massiveDiracDenominator v px py z M := by
    unfold massiveDiracDenominator
    push_cast
    ring
  have hn := ne_of_eq_of_ne heq hd
  rw [← sub_add_eq_sub_sub, ← sub_add_eq_sub_sub, massiveDiracGreenMatrix, diracGreenReciprocal_of_ne_zero hd, ← heq]
  simpa only [add_assoc] using
    (pauliShiftMatrix_mul_closedInverse z ((v * px : ℝ) : ℂ) ((v * py : ℝ) : ℂ) M hn)

/-- Pauli coefficients of the Dirac numerator with a common scalar factor.
The Green function uses the reciprocal denominator, extended by zero at poles. -/
def diracGreenPauliCoefficients (v px py : ℝ) (z M factor : ℂ) :
    ℂ × (InternalSpace.PauliAxis → ℂ) :=
  (factor * z, fun axis => factor * InternalSpace.pauliAxisComponent axis
    ((v * px : ℝ) : ℂ) ((v * py : ℝ) : ℂ) M)

@[simp] theorem diracGreenPauliCoefficients_zero_mass (v px py : ℝ) (z factor : ℂ) :
    (diracGreenPauliCoefficients v px py z 0 factor).2 .z = 0 := by
  simp [diracGreenPauliCoefficients, InternalSpace.pauliAxisComponent]

theorem massiveDiracDenominator_polar (v p θ : ℝ) (z M : ℂ) :
    massiveDiracDenominator v (p * Real.cos θ) (p * Real.sin θ) z M =
      massiveDiracDenominator v p 0 z M := by
  simp [massiveDiracDenominator, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq]

open InternalSpace in
/-- Polar coefficients for arbitrary complex energy and mass, including the zero extension. -/
theorem massiveDiracGreenMatrix_polar_operator (v p θ : ℝ) (z M : ℂ) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (massiveDiracGreenMatrix v (p * Real.cos θ) (p * Real.sin θ) z M) =
    let c := diracGreenPauliCoefficients v p 0 z M (diracGreenReciprocal (massiveDiracDenominator v p 0 z M))
    polarPauliOperator c.1 (c.2 .x) (c.2 .z) θ := by
  simpa only [diracGreenPauliCoefficients, pauliAxisComponent, massiveDiracGreenMatrix,
    massiveDiracDenominator_polar, smul_add, smul_smul] using
    (toEuclideanCLM_eq_polarPauliOperator
      (diracGreenReciprocal (massiveDiracDenominator v p 0 z M)) z M v p θ)

/-- Radial massive-Dirac denominator for arbitrary complex effective energy and mass. -/
def massiveDiracRadialDenominator
    (v p : ℝ) (effectiveEnergy effectiveMass : ℂ) : ℂ :=
  effectiveEnergy ^ 2 - effectiveMass ^ 2 - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)

/-- Retarded-advanced product of two radial massive-Dirac denominators. -/
def massiveDiracRetardedAdvancedRadialDenominatorProduct
    (v p : ℝ)
    (retardedEnergy retardedMass advancedEnergy advancedMass : ℂ) : ℂ :=
  massiveDiracRadialDenominator v p retardedEnergy retardedMass *
    massiveDiracRadialDenominator v p advancedEnergy advancedMass

/-- Common quadratic denominator `z² - E²` at an arbitrary signed regulator. -/
def pauliGreenDenominatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) : ℂ :=
  spectralParameterOfRegulator probeEnergy regulator ^ 2 -
    ((energySq v m px py : ℝ) : ℂ)

/-- Physical-side specialization of the quadratic Green denominator. -/
def pauliGreenDenominator
    (side : SpectralSide) (v m px py probeEnergy broadening : ℝ) : ℂ :=
  pauliGreenDenominatorOfRegulator
    v m px py probeEnergy (side.regulator broadening)

/-- A nonzero signed regulator keeps the quadratic two-band denominator away from zero. -/
theorem pauliGreenDenominatorOfRegulator_ne_zero
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    pauliGreenDenominatorOfRegulator v m px py probeEnergy regulator ≠ 0 := by
  have hminus := spectralParameterOfRegulator_sub_real_ne_zero
    probeEnergy regulator (energy v m px py) hregulator
  have hplus := spectralParameterOfRegulator_sub_real_ne_zero
    probeEnergy regulator (-energy v m px py) hregulator
  have hEsq :
      (((energySq v m px py : ℝ) : ℂ)) =
        (((energy v m px py : ℝ) : ℂ)) ^ 2 := by
    norm_cast
    exact (energy_sq v m px py).symm
  unfold pauliGreenDenominatorOfRegulator
  rw [hEsq]
  rw [show
    spectralParameterOfRegulator probeEnergy regulator ^ 2 -
          (((energy v m px py : ℝ) : ℂ)) ^ 2 =
        (spectralParameterOfRegulator probeEnergy regulator -
            ((energy v m px py : ℝ) : ℂ)) *
          (spectralParameterOfRegulator probeEnergy regulator +
            ((energy v m px py : ℝ) : ℂ)) by ring]
  exact mul_ne_zero hminus (by simpa using hplus)

/-- Identity-matrix coefficient at a nonzero signed regulator. -/
def pauliGreenScalarCoefficientOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) : ℂ :=
  have _hden := pauliGreenDenominatorOfRegulator_ne_zero v m px py probeEnergy regulator hregulator
  (pauliGreenDenominatorOfRegulator v m px py probeEnergy regulator)⁻¹ *
    spectralParameterOfRegulator probeEnergy regulator

/-- Direction-indexed Pauli-vector coefficient at a nonzero signed regulator. -/
def pauliGreenPauliCoefficientOfRegulator
    (axis : InternalSpace.PauliAxis)
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) : ℂ :=
  have _hden := pauliGreenDenominatorOfRegulator_ne_zero v m px py probeEnergy regulator hregulator
  (pauliGreenDenominatorOfRegulator v m px py probeEnergy regulator)⁻¹ *
    ((InternalSpace.pauliAxisComponent axis (v * px) (v * py) m : ℝ) : ℂ)

/-- Pauli-basis Green-operator candidate at a nonzero signed regulator. -/
noncomputable def pauliGreenOperatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) : DiracHilbert →L[ℂ] DiracHilbert :=
  pauliGreenScalarCoefficientOfRegulator v m px py probeEnergy regulator hregulator • 1 +
    pauliGreenPauliCoefficientOfRegulator .x v m px py probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX +
    pauliGreenPauliCoefficientOfRegulator .y v m px py probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliY +
    pauliGreenPauliCoefficientOfRegulator .z v m px py probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ

/-- Physical-side specialization of the Pauli-basis Green operator. -/
noncomputable def pauliGreenOperator
    (side : SpectralSide) (v m px py probeEnergy broadening : ℝ) (hbroadening : broadening ≠ 0) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  pauliGreenOperatorOfRegulator
    v m px py probeEnergy (side.regulator broadening) (side.regulator_ne_zero hbroadening)

/-- The bounded massive-Dirac Hamiltonian has the same explicit Pauli decomposition as its matrix
representative. -/
theorem hamiltonianOperator_eq_pauli (v m px py : ℝ) :
    hamiltonianOperator v m px py =
      (((v * px : ℝ) : ℂ)) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX +
        (((v * py : ℝ) : ℂ)) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliY +
          (((m : ℝ) : ℂ)) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ := by
  unfold hamiltonianOperator hamiltonian
  rw [InternalSpace.pauliCombination_eq_components, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- Transporting `H₀² = E² I` to `DiracHilbert` gives the bounded-operator square identity used by
the closed resolvent form. -/
theorem hamiltonianOperator_mul_self (v m px py : ℝ) :
    hamiltonianOperator v m px py * hamiltonianOperator v m px py =
      (((energySq v m px py : ℝ) : ℂ)) •
        (1 : DiracHilbert →L[ℂ] DiracHilbert) := by
  unfold hamiltonianOperator
  rw [← map_mul, hamiltonian_mul_self, map_smul, map_one]

/-- The inverse radial Green denominator is continuous for every nonzero signed regulator. -/
theorem continuous_inv_pauliGreenDenominatorOfRegulator_radial
    (v m probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    Continuous (fun p : ℝ =>
      (pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator)⁻¹) := by
  have hden : Continuous (fun p : ℝ =>
      pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator) := by
    unfold pauliGreenDenominatorOfRegulator energySq spectralParameterOfRegulator
    fun_prop
  exact hden.inv₀ (fun p =>
    pauliGreenDenominatorOfRegulator_ne_zero
      v m p 0 probeEnergy regulator hregulator)

/-- The nonzero-regulator Pauli decomposition is the usual closed numerator/denominator form. -/
theorem pauliGreenOperatorOfRegulator_eq_closedForm
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    have _hden := pauliGreenDenominatorOfRegulator_ne_zero v m px py probeEnergy regulator hregulator
    pauliGreenOperatorOfRegulator v m px py probeEnergy regulator hregulator =
      (pauliGreenDenominatorOfRegulator v m px py probeEnergy regulator)⁻¹ •
        (algebraMap ℂ (DiracHilbert →L[ℂ] DiracHilbert)
            (spectralParameterOfRegulator probeEnergy regulator) +
          hamiltonianOperator v m px py) := by
  intro hden
  rw [hamiltonianOperator_eq_pauli]
  simp [pauliGreenOperatorOfRegulator, pauliGreenScalarCoefficientOfRegulator,
    pauliGreenPauliCoefficientOfRegulator, InternalSpace.pauliAxisComponent,
    Algebra.algebraMap_eq_smul_one, smul_add, smul_smul]
  module

/-- The resolvent at an arbitrary nonzero signed regulator equals the explicit Pauli Green operator. -/
theorem resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    resolvent (hamiltonianOperator v m px py)
        (spectralParameterOfRegulator probeEnergy regulator) =
      pauliGreenOperatorOfRegulator v m px py probeEnergy regulator hregulator := by
  rw [pauliGreenOperatorOfRegulator_eq_closedForm]
  exact left_inv_eq_right_inv
    (resolvent_spectralParameterOfRegulator_mul_spectralShift
      _ (hamiltonianOperator_isSelfAdjoint v m px py) probeEnergy regulator hregulator)
    (spectralShift_mul_inverse_of_mul_self_eq_smul_one
      (hamiltonianOperator v m px py) (spectralParameterOfRegulator probeEnergy regulator)
      (energySq v m px py : ℂ) (hamiltonianOperator_mul_self v m px py)
      (pauliGreenDenominatorOfRegulator_ne_zero v m px py probeEnergy regulator hregulator))

/-- Adjointing the explicit Pauli Green operator reverses the signed regulator. -/
theorem star_pauliGreenOperatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    star (pauliGreenOperatorOfRegulator v m px py probeEnergy regulator hregulator) =
      pauliGreenOperatorOfRegulator v m px py probeEnergy (-regulator) (neg_ne_zero.mpr hregulator) := by
  have hreg := resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
    v m px py probeEnergy regulator hregulator
  have hneg := resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
    v m px py probeEnergy (-regulator) (neg_ne_zero.mpr hregulator)
  rw [← hreg, ← hneg]
  exact star_resolvent_spectralParameterOfRegulator
    (hamiltonianOperator v m px py)
    (hamiltonianOperator_isSelfAdjoint v m px py)
    probeEnergy regulator

end

end QuantumTheory.Models.MassiveDirac
