import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import LeanCondensedMatter.Transport.Resolvent.Basic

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

open QuantumTheory.Transport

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

/-- Polar Jacobian divided by one radial massive-Dirac denominator. -/
def massiveDiracRadialDenominatorKernel
    (v p : ℝ) (effectiveEnergy effectiveMass : ℂ) : ℂ :=
  (p : ℂ) * (massiveDiracRadialDenominator v p effectiveEnergy effectiveMass)⁻¹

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
    (axis : PauliAxis)
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) : ℂ :=
  have _hden := pauliGreenDenominatorOfRegulator_ne_zero v m px py probeEnergy regulator hregulator
  (pauliGreenDenominatorOfRegulator v m px py probeEnergy regulator)⁻¹ *
    ((InternalSpace.pauliAxisComponent axis (v * px) (v * py) m : ℝ) : ℂ)

/-- Physical-side identity-matrix coefficient. -/
def pauliGreenScalarCoefficient
    (side : SpectralSide) (v m px py probeEnergy broadening : ℝ) (hbroadening : broadening ≠ 0) : ℂ :=
  pauliGreenScalarCoefficientOfRegulator
    v m px py probeEnergy (side.regulator broadening) (side.regulator_ne_zero hbroadening)

/-- Physical-side direction-indexed Pauli-vector coefficient. -/
def pauliGreenPauliCoefficient
    (axis : PauliAxis) (side : SpectralSide)
    (v m px py probeEnergy broadening : ℝ) (hbroadening : broadening ≠ 0) : ℂ :=
  pauliGreenPauliCoefficientOfRegulator axis
    v m px py probeEnergy (side.regulator broadening) (side.regulator_ne_zero hbroadening)

/-- Pauli-basis Green-operator candidate at a nonzero signed regulator. -/
noncomputable def pauliGreenOperatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) : DiracHilbert →L[ℂ] DiracHilbert :=
  pauliGreenScalarCoefficientOfRegulator v m px py probeEnergy regulator hregulator • 1 +
    pauliGreenPauliCoefficientOfRegulator .x v m px py probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaX +
    pauliGreenPauliCoefficientOfRegulator .y v m px py probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaY +
    pauliGreenPauliCoefficientOfRegulator .z v m px py probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaZ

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
      (((v * px : ℝ) : ℂ)) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaX +
        (((v * py : ℝ) : ℂ)) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaY +
          (((m : ℝ) : ℂ)) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) sigmaZ := by
  unfold hamiltonianOperator hamiltonian
  rw [map_add, map_add, map_smul, map_smul, map_smul]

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

private theorem spectralShift_mul_pauliGreenOperatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    (algebraMap ℂ (DiracHilbert →L[ℂ] DiracHilbert)
          (spectralParameterOfRegulator probeEnergy regulator) -
        hamiltonianOperator v m px py) *
      pauliGreenOperatorOfRegulator v m px py probeEnergy regulator hregulator = 1 := by
  have hdenEq :
      spectralParameterOfRegulator probeEnergy regulator ^ 2 -
          (((v * px : ℝ) : ℂ)) ^ 2 - (((v * py : ℝ) : ℂ)) ^ 2 - (((m : ℝ) : ℂ)) ^ 2 =
        pauliGreenDenominatorOfRegulator v m px py probeEnergy regulator := by
    unfold pauliGreenDenominatorOfRegulator energySq
    push_cast
    ring
  have hden :
      spectralParameterOfRegulator probeEnergy regulator ^ 2 -
          (((v * px : ℝ) : ℂ)) ^ 2 - (((v * py : ℝ) : ℂ)) ^ 2 - (((m : ℝ) : ℂ)) ^ 2 ≠ 0 := by
    rw [hdenEq]
    exact pauliGreenDenominatorOfRegulator_ne_zero
      v m px py probeEnergy regulator hregulator
  have hmatrix := congrArg (Matrix.toEuclideanCLM : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert))
    (InternalSpace.pauliShiftMatrix_mul_closedInverse
      (spectralParameterOfRegulator probeEnergy regulator)
      (((v * px : ℝ) : ℂ)) (((v * py : ℝ) : ℂ)) (((m : ℝ) : ℂ)) hden)
  rw [pauliGreenOperatorOfRegulator_eq_closedForm, ← hdenEq, hamiltonianOperator_eq_pauli,
    Algebra.algebraMap_eq_smul_one]
  simpa only [map_mul, map_add, map_sub, map_smul, map_one] using hmatrix

/-- The resolvent at an arbitrary nonzero signed regulator equals the explicit Pauli Green operator. -/
theorem resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    resolvent (hamiltonianOperator v m px py)
        (spectralParameterOfRegulator probeEnergy regulator) =
      pauliGreenOperatorOfRegulator v m px py probeEnergy regulator hregulator := by
  have hres : spectralParameterOfRegulator probeEnergy regulator ∈
      resolventSet ℂ (hamiltonianOperator v m px py) := by
    apply spectrum.notMem_iff.mp
    apply QuantumTheory.not_mem_spectrum_of_isSelfAdjoint_of_im_ne_zero
      (hamiltonianOperator v m px py)
      (hamiltonianOperator_isSelfAdjoint v m px py)
    rw [spectralParameterOfRegulator_im]
    exact hregulator
  rw [spectrum.resolvent_eq hres]
  exact left_inv_eq_right_inv hres.val_inv_mul
    (spectralShift_mul_pauliGreenOperatorOfRegulator
      v m px py probeEnergy regulator hregulator)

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
