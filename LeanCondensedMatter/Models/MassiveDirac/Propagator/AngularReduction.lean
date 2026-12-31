import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Model.Kinematics
import LeanCondensedMatter.Models.MassiveDirac.Propagator.Symmetry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Angular reduction of the massive-Dirac continuum Green operator

This file supplies the bridge between the two-dimensional continuum momentum integral and its radial
form. The analytic owner is the Green operator at a nonzero signed regulator `γ`. For polar
momentum

```text
pₓ = p cos θ,   pᵧ = p sin θ,
```

the scalar and `σ_z` Green coefficients are independent of `θ`, while the in-plane Pauli channels
are proportional to `cos θ` and `sin θ`. Their explicit full-angle interval integrals vanish, so

```text
∫₀²π dθ G(E, γ; p cos θ, p sin θ)
  = 2π (g₀(p,0) I + g_z(p,0) σ_z).
```

The coefficient and operator identities assume a nonzero signed regulator. Physical
retarded/advanced consumers specialize through `SpectralSide.regulator` only where branch semantics
are actually needed. No radial integration, disorder normalization, UV limit, or zero-broadening
limit is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

open AngularHarmonics

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- Components of the diagonal part of a Pauli expansion, in the basis `I, σ_z`. -/
inductive DiagonalPauliComponent where
  | scalar
  | z
  deriving DecidableEq

theorem pauliGreenDenominatorOfRegulator_polar
    (v m p θ probeEnergy regulator : ℝ) :
    pauliGreenDenominatorOfRegulator v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy regulator =
      pauliGreenDenominatorOfRegulator v m p 0 probeEnergy regulator := by
  simp [pauliGreenDenominatorOfRegulator]

theorem pauliGreenScalarCoefficientOfRegulator_polar
    (v m p θ probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    pauliGreenScalarCoefficientOfRegulator v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy regulator hregulator =
      pauliGreenScalarCoefficientOfRegulator v m p 0 probeEnergy regulator hregulator := by
  have _hn (x y : ℝ) := pauliGreenDenominatorOfRegulator_ne_zero v m x y probeEnergy regulator hregulator
  simp [pauliGreenScalarCoefficientOfRegulator, pauliGreenDenominatorOfRegulator_polar]

/-- Polar-angle dependence of every Pauli-vector Green coefficient. The `y` channel shares the
positive-x-axis radial amplitude of the `x` channel, while the `z` channel is angle independent. -/
theorem pauliGreenPauliCoefficientOfRegulator_polar
    (axis : InternalSpace.PauliAxis) (v m p θ probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    pauliGreenPauliCoefficientOfRegulator
        axis v m (p * Real.cos θ) (p * Real.sin θ) probeEnergy regulator hregulator =
      match axis with
      | .x => ((Real.cos θ : ℝ) : ℂ) *
          pauliGreenPauliCoefficientOfRegulator .x v m p 0 probeEnergy regulator hregulator
      | .y => ((Real.sin θ : ℝ) : ℂ) *
          pauliGreenPauliCoefficientOfRegulator .x v m p 0 probeEnergy regulator hregulator
      | .z => pauliGreenPauliCoefficientOfRegulator .z v m p 0 probeEnergy regulator hregulator := by
  have _hn (x y : ℝ) := pauliGreenDenominatorOfRegulator_ne_zero v m x y probeEnergy regulator hregulator
  cases axis <;>
    simp [pauliGreenPauliCoefficientOfRegulator, InternalSpace.pauliAxisComponent,
      pauliGreenDenominatorOfRegulator_polar] <;>
    ring

/-- Exact polar-angle decomposition of the nonzero-regulator clean Green operator. -/
theorem pauliGreenOperatorOfRegulator_polar_eq
    (v m p θ probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    pauliGreenOperatorOfRegulator v m (p * Real.cos θ) (p * Real.sin θ)
        probeEnergy regulator hregulator =
      inversionSymmetrizedPauliGreenOperatorOfRegulator v m p 0 probeEnergy regulator hregulator +
        (((Real.cos θ : ℝ) : ℂ) •
          (pauliGreenPauliCoefficientOfRegulator .x v m p 0 probeEnergy regulator hregulator •
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX)) +
        (((Real.sin θ : ℝ) : ℂ) •
          (pauliGreenPauliCoefficientOfRegulator .x v m p 0 probeEnergy regulator hregulator •
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliY)) := by
  rw [inversionSymmetrizedPauliGreenOperatorOfRegulator_eq_evenChannels]
  rw [pauliGreenOperatorOfRegulator]
  rw [pauliGreenScalarCoefficientOfRegulator_polar,
    pauliGreenPauliCoefficientOfRegulator_polar .x,
    pauliGreenPauliCoefficientOfRegulator_polar .y,
    pauliGreenPauliCoefficientOfRegulator_polar .z]
  module

theorem continuous_pauliGreenOperatorOfRegulator_polar (v m p probeEnergy regulator : ℝ)
    (hregulator : regulator ≠ 0) :
    Continuous (fun θ : ℝ => pauliGreenOperatorOfRegulator v m (p * Real.cos θ) (p * Real.sin θ)
      probeEnergy regulator hregulator) := by
  simp_rw [pauliGreenOperatorOfRegulator_polar_eq]
  fun_prop

/-- Full polar-angle integral of the clean Green operator at fixed radial momentum and nonzero
signed regulator. -/
noncomputable def continuumAngularGreenIntegralOfRegulator
    (v m p probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) : DiracHilbert →L[ℂ] DiracHilbert :=
  have _hi := (continuous_pauliGreenOperatorOfRegulator_polar v m p probeEnergy regulator
    hregulator).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    pauliGreenOperatorOfRegulator v m (p * Real.cos θ) (p * Real.sin θ)
      probeEnergy regulator hregulator

/-- Explicit angular integration removes both in-plane Pauli channels and produces the factor `2π`
at nonzero signed regulator. -/
theorem continuumAngularGreenIntegralOfRegulator_eq
    (v m p probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0) :
    continuumAngularGreenIntegralOfRegulator v m p probeEnergy regulator hregulator =
      (2 * Real.pi) •
        inversionSymmetrizedPauliGreenOperatorOfRegulator v m p 0 probeEnergy regulator hregulator := by
  have _hi := (continuous_pauliGreenOperatorOfRegulator_polar v m p probeEnergy regulator
    hregulator).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  let even : DiracHilbert →L[ℂ] DiracHilbert :=
    inversionSymmetrizedPauliGreenOperatorOfRegulator v m p 0 probeEnergy regulator hregulator
  let xPart : DiracHilbert →L[ℂ] DiracHilbert :=
    pauliGreenPauliCoefficientOfRegulator .x v m p 0 probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX
  let yPart : DiracHilbert →L[ℂ] DiracHilbert :=
    pauliGreenPauliCoefficientOfRegulator .x v m p 0 probeEnergy regulator hregulator •
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliY
  let harmonics : (ℤ →₀ (DiracHilbert →L[ℂ] DiracHilbert)) :=
    Finsupp.ofQuadratic (even)
      ![xPart, 0]
      ![yPart, 0]
  have hc : Continuous (fun θ : ℝ => harmonics.fourierSum AngularHarmonics.quadraticModes θ) := by
    simp_rw [Finsupp.fourierSum_quadratic]
    fun_prop
  have _hfourier := hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have hpolar : Continuous (fun θ : ℝ =>
      even + (Real.cos θ : ℂ) • xPart + (Real.sin θ : ℂ) • yPart) := by fun_prop
  have _hp := hpolar.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  unfold continuumAngularGreenIntegralOfRegulator
  simp_rw [pauliGreenOperatorOfRegulator_polar_eq v m p _ probeEnergy regulator hregulator]
  simpa [harmonics, Finsupp.fourierSum_quadratic, even, -Complex.ofReal_cos, -Complex.ofReal_sin]
    using harmonics.integral_fourierSum AngularHarmonics.zero_mem_quadraticModes

end

end QuantumTheory.Models.MassiveDirac
