import LeanCondensedMatter.Math.OperatorTheory.FunctionSpace.L2Multiplication
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option linter.style.header false

/-!
# Bounded multiplication operators on one-dimensional continuum `L²`

This module specializes the measure-space-independent multiplication-operator infrastructure from
`OperatorTheory.FunctionSpace.L2Multiplication` to Lebesgue measure on `ℝ`. The names here retain the
continuum quantum-mechanics vocabulary used by the Hamiltonian and probability layers.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace

/-- Complex one-dimensional square-integrable wavefunctions. -/
abbrev ContinuumL2Wavefunction1D := L2Multiplication.ComplexL2 (volume : Measure ℝ)

/-- Essentially bounded complex multipliers on one-dimensional space. -/
abbrev ContinuumLInfMultiplier1D := L2Multiplication.ComplexLInf (volume : Measure ℝ)

/-- Multiplication by an `L∞` function as a bounded operator on continuum `L²`. -/
noncomputable abbrev l2MultiplicationOperator1D
    (f : ContinuumLInfMultiplier1D) :
    ContinuumL2Wavefunction1D →L[ℂ] ContinuumL2Wavefunction1D :=
  L2Multiplication.multiplicationOperator (volume : Measure ℝ) f

/-- A real essentially bounded function, embedded into `ℂ`, as an `L∞` multiplier. -/
noncomputable abbrev realLInfMultiplier1D
    (f : ℝ → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ)) :
    ContinuumLInfMultiplier1D :=
  hf.toLp (fun x => (f x : ℂ))

/-- Multiplication by a bounded real function is symmetric on one-dimensional continuum `L²`. -/
theorem realL2MultiplicationOperator1D_symmetric
    (f : ℝ → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (ψ φ : ContinuumL2Wavefunction1D) :
    inner ℂ (l2MultiplicationOperator1D (realLInfMultiplier1D f hf) ψ) φ =
      inner ℂ ψ (l2MultiplicationOperator1D (realLInfMultiplier1D f hf) φ) := by
  exact L2Multiplication.realMultiplicationOperator_symmetric
    (volume : Measure ℝ) f hf ψ φ

end
end Continuum
end SingleParticle
end QuantumMechanics
