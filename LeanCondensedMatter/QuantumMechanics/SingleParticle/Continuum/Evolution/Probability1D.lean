import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Evolution.Interface1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Probability1D
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

set_option linter.style.header false

/-!
# Born probability under continuum Schrödinger evolution

This file contains only the dynamical consequence of the abstract unitary evolution: exact
conservation of total Born probability.  The dynamics-independent bridges

`totalProbability1D = ‖ψ‖²`

for `L²` wavefunctions and their Schwartz specialization are owned below dynamics in the
`L²` probability bridge layer.

The smeared density is differentiated directly as a bounded multiplication expectation using
strong Hilbert-space differentiation on the Hamiltonian domain. No pointwise time derivative
or Schwartz-valued trajectory is assumed. The spatial Green identity converting the kinetic
matrix element into the first-derivative current is a separate analytic step.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace SchwartzMap

variable {κ : ℝ} {potential : ℝ → ℝ}
variable {hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)}
variable (evolution : ContinuumSchrodingerEvolution1D κ potential hpotential)

/-- The `L²` Born probability is preserved by the abstract continuum Schrödinger propagator. -/
theorem ContinuumSchrodingerEvolution1D.totalProbability1D_l2_propagator
    (t : ℝ) (ψ : ContinuumL2Wavefunction1D) :
    totalProbability1D (fun x => evolution.propagator t ψ x) =
      totalProbability1D (fun x => ψ x) := by
  rw [totalProbability1D_l2_coe_eq_norm_sq, totalProbability1D_l2_coe_eq_norm_sq]
  rw [evolution.norm_propagator_apply]

/-- A Schwartz-valued family representing the abstract unitary evolution has exactly conserved
whole-space probability. -/
theorem ContinuumSchrodingerEvolution1D.totalProbability1D_schwartz_eq_initial
    (ψ : ℝ → SchwartzMap ℝ ℂ)
    (hrep : ∀ t,
      (ψ t).toLp 2 (volume : Measure ℝ) =
        evolution.propagator t ((ψ 0).toLp 2 (volume : Measure ℝ)))
    (t : ℝ) :
    totalProbability1D (fun x => ψ t x) =
      totalProbability1D (fun x => ψ 0 x) := by
  rw [totalProbability1D_schwartz_eq_toLp_norm_sq,
    totalProbability1D_schwartz_eq_toLp_norm_sq]
  rw [hrep t, evolution.norm_propagator_apply]

/-- The bounded real-test probability density has a strong-time derivative on the Hamiltonian
domain. This is the weak density-rate identity before spatial integration by parts. -/
theorem ContinuumSchrodingerEvolution1D.hasDerivAt_smearedProbabilityDensity1D
    (t : ℝ) (ψ : continuumH2Domain1D) (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ)) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test
        (fun x => evolution.propagator τ (ψ : ContinuumL2Wavefunction1D) x))
      ((inner ℂ (evolution.propagator t (ψ : ContinuumL2Wavefunction1D))
        (l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
          (-(Complex.I / (evolution.hbar : ℂ)) •
            continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
              ⟨evolution.propagator t (ψ : ContinuumL2Wavefunction1D),
                evolution.preserves_domain t ψ⟩)) +
        inner ℂ (-(Complex.I / (evolution.hbar : ℂ)) •
          continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
            ⟨evolution.propagator t (ψ : ContinuumL2Wavefunction1D),
              evolution.preserves_domain t ψ⟩)
          (l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
            (evolution.propagator t (ψ : ContinuumL2Wavefunction1D)))).re) t := by
  let M := l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
  have hψ := evolution.hasDerivAt_propagator_apply t ψ
  have hM := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
  have hinner := HasDerivAt.inner ℂ hψ hM
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hfun : (fun τ => (inner ℂ
      (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D))
      (M (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D)))).re) =
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test
        (fun x => evolution.propagator τ (ψ : ContinuumL2Wavefunction1D) x)) := by
    funext τ
    dsimp only [M]
    rw [inner_realTestMultiplicationOperator1D_eq_wholeSpaceSmearedProbabilityDensity1D]
    simp
  change HasDerivAt (fun τ => (inner ℂ
    (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D))
    (M (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D)))).re) _ t at hreal
  rw [hfun] at hreal
  exact hreal

end
end Continuum
end SingleParticle
end QuantumMechanics
