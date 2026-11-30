import LeanCondensedMatter.Analysis.Operator.Conjugation.AdjointConjugation
import LeanCondensedMatter.Analysis.Operator.TraceClass.Ops
import LeanCondensedMatter.QuantumTheory.DensityOperator.Pure
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free

set_option linter.style.header false

/-!
# Schrödinger and Heisenberg picture equivalence

All density states evolve by `ρ(t) = U(t) ρ U(t)†`, preserving positivity, trace normalization,
and purity when the initial state is pure. Normalized vector evolution is a representation formula
for rank-one density evolution.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)

/-- Density-operator evolution of a rank-one state agrees exactly with evolution of its normalized
state-vector representative. -/
@[simp]
theorem evolveDensityOperator_pure (ψ : ↥(Metric.sphere (0 : H) 1)) (t : ℝ) :
    evolveDensityOperator system (pure ψ) t =
      pure ⟨freePropagator system t ψ.1, by simpa using norm_eq_of_mem_sphere ψ⟩ := by
  apply DensityOperator.ext
  change adjointConjugate (freePropagator system t)
      (InnerProductSpace.rankOne ℂ ψ.1 ψ.1) =
    InnerProductSpace.rankOne ℂ
      (freePropagator system t ψ.1) (freePropagator system t ψ.1)
  exact ContinuousLinearMap.adjointConjugate_rankOne
    (freePropagator system t) ψ.1 ψ.1

/-- Bounded unitary density evolution preserves the pure-density predicate. -/
theorem isPureDensity_evolveDensityOperator (ρ : DensityOperator H) (hρ : IsPureDensity ρ)
    (t : ℝ) : IsPureDensity (evolveDensityOperator system ρ t) := by
  obtain ⟨ψ, rfl⟩ := hρ
  exact ⟨⟨freePropagator system t ψ.1, by simpa using norm_eq_of_mem_sphere ψ⟩,
    evolveDensityOperator_pure system ψ t⟩

/-- The complex density-state expectation is identical in the Schrödinger and Heisenberg
pictures for every bounded operator. -/
theorem expectation_evolveDensityOperator_eq_heisenberg
    (ρ : DensityOperator H) (A : H →L[ℂ] H) (t : ℝ) :
    (evolveDensityOperator system ρ t).expectation A =
      ρ.expectation (heisenbergEvolution (freePropagatorGroup system) t A) := by
  rw [DensityOperator.expectation_apply, DensityOperator.expectation_apply]
  simpa only [evolveDensityOperator, DensityOperator.unitaryConjugate, freePropagatorGroup_apply,
    ContinuousLinearMap.adjointConjugate,
    heisenbergEvolution_freePropagatorGroup_apply, ← star_freePropagator system t, mul_assoc] using
    (((ρ.isTraceClass.comp_right (star (freePropagator system t))).comp_right A).trace_comp_comm
      (freePropagator system t)).symm

end
end LinearResponse
end QuantumTheory
