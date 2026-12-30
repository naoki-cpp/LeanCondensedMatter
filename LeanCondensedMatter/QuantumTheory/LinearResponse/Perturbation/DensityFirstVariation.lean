import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.AdjointConjugation
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.TimeDependent
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# First variation of the interaction-picture density operator

For a general bounded time-dependent perturbation

`H_λ(t) = H₀ + λ V(t)`,

define the bounded-operator representative of the perturbed interaction-picture density by

`ρ_λ(t) = U_{I,λ}(t) ρ₀ U_{I,λ}(t)†`.

This module differentiates that expression at zero physical coupling. The first variation is

`K_V(t) ρ₀ + ρ₀ K_V(t)†`,

where

`K_V(t) = -(i / ℏ) ∫₀ᵗ V_I(s) ds`.

When `K_V(t)` is skew-adjoint, this reduces to the Liouville commutator `[K_V(t), ρ₀]`.

The derivative is stated in the bounded-operator norm. Its value is trace class, and
trace cyclicity identifies its pairing with a bounded observable with the corresponding
variation of the expectation. For a Hermitian perturbation this is the commutator trace
identity used in Kubo, J. Phys. Soc. Jpn. 12, 570–586 (1957), Eqs. (2.17) and
(2.19)–(2.24), doi:10.1143/JPSJ.12.570. This pairing identity does not assert
differentiability in the trace norm. Bundling the finite-coupling density as a
`DensityOperator` requires additional normalization and positivity arguments.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]

/-- The bounded-operator representative of the interaction-picture perturbed density. -/
noncomputable def perturbedDensityOperator
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H))
    (lam t : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.adjointConjugate
    (timeDependentInteractionPropagator U hbar V lam t) ρ.op

/-- The general first variation of `U_{I,λ} ρ₀ U_{I,λ}†` at zero coupling. -/
noncomputable def densityOperatorFirstVariation
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H))
    (t : ℝ)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) : H →L[ℂ] H :=
  timeDependentPropagatorFirstVariation U hbar V t hInt * ρ.op +
    ρ.op * star (timeDependentPropagatorFirstVariation U hbar V t hInt)

@[simp]
theorem perturbedDensityOperator_zero_coupling
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) :
    perturbedDensityOperator U hbar ρ V 0 t = ρ.op := by
  simp [perturbedDensityOperator, ContinuousLinearMap.adjointConjugate]

/-- The interaction-picture density representative is differentiable at zero coupling, with first
variation `K_V ρ₀ + ρ₀ K_V†`. -/
theorem hasDerivAt_perturbedDensityOperator_zero_of_bound
    (ρ : DensityOperator H)
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Set.Icc (0 : ℝ) β)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) :
    HasDerivAt
      (fun lam : ℝ => perturbedDensityOperator U hbar ρ V lam t)
      (densityOperatorFirstVariation U hbar ρ V t hInt)
      0 := by
  have hU := hasDerivAt_timeDependentInteractionPropagator_zero_of_bound U hbar hV ht hInt
  simpa [perturbedDensityOperator, densityOperatorFirstVariation,
    ContinuousLinearMap.adjointConjugate] using
      ContinuousLinearMap.hasDerivAt_adjointConjugate hU (hasDerivAt_const (x := (0 : ℝ)) ρ.op)

/-- If the first propagator variation is skew-adjoint, the density variation is its commutator with
`ρ₀`. -/
theorem densityOperatorFirstVariation_eq_lie_of_star_eq_neg
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t)
    (hK : star (timeDependentPropagatorFirstVariation U hbar V t hInt) =
      -timeDependentPropagatorFirstVariation U hbar V t hInt) :
    densityOperatorFirstVariation U hbar ρ V t hInt =
      ⁅timeDependentPropagatorFirstVariation U hbar V t hInt, ρ.op⁆ := by
  rw [LieRing.of_associative_ring_bracket]
  simp only [densityOperatorFirstVariation, hK, mul_neg, sub_eq_add_neg]

/-- The density variation is trace class, without any Hermiticity assumption. -/
theorem isTraceClass_densityOperatorFirstVariation
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) :
    ContinuousLinearMap.IsTraceClass (densityOperatorFirstVariation U hbar ρ V t hInt) := by
  exact (ContinuousLinearMap.traceClassSubmodule (H := H)).add_mem
    (ρ.isTraceClass.comp_left _) (ρ.isTraceClass.comp_right _)

/-- Trace duality between the density first variation and the observable first variation.
This is an identity of trace pairings, not a trace-norm differentiability claim. -/
theorem trace_densityOperatorFirstVariation_comp_right
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) :
    ((isTraceClass_densityOperatorFirstVariation U hbar ρ V t hInt).comp_right A).trace =
      ρ.expectation
        (A * timeDependentPropagatorFirstVariation U hbar V t hInt +
          star (timeDependentPropagatorFirstVariation U hbar V t hInt) * A) := by
  let K := timeDependentPropagatorFirstVariation U hbar V t hInt
  rw [map_add, DensityOperator.expectation_apply, DensityOperator.expectation_apply,
    ← ρ.isTraceClass.trace_comp_left_right K A, ← ContinuousLinearMap.IsTraceClass.trace_add]
  apply ContinuousLinearMap.IsTraceClass.trace_congr
  simp only [densityOperatorFirstVariation, add_mul, mul_assoc, K]

/-- For a perturbation Hermitian almost everywhere on the window, the paired density variation
equals the expectation of the observable commutator with the first propagator variation. -/
theorem trace_densityOperatorFirstVariation_comp_right_of_isSelfAdjoint
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t)
    (hV : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 t → IsSelfAdjoint (V s)) :
    ((isTraceClass_densityOperatorFirstVariation U hbar ρ V t hInt).comp_right A).trace =
      ρ.expectation ⁅A, timeDependentPropagatorFirstVariation U hbar V t hInt⁆ := by
  rw [trace_densityOperatorFirstVariation_comp_right,
    star_timeDependentPropagatorFirstVariation_eq_neg_of_isSelfAdjoint U hbar V t hInt hV,
    neg_mul, LieRing.of_associative_ring_bracket, sub_eq_add_neg]

end
end LinearResponse
end QuantumTheory
