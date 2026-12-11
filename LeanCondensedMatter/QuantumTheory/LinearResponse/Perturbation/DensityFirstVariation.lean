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

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The bounded-operator representative of the interaction-picture perturbed density. -/
noncomputable def perturbedDensityOperator
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H))
    (lam t : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.adjointConjugate
    (timeDependentInteractionPropagator U hbar V lam t) ρ.op

/-- The general first variation of `U_{I,λ} ρ₀ U_{I,λ}†` at zero coupling. -/
noncomputable def densityOperatorFirstVariation
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H))
    (t : ℝ) : H →L[ℂ] H :=
  timeDependentPropagatorFirstVariation U hbar V t * ρ.op +
    ρ.op * star (timeDependentPropagatorFirstVariation U hbar V t)

@[simp]
theorem perturbedDensityOperator_zero_coupling
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) :
    perturbedDensityOperator U hbar ρ V 0 t = ρ.op := by
  simp [perturbedDensityOperator, ContinuousLinearMap.adjointConjugate]

/-- The interaction-picture density representative is differentiable at zero coupling, with first
variation `K_V ρ₀ + ρ₀ K_V†`. -/
theorem hasDerivAt_perturbedDensityOperator_zero_of_bound
    (ρ : DensityOperator H)
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Set.Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Set.Icc (0 : ℝ) β) :
    HasDerivAt
      (fun lam : ℝ => perturbedDensityOperator U hbar ρ V lam t)
      (densityOperatorFirstVariation U hbar ρ V t)
      0 := by
  have hU : HasDerivAt
      (fun lam : ℝ => timeDependentInteractionPropagator U hbar V lam t)
      (timeDependentPropagatorFirstVariation U hbar V t)
      0 :=
    hasDerivAt_timeDependentInteractionPropagator_zero_of_bound U hbar hM hV ht
  simpa [perturbedDensityOperator, densityOperatorFirstVariation,
    ContinuousLinearMap.adjointConjugate] using
      ContinuousLinearMap.hasDerivAt_adjointConjugate hU (hasDerivAt_const (x := (0 : ℝ)) ρ.op)

/-- If the first propagator variation is skew-adjoint, the density variation is its commutator with
`ρ₀`. -/
theorem densityOperatorFirstVariation_eq_lie_of_star_eq_neg
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ)
    (hK : star (timeDependentPropagatorFirstVariation U hbar V t) =
      -timeDependentPropagatorFirstVariation U hbar V t) :
    densityOperatorFirstVariation U hbar ρ V t =
      ⁅timeDependentPropagatorFirstVariation U hbar V t, ρ.op⁆ := by
  rw [LieRing.of_associative_ring_bracket]
  simp only [densityOperatorFirstVariation, hK, mul_neg, sub_eq_add_neg]

/-- Under the sufficient physical condition `V(t)† = V(t)`, the first density variation is the
Liouville commutator `[K_V(t), ρ₀]`. -/
theorem densityOperatorFirstVariation_eq_lie_of_isSelfAdjoint
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H))
    (hV : ∀ s, IsSelfAdjoint (V s)) (t : ℝ) :
    densityOperatorFirstVariation U hbar ρ V t =
      ⁅timeDependentPropagatorFirstVariation U hbar V t, ρ.op⁆ :=
  densityOperatorFirstVariation_eq_lie_of_star_eq_neg U hbar ρ V t
    (star_timeDependentPropagatorFirstVariation_eq_neg_of_isSelfAdjoint U hbar V hV t)


/-- The density variation is trace class, without any Hermiticity assumption. -/
theorem isTraceClass_densityOperatorFirstVariation
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) :
    ContinuousLinearMap.IsTraceClass (densityOperatorFirstVariation U hbar ρ V t) := by
  exact (ContinuousLinearMap.traceClassSubmodule (H := H)).add_mem
    (ρ.isTraceClass.comp_left _) (ρ.isTraceClass.comp_right _)

/-- Trace duality between the density first variation and the observable first variation.
This is an identity of trace pairings, not a trace-norm differentiability claim. -/
theorem trace_densityOperatorFirstVariation_comp_right
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H) :
    ((isTraceClass_densityOperatorFirstVariation U hbar ρ V t).comp_right A).trace =
      ρ.expectation
        (A * timeDependentPropagatorFirstVariation U hbar V t +
          star (timeDependentPropagatorFirstVariation U hbar V t) * A) := by
  let K := timeDependentPropagatorFirstVariation U hbar V t
  let X : ContinuousLinearMap.traceClassSubmodule (H := H) :=
    ⟨K * (ρ.op * A), (ρ.isTraceClass.comp_right A).comp_left K⟩
  let Y : ContinuousLinearMap.traceClassSubmodule (H := H) :=
    ⟨ρ.op * (star K * A), ρ.isTraceClass.comp_right (star K * A)⟩
  have hXY :
      (⟨densityOperatorFirstVariation U hbar ρ V t * A,
        (isTraceClass_densityOperatorFirstVariation U hbar ρ V t).comp_right A⟩ :
        ContinuousLinearMap.traceClassSubmodule (H := H)) = X + Y := by
    apply Subtype.ext
    change densityOperatorFirstVariation U hbar ρ V t * A =
      K * (ρ.op * A) + ρ.op * (star K * A)
    simp only [densityOperatorFirstVariation, add_mul, mul_assoc, K]
  have hrotate : ((ρ.isTraceClass.comp_right A).comp_left K).trace =
      (ρ.isTraceClass.comp_right (A * K)).trace := by
    calc
      _ = ((ρ.isTraceClass.comp_right A).comp_right K).trace :=
        ((ρ.isTraceClass.comp_right A).trace_comp_comm K).symm
      _ = _ := by
        apply ContinuousLinearMap.IsTraceClass.trace_congr
        exact mul_assoc _ _ _
  change ContinuousLinearMap.traceClassTrace
    (⟨densityOperatorFirstVariation U hbar ρ V t * A,
      (isTraceClass_densityOperatorFirstVariation U hbar ρ V t).comp_right A⟩ :
      ContinuousLinearMap.traceClassSubmodule (H := H)) =
    ρ.expectation (A * K + star K * A)
  rw [hXY, map_add]
  change ((ρ.isTraceClass.comp_right A).comp_left K).trace +
    (ρ.isTraceClass.comp_right (star K * A)).trace =
    ρ.expectation (A * K + star K * A)
  rw [hrotate, map_add, DensityOperator.expectation_apply, DensityOperator.expectation_apply]

/-- For a Hermitian perturbation, the trace of the density variation paired with an observable
equals the expectation of the observable commutator with the first propagator variation. -/
theorem trace_densityOperatorFirstVariation_comp_right_of_isSelfAdjoint
    (ρ : DensityOperator H) (V : ℝ → (H →L[ℂ] H)) (t : ℝ) (A : H →L[ℂ] H)
    (hV : ∀ s, IsSelfAdjoint (V s)) :
    ((isTraceClass_densityOperatorFirstVariation U hbar ρ V t).comp_right A).trace =
      ρ.expectation ⁅A, timeDependentPropagatorFirstVariation U hbar V t⁆ := by
  rw [trace_densityOperatorFirstVariation_comp_right,
    star_timeDependentPropagatorFirstVariation_eq_neg_of_isSelfAdjoint U hbar V hV t,
    neg_mul, LieRing.of_associative_ring_bracket, sub_eq_add_neg]

end
end LinearResponse
end QuantumTheory
