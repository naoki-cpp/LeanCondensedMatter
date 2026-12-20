import LeanCondensedMatter.QuantumTheory.Dynamics.Stationarity
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.BilinearMap

set_option linter.style.header false

/-!
# Retarded susceptibility for unitary-group dynamics

This module names the two-time commutator kernel underlying the source-coupled Kubo formula and
extends it by zero outside the causal region `s ≤ t`.

For an ordinary normalized expectation `ω`,

`χ_AB(t,s) = (i / ℏ) ω(A_I(t) B_I(s) - B_I(s) A_I(t))`

and

`χᴿ_AB(t,s) = if s ≤ t then χ_AB(t,s) else 0`.

For `H′ = -F B`, the sign agrees with Panhans–Ortmann (arXiv:2104.08608, Eqs. 1–3)
after reversing their `[B(0), A(τ)]` commutator. Here the causal extension uses
`θ(0) = 1`; this endpoint convention is not a separate contact term.
Both operator slots are complex-linear.
The source response is the causal convolution `∫₀ᵗ f(s) χᴿ_AB(t,s) ds`. Under stationarity, the
two-time kernel is reduced to a function of the time difference without adding a separate
correlation-function invariance axiom.

The propagator group and the real time-scale parameter `hbar` are supplied independently.
The algebraic formulas require neither a bounded generator nor continuity. Physical applications
supply `hbar > 0` and the correspondingly scaled propagators. Continuity of the scalar kernel is
derived here from an explicit norm-continuous observable orbit; strong continuity of the
propagators alone is not asserted to imply that hypothesis. Integral expressions are Mathlib's
totalized integrals; their physical interpretation requires separate integrability assumptions.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

open Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The two-time commutator susceptibility before imposing causal support. -/
noncomputable def commutatorSusceptibility
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (t s : ℝ) : ℂ :=
  (Complex.I / (hbar : ℂ)) *
    expectation
      ⁅heisenbergEvolution U t A,
        heisenbergEvolution U s B⁆

/-- Exchanging both observable and time slots reverses the ungated commutator.
This is not a symmetry of the retarded kernel's one-sided support. -/
theorem commutatorSusceptibility_swap (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (t s : ℝ) :
    commutatorSusceptibility U hbar expectation A B t s =
      -commutatorSusceptibility U hbar expectation B A s t := by
  rw [commutatorSusceptibility, commutatorSusceptibility, ← mul_neg, ← map_neg, lie_skew]

/-- Joint continuity along norm-continuous observable orbits in the two time slots.
Neither stationarity nor continuity of the propagator in operator norm is required. -/
theorem continuous_commutatorSusceptibility {X : Type*} [TopologicalSpace X] {t s : X → ℝ}
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (A B : H →L[ℂ] H)
    (hA : Continuous (fun x => heisenbergEvolution U (t x) A))
    (hB : Continuous (fun x => heisenbergEvolution U (s x) B)) :
    Continuous (fun x => commutatorSusceptibility U hbar expectation A B (t x) (s x)) := by
  unfold commutatorSusceptibility
  exact (expectation.toContinuousLinearMap.continuous.comp
    ((hA.mul hB).sub (hB.mul hA))).const_mul _

/-- A unitary group gives uniform scalar commutator bounds without any continuity assumption. -/
theorem norm_commutatorSusceptibility_le
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (A B : H →L[ℂ] H) (t s : ℝ) :
    ‖commutatorSusceptibility U hbar expectation A B t s‖ ≤
      ‖Complex.I / (hbar : ℂ)‖ * ‖expectation.toContinuousLinearMap‖ *
        (2 * ‖A‖ * ‖B‖) := by
  rw [commutatorSusceptibility, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (expectation.toContinuousLinearMap.le_opNorm_of_le (norm_lie_heisenbergEvolution_le U A B t s))
    (norm_nonneg _)

/-- The retarded susceptibility is the commutator susceptibility in the causal region and zero
when the source time lies after the observation time. -/
noncomputable def retardedSusceptibility
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (t s : ℝ) : ℂ :=
  if s ≤ t then commutatorSusceptibility U hbar expectation A B t s else 0

@[simp]
theorem retardedSusceptibility_eq_commutatorSusceptibility_of_le
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) {t s : ℝ} (h : s ≤ t) :
    retardedSusceptibility U hbar expectation A B t s =
      commutatorSusceptibility U hbar expectation A B t s := by
  simp [retardedSusceptibility, h]

/-- The equal-time retarded kernel is the expectation of the source-induced
commutator variation of a fixed observable, with an arbitrary source factor.
The sign corresponds to a Hamiltonian perturbation `-f B`. -/
theorem retardedSusceptibility_sameTime_eq_commutatorVariation
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (D B : H →L[ℂ] H) (factor : ℂ) (t : ℝ) :
    expectation (heisenbergEvolution U t
      (factor • ((Complex.I / (hbar : ℂ)) • ⁅-B, D⁆))) =
      factor * retardedSusceptibility U hbar expectation D B t t := by
  rw [neg_lie, lie_skew D B, retardedSusceptibility_eq_commutatorSusceptibility_of_le
    U hbar expectation D B (le_refl t), commutatorSusceptibility,
    lie_heisenbergEvolution_eq_relativeTime, sub_self, heisenbergEvolution_zero]
  let L := (heisenbergEvolution U t).toAlgEquiv.toLinearEquiv
  change expectation.toContinuousLinearMap
    (L (factor • ((Complex.I / (hbar : ℂ)) • ⁅D, B⁆))) =
      factor * ((Complex.I / (hbar : ℂ)) *
        expectation.toContinuousLinearMap (L ⁅D, B⁆))
  simp only [map_smul, smul_eq_mul]

/-- The retarded susceptibility has causal support: it vanishes when `t < s`. -/
@[simp]
theorem retardedSusceptibility_eq_zero_of_lt
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) {t s : ℝ} (h : t < s) :
    retardedSusceptibility U hbar expectation A B t s = 0 := by
  simp [retardedSusceptibility, not_le.mpr h]

/-- A stationary expectation reduces the two-time commutator susceptibility to a function of the
time difference. -/
theorem commutatorSusceptibility_eq_timeDifference_of_stationary
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary U expectation)
    (A B : H →L[ℂ] H) (t s : ℝ) :
    commutatorSusceptibility U hbar expectation A B t s =
      commutatorSusceptibility U hbar expectation A B (t - s) 0 := by
  rw [commutatorSusceptibility, commutatorSusceptibility, heisenbergEvolution_zero,
    lie_heisenbergEvolution_eq_relativeTime, hstationary s]

/-- Under stationarity, the retarded kernel is the causal extension of a one-time-difference
susceptibility. -/
theorem retardedSusceptibility_eq_timeDifference_of_stationary
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary U expectation)
    (A B : H →L[ℂ] H) (t s : ℝ) :
    retardedSusceptibility U hbar expectation A B t s =
      retardedSusceptibility U hbar expectation A B (t - s) 0 := by
  simp only [retardedSusceptibility, sub_nonneg,
    commutatorSusceptibility_eq_timeDifference_of_stationary U hbar expectation hstationary A B t s]

/-- The retarded response kernel is complex-bilinear in the measured and source operators. -/
noncomputable def retardedSusceptibilityBilinearMap
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (t s : ℝ) :
    (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) →ₗ[ℂ] ℂ := by
  refine LinearMap.mk₂ ℂ (fun A B => retardedSusceptibility U hbar expectation A B t s)
    ?_ ?_ ?_ ?_
  all_goals
    intros
    by_cases h : s ≤ t
    · simp [retardedSusceptibility, commutatorSusceptibility, h,
        add_lie, lie_add, smul_lie, lie_smul, mul_add, add_mul, smul_eq_mul, mul_left_comm]
    · simp [retardedSusceptibility, h]

end
end LinearResponse
end QuantumTheory
