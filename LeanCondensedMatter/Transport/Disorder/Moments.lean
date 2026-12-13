import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Finite
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Normed.Operator.Mul

set_option linter.style.header false

/-!
# Finite-disorder moments and centering

This module owns the finite second-moment map shared by Born and SCBA transport
approximations, together with the explicit centering property used by first-Born averaging.
The second moment is constructed canonically as a bounded complex-linear operator on bounded
operators; its finite-average formula and adjoint compatibility are theorems rather than supplied
data.

No resolvent, Born closure, self-consistency, or thermodynamic-limit structure is introduced here.
-/

namespace QuantumTheory
namespace Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Normalized finite second-moment map `X ↦ E[Vω X Vω]`, represented canonically as a
bounded complex-linear map on bounded operators. This is exact finite-ensemble data and carries no
Born or self-consistency approximation. -/
noncomputable def secondMoment :
    (H →L[ℂ] H) →L[ℂ] (H →L[ℂ] H) :=
  ensemble.average (fun ω =>
    (ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H))
      (ensemble.impurityPotential ω).1 (ensemble.impurityPotential ω).1)

/-- Weighted second moment `E[uω²]` of a supplied real scalar impurity amplitude. -/
noncomputable def scalarSecondMomentStrength (amplitude : Ω → ℝ) : ℂ :=
  ensemble.average (fun ω => (amplitude ω : ℂ) ^ 2)

/-- The second-moment map is the normalized finite operator average `E[Vω X Vω]`. -/
theorem secondMoment_eq_average
    (kernel : H →L[ℂ] H) :
    ensemble.secondMoment kernel =
      ensemble.average (fun ω =>
        (ensemble.impurityPotential ω).1 * kernel *
          (ensemble.impurityPotential ω).1) := by
  simp [secondMoment, average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply]

/-- The second-moment map preserves signed imaginary quadratic-form nonpositivity. -/
theorem secondMoment_dissipative
    (γ : ℝ) (kernel : H →L[ℂ] H)
    (hkernel : ∀ ψ : H, γ * (inner ℂ ψ (kernel ψ)).im ≤ 0) (ψ : H) :
    γ * (inner ℂ ψ (ensemble.secondMoment kernel ψ)).im ≤ 0 := by
  rw [ensemble.secondMoment_eq_average]
  change γ * (inner ℂ ψ ((∑ ω, (ensemble.probability ω : ℂ) •
    ((ensemble.impurityPotential ω).1 * kernel * (ensemble.impurityPotential ω).1)) ψ)).im ≤ 0
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Finset.mul_sum]
  apply Finset.sum_nonpos
  intro ω _
  let V := (ensemble.impurityPotential ω).1
  have hV : IsSelfAdjoint V := (ensemble.impurityPotential ω).2
  have hinner : inner ℂ ψ (V (kernel (V ψ))) = inner ℂ (V ψ) (kernel (V ψ)) := by
    simpa only [← ContinuousLinearMap.star_eq_adjoint, hV.star_eq] using
      (ContinuousLinearMap.adjoint_inner_right V ψ (kernel (V ψ)))
  change γ * (ensemble.probability ω * (inner ℂ ψ (V (kernel (V ψ)))).im) ≤ 0
  rw [hinner, mul_left_comm]
  exact mul_nonpos_of_nonneg_of_nonpos (ensemble.probability_nonneg ω) (hkernel (V ψ))

/-- If every impurity potential is scalar, `Vω = uω I`, the second-moment map is scalar
multiplication by `E[uω²]`. -/
theorem secondMoment_eq_scalarSecondMomentStrength_smul
    (amplitude : Ω → ℝ)
    (hscalar : ∀ ω,
      (ensemble.impurityPotential ω).1 =
        (amplitude ω : ℂ) • (1 : H →L[ℂ] H))
    (kernel : H →L[ℂ] H) :
    ensemble.secondMoment kernel =
      ensemble.scalarSecondMomentStrength amplitude • kernel := by
  rw [ensemble.secondMoment_eq_average]
  unfold scalarSecondMomentStrength
  simp only [hscalar]
  rw [show (fun ω => ((amplitude ω : ℂ) • (1 : H →L[ℂ] H)) * kernel *
      ((amplitude ω : ℂ) • (1 : H →L[ℂ] H))) =
      (fun ω => (amplitude ω : ℂ) ^ 2 • kernel) by
    funext ω
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]]
  exact (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
    ((LinearMap.lsmul ℂ (H →L[ℂ] H)).flip kernel)
    (fun ω => (amplitude ω : ℂ) ^ 2)).symm

/-- The second-moment map preserves adjoints because every impurity potential is
self-adjoint and every ensemble weight is real. -/
theorem secondMoment_star
    (kernel : H →L[ℂ] H) :
    ensemble.secondMoment (star kernel) =
      star (ensemble.secondMoment kernel) := by
  rw [secondMoment_eq_average, secondMoment_eq_average]
  simp only [average, ← LinearMap.finiteWeightedAverage_star]
  apply congrArg ensemble.average
  funext ω
  simp [star_mul, (ensemble.impurityPotential ω).2.star_eq, mul_assoc]

/-- Right equivariance of the second-moment map. If every impurity potential commutes with a
bounded operator, that operator can be moved through the right side of the second-moment action. -/
theorem secondMoment_mul_of_commutes
    (kernel right : H →L[ℂ] H)
    (hcommute : ∀ ω, Commute (ensemble.impurityPotential ω).1 right) :
    ensemble.secondMoment kernel * right =
      ensemble.secondMoment (kernel * right) := by
  rw [ensemble.secondMoment_eq_average, ensemble.secondMoment_eq_average]
  let v := fun ω => (ensemble.impurityPotential ω).1
  calc
    _ = ensemble.average (fun ω => (v ω * kernel * v ω) * right) :=
      LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
        ((LinearMap.mul ℂ (H →L[ℂ] H)).flip right) (fun ω => v ω * kernel * v ω)
    _ = _ := congrArg ensemble.average (funext fun ω => by
      simpa only [mul_assoc] using congrArg (fun a => v ω * kernel * a) (hcommute ω).eq)

/-- Left equivariance of the second-moment map. If every impurity potential commutes with a
bounded operator, that operator can be moved through the left side of the second-moment action. -/
theorem mul_secondMoment_of_commutes
    (left kernel : H →L[ℂ] H)
    (hcommute : ∀ ω, Commute (ensemble.impurityPotential ω).1 left) :
    left * ensemble.secondMoment kernel =
      ensemble.secondMoment (left * kernel) := by
  rw [ensemble.secondMoment_eq_average, ensemble.secondMoment_eq_average]
  let v := fun ω => (ensemble.impurityPotential ω).1
  calc
    _ = ensemble.average (fun ω => left * (v ω * kernel * v ω)) :=
      LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
        (LinearMap.mul ℂ (H →L[ℂ] H) left) (fun ω => v ω * kernel * v ω)
    _ = _ := congrArg ensemble.average (funext fun ω => by
      simpa only [mul_assoc] using congrArg (fun a => a * kernel * v ω) (hcommute ω).eq.symm)

/-- Exact centered-disorder property `E[Vω] = 0`. The second moment is computed canonically and is
not stored as additional data. -/
def IsCentered : Prop :=
  ensemble.average (fun ω => (ensemble.impurityPotential ω).1) = 0

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
