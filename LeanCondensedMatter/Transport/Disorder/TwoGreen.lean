import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Resolvent
import Mathlib.Algebra.Algebra.Bilinear

import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false

/-!
# Exact two-Green insertions in a finite disorder ensemble

Averaging a product of two configuration-dependent Green operators is not the same as multiplying
their averages. This module isolates that distinction without invoking a Born, non-crossing,
Gaussian, or thermodynamic-limit approximation.

For any two operator families `Aω`, `Bω` and fixed insertion `J`, the exact identity is

```text
E[Aω J Bω] = E[Aω] J E[Bω]
           + E[(Aω - E[A]) J (Bω - E[B])].
```

The second term is a connected disorder insertion, not a diffuson or a resummed ladder.
At independently nonzero signed regulators it admits a quadratic uniform-potential norm bound.
The unit prefactor comes from bounding mean fluctuations on each vector in the Hilbert space,
not the pointwise norm of each centered operator. This is not uniform at vanishing regulator.
Retarded/advanced applications are obtained from the signed-regulator Green functions; neither
an on-shell limit nor an impurity-diagrammatic closure follows from this algebra.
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

/-- Exact disorder average of a two-operator insertion with a fixed middle vertex. -/
noncomputable def averagedOperatorInsertion
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.average (fun ω => left ω * vertex * right ω)

/-- Connected disorder insertion, centered separately in both operator factors. -/
noncomputable def connectedOperatorInsertion
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.average (fun ω =>
    (left ω - ensemble.average left) * vertex *
      (right ω - ensemble.average right))

/-- Exact two-operator decomposition. The correction is the covariance of the two operator
families, with their noncommutative order and the middle vertex preserved. -/
theorem averagedOperatorInsertion_eq_mean_add_connected
    (left right : Ω → H →L[ℂ] H) (vertex : H →L[ℂ] H) :
    ensemble.averagedOperatorInsertion left right vertex =
      ensemble.average left * vertex * ensemble.average right +
        ensemble.connectedOperatorInsertion left right vertex := by
  let B : (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) →ₗ[ℂ] (H →L[ℂ] H) :=
    (LinearMap.mul ℂ (H →L[ℂ] H)).comp
      ((LinearMap.mul ℂ (H →L[ℂ] H)).flip vertex)
  exact LinearMap.finiteWeightedSum_bilinear_eq_mean_add_centered
    (fun ω => (ensemble.probability ω : ℂ)) (by exact_mod_cast ensemble.probability_sum) B left right

/-- Exact connected two-Green insertion (disorder covariance), not a ladder approximation. -/
noncomputable def connectedTwoGreenInsertionOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.connectedOperatorInsertion
    (fun ω => ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω)
    (fun ω => ensemble.configurationGreenOfRegulator energyRight regulatorRight ω)
    vertex

/-- The two operator families may be controlled around arbitrary deterministic
reference operators. Hilbert-space variance avoids any pointwise centering factor. -/
theorem norm_connectedOperatorInsertion_le
    (L R : Ω → H →L[ℂ] H) (vertex L₀ R₀ : H →L[ℂ] H) {a b : ℝ}
    (hL : ∀ ω, ‖L ω - L₀‖ ≤ a) (hR : ∀ ω, ‖R ω - R₀‖ ≤ b) :
    ‖ensemble.connectedOperatorInsertion L R vertex‖ ≤ a * ‖vertex‖ * b := by
  obtain ⟨ω, _, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (ensemble.probability_sum.trans_ne one_ne_zero)
  have ha := (norm_nonneg _).trans (hL ω)
  have hb := (norm_nonneg _).trans (hR ω)
  -- Recenter only the left factor at L₀; the right fluctuation has zero mean.
  have h := ensemble.averagedOperatorInsertion_eq_mean_add_connected
    (L - fun _ => L₀) (R - fun _ => ensemble.average R) vertex
  simp only [connectedOperatorInsertion, map_sub, ensemble.average_const, sub_self,
    mul_zero, zero_add, Pi.sub_apply, sub_zero, sub_sub_sub_cancel_right] at h
  unfold connectedOperatorInsertion
  rw [← h]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  let d := fun ω => (R ω - ensemble.average R) x
  have hd : ∑ ω, ensemble.probability ω * ‖d ω‖ ≤ b * ‖x‖ := by
    have hpoint (ω : Ω) : ‖R ω x - R₀ x‖ ≤ b * ‖x‖ :=
      ((R ω - R₀).le_opNorm x).trans (mul_le_mul_of_nonneg_right
        (hR ω) (norm_nonneg _))
    simpa only [d, sub_apply, average, LinearMap.finiteWeightedAverage,
      LinearMap.finiteWeightedSum_apply, sum_apply, smul_apply] using
      LinearMap.sum_norm_sub_finiteWeightedAverage_le_of_forall ensemble.probability
        ensemble.probability_nonneg ensemble.probability_sum (fun ω => R ω x) (R₀ x)
        (b * ‖x‖) (mul_nonneg hb (norm_nonneg _)) hpoint
  have hpoint (ω : Ω) : ‖(L ω - L₀) (vertex (d ω))‖ ≤ a * ‖vertex‖ * ‖d ω‖ := by
    rw [mul_assoc]
    exact ((L ω - L₀).le_opNorm _).trans (mul_le_mul
      (hL ω) (vertex.le_opNorm _) (norm_nonneg _) ha)
  have havg := LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.probability
    ensemble.probability_nonneg _ _ hpoint
  rw [show (∑ ω, ensemble.probability ω * (a * ‖vertex‖ * ‖d ω‖)) =
    a * ‖vertex‖ * (∑ ω, ensemble.probability ω * ‖d ω‖) from by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _] at havg
  refine le_trans ?_ (havg.trans (mul_le_mul_of_nonneg_left hd
    (mul_nonneg ha (norm_nonneg _))) |>.trans_eq (mul_assoc _ _ _).symm)
  simp only [d, averagedOperatorInsertion, average, LinearMap.finiteWeightedAverage,
    LinearMap.finiteWeightedSum_apply, sum_apply, smul_apply, Pi.sub_apply,
    mul_apply_eq_comp, le_refl]

/-- Exact connected two-Green disorder insertion is quadratically bounded at two
independent nonzero regulators for a uniform operator-norm potential bound.

This is a **nonasymptotic** estimate for exact disorder covariance, *not* an identification
with a noncrossing Born-ladder vertex. No assumption `E[V]=0` is required. -/
theorem norm_connectedTwoGreenInsertion_le_uniformPotential_sq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (vertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.connectedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex‖ ≤
      ((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
        ((|regulatorRight|⁻¹) ^ 2 * potentialBound) := by
  exact ensemble.norm_connectedOperatorInsertion_le _ _ vertex
    (ensemble.freeGreenOfRegulator energyLeft regulatorLeft)
    (ensemble.freeGreenOfRegulator energyRight regulatorRight)
    (fun ω => ensemble.norm_configurationGreen_sub_free_le
      energyLeft regulatorLeft hregLeft ω potentialBound (hpotential ω))
    (fun ω => ensemble.norm_configurationGreen_sub_free_le
      energyRight regulatorRight hregRight ω potentialBound (hpotential ω))

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
