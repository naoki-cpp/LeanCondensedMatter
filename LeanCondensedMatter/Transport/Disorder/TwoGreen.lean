import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Resolvent
import Mathlib.Algebra.Algebra.Bilinear

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.GCongr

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
This bound is dimension independent but not uniform at vanishing regulator.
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

/-- Exact two-Green insertion at independently supplied energies and signed regulators. -/
noncomputable def averagedTwoGreenInsertionOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.averagedOperatorInsertion
    (fun ω => ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω)
    (fun ω => ensemble.configurationGreenOfRegulator energyRight regulatorRight ω)
    vertex

/-- Exact connected two-Green insertion (disorder covariance), not a ladder approximation. -/
noncomputable def connectedTwoGreenInsertionOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  ensemble.connectedOperatorInsertion
    (fun ω => ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω)
    (fun ω => ensemble.configurationGreenOfRegulator energyRight regulatorRight ω)
    vertex

/-- The exact two-Green disorder average differs from the product of averaged Green operators
by the connected two-Green insertion. This is valid before any Born or ladder truncation. -/
theorem averagedTwoGreenInsertionOfRegulators_eq_mean_add_connected
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) :
    ensemble.averagedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex =
      ensemble.averagedGreenOfRegulator energyLeft regulatorLeft *
          vertex * ensemble.averagedGreenOfRegulator energyRight regulatorRight +
        ensemble.connectedTwoGreenInsertionOfRegulators
          energyLeft regulatorLeft energyRight regulatorRight vertex := by
  simpa only [averagedTwoGreenInsertionOfRegulators,
    connectedTwoGreenInsertionOfRegulators, averagedGreenOfRegulator] using
    ensemble.averagedOperatorInsertion_eq_mean_add_connected
      (fun ω => ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω)
      (fun ω => ensemble.configurationGreenOfRegulator energyRight regulatorRight ω)
      vertex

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
      (2 * (|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
        (2 * (|regulatorRight|⁻¹) ^ 2 * potentialBound) := by
  let leftBound := 2 * (|regulatorLeft|⁻¹) ^ 2 * potentialBound
  let rightBound := 2 * (|regulatorRight|⁻¹) ^ 2 * potentialBound
  have hbound : 0 ≤ potentialBound :=
    ensemble.uniformPotentialBound_nonneg potentialBound hpotential
  have hleftNonneg : 0 ≤ leftBound := by
    dsimp [leftBound]
    positivity
  let L : Ω → H →L[ℂ] H :=
    fun ω => ensemble.configurationGreenOfRegulator energyLeft regulatorLeft ω -
      ensemble.averagedGreenOfRegulator energyLeft regulatorLeft
  let R : Ω → H →L[ℂ] H :=
    fun ω => ensemble.configurationGreenOfRegulator energyRight regulatorRight ω -
      ensemble.averagedGreenOfRegulator energyRight regulatorRight
  have hpoint (ω : Ω) :
      ‖L ω * vertex * R ω‖ ≤ leftBound * ‖vertex‖ * rightBound := by
    have hleft : ‖L ω‖ ≤ leftBound :=
      ensemble.norm_configurationGreen_sub_averaged_le
        energyLeft regulatorLeft hregLeft ω potentialBound hpotential
    have hright : ‖R ω‖ ≤ rightBound :=
      ensemble.norm_configurationGreen_sub_averaged_le
        energyRight regulatorRight hregRight ω potentialBound hpotential
    calc
      ‖L ω * vertex * R ω‖ ≤ (‖L ω‖ * ‖vertex‖) * ‖R ω‖ :=
        norm_mul₃_le
      _ ≤ leftBound * ‖vertex‖ * rightBound := by
        gcongr
  change ‖ensemble.average (fun ω => L ω * vertex * R ω)‖ ≤
    leftBound * ‖vertex‖ * rightBound
  exact LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum _ _ hpoint

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
