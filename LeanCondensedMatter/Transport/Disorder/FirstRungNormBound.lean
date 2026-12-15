import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.LinearizedFluctuation
import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Disorder.TwoGreen
import Mathlib.Analysis.Normed.Ring.Basic

set_option linter.style.header false

/-!
# Controlled first Born rung in exact finite-disorder two-Green covariance

For a *centered* normalized finite impurity ensemble with `‖Vω‖ ≤ M`, the leading
connected two-Green insertion at independent nonzero signed regulators is precisely

```text
G₀ᴸ · C₂(G₀ᴸ J G₀ᴿ) · G₀ᴿ.
```

The difference between the **exact** connected insertion and this single second-moment
rung is bounded by a quantity cubic in `M`, with explicit regulator dependence.
This controls **one rung**, not an iterated/resummed noncrossing ladder, nor a DC,
continuum-disorder, momentum-integrated, or conductivity approximation.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- First rung from the raw second moment, a covariance for centered disorder.
This contracts the Born vertex `E[V ⊗ V]`
(Piraud et al., arXiv:1211.5872, §5.1, Eqs. (48)–(49)) with *clean* propagators;
the full irreducible vertex of Eq. (17) is not assumed to equal it. -/
noncomputable def firstBornTwoGreenRungOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) : H →L[ℂ] H :=
  let left := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let right := ensemble.freeGreenOfRegulator energyRight regulatorRight
  left * ensemble.secondMoment (left * vertex * right) * right

/-- The first rung is the exact average of a pair of first-order Dyson insertions.
The order of all noncommuting operators is preserved. -/
theorem firstBornTwoGreenRungOfRegulators_eq_average_firstDyson
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (vertex : H →L[ℂ] H) :
    ensemble.firstBornTwoGreenRungOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex =
      ensemble.average (fun ω =>
        (ensemble.freeGreenOfRegulator energyLeft regulatorLeft *
            (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energyLeft regulatorLeft) *
          vertex *
          (ensemble.freeGreenOfRegulator energyRight regulatorRight *
            (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energyRight regulatorRight)) := by
  let L := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let R := ensemble.freeGreenOfRegulator energyRight regulatorRight
  simpa only [firstBornTwoGreenRungOfRegulators, ensemble.secondMoment_eq_average,
    average, LinearMap.finiteWeightedAverage, ContinuousLinearMap.coe_coe,
    ContinuousLinearMap.mulLeftRight_apply, mul_assoc, L, R] using
    (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
      ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) L R).toLinearMap
      (fun ω => (ensemble.impurityPotential ω).1 * (L * vertex * R) *
        (ensemble.impurityPotential ω).1))

/-- Exact connected two-Green insertion differs from the first Born covariance rung
by at most a *cubic* expression in a uniform impurity-norm bound. The bound is
independent of the Hilbert-space dimension and requires no Gaussian moments.

Write `Bᴸ = |γᴸ|⁻¹` and `Bᴿ = |γᴿ|⁻¹`. The right-hand side equals
`(4 (Bᴸ)^3 (Bᴿ)^2 + 2 (Bᴸ)^2 (Bᴿ)^3) M³ ‖J‖`.
No statement about higher ladder rungs, SCBA, or vanishing broadening follows. -/
theorem norm_connectedTwoGreen_sub_firstBornRung_le_cubic
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (hcentered : ensemble.IsCentered)
    (vertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.connectedTwoGreenInsertionOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex -
      ensemble.firstBornTwoGreenRungOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight vertex‖ ≤
      (2 * (|regulatorLeft|⁻¹) ^ 3 * potentialBound ^ 2) *
          ‖vertex‖ * (2 * (|regulatorRight|⁻¹) ^ 2 * potentialBound) +
      ((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖vertex‖ *
          (2 * (|regulatorRight|⁻¹) ^ 3 * potentialBound ^ 2) := by
  rw [ensemble.firstBornTwoGreenRungOfRegulators_eq_average_firstDyson]
  unfold connectedTwoGreenInsertionOfRegulators connectedOperatorInsertion
  rw [← map_sub]
  refine LinearMap.norm_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum _ _ fun ω => ?_
  let fluct (E γ : ℝ) := ensemble.configurationGreenOfRegulator E γ ω -
    ensemble.averagedGreenOfRegulator E γ
  let first (E γ : ℝ) := ensemble.freeGreenOfRegulator E γ *
    (ensemble.impurityPotential ω).1 * ensemble.freeGreenOfRegulator E γ
  let A := first energyLeft regulatorLeft
  let R := fluct energyRight regulatorRight
  have hfree : ‖ensemble.freeGreenOfRegulator energyLeft regulatorLeft‖ ≤ |regulatorLeft|⁻¹ :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energyLeft regulatorLeft hregLeft
  have hA : ‖A‖ ≤ |regulatorLeft|⁻¹ ^ 2 * potentialBound := by
    rw [sq, mul_right_comm]
    exact norm_mul_le_of_le (norm_mul_le_of_le hfree (hpotential ω)) hfree
  have herr (E γ : ℝ) (hγ : γ ≠ 0) :=
    ensemble.norm_configurationGreen_fluctuation_sub_firstDyson_le
      E γ hγ hcentered ω potentialBound hpotential
  have hR := ensemble.norm_configurationGreen_sub_averaged_le
    energyRight regulatorRight hregRight ω potentialBound hpotential
  change ‖fluct energyLeft regulatorLeft * vertex * R -
    A * vertex * first energyRight regulatorRight‖ ≤ _
  rw [← sub_add_sub_cancel _ (A * vertex * R) _, ← sub_mul, ← sub_mul, ← mul_sub]
  exact norm_add_le_of_le
    (norm_mul_le_of_le (norm_mul_le_of_le (herr energyLeft regulatorLeft hregLeft) le_rfl) hR)
    (norm_mul_le_of_le (norm_mul_le_of_le hA le_rfl) (herr energyRight regulatorRight hregRight))

end FiniteDisorderEnsemble

end
end QuantumTheory.Transport
