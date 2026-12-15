import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Disorder.Moments
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Centered Green fluctuations around the first Dyson scattering term

For centered finite self-adjoint impurity ensembles, the random fluctuation
`Gω - E[G]` is approximated by the first clean Dyson insertion `G₀ Vω G₀`.
At fixed nonzero signed regulator and uniform potential bound `‖Vω‖ ≤ M`, its
operator-norm error is bounded by `2 M² / |γ|³`.

The linear insertion averages to zero but need not vanish pointwise (Piraud, Pezzé and
Sanchez-Palencia, arXiv:1211.5872, Eqs. (2)–(3)). The bound here is at fixed regulator; no convergence
of the Born series, Gaussian statistics, or DC limit is assumed.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- The linear Dyson insertion uses the clean propagator on both sides. -/
noncomputable def firstDysonInsertionOfRegulator (energy regulator : ℝ) (ω : Ω) : H →L[ℂ] H :=
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  G₀ * (ensemble.impurityPotential ω).1 * G₀

/-- Only the mean of the linear term vanishes under centering. -/
theorem average_firstDysonInsertion_eq_zero (energy regulator : ℝ) (hcentered : ensemble.IsCentered) :
    ensemble.average (ensemble.firstDysonInsertionOfRegulator energy regulator) = 0 := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let V := fun ω => (ensemble.impurityPotential ω).1
  have h := (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
    ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) G₀ G₀).toLinearMap V).symm
  change ensemble.average (ensemble.firstDysonInsertionOfRegulator energy regulator) =
    G₀ * ensemble.average V * G₀ at h
  rwa [show ensemble.average V = 0 from hcentered, mul_zero, zero_mul] at h

/-- Configuration-wise Dyson remainder about the clean propagator, before centering. -/
theorem norm_configurationGreen_sub_firstDyson_sub_free_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) (potentialBound : ℝ)
    (hpotential : ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.configurationGreenOfRegulator energy regulator ω -
      ensemble.firstDysonInsertionOfRegulator energy regulator ω -
      ensemble.freeGreenOfRegulator energy regulator‖ ≤ |regulator|⁻¹ ^ 3 * potentialBound ^ 2 := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  have hfree : ‖G₀‖ ≤ |regulator|⁻¹ :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
  have hdyson := sub_eq_iff_eq_add'.mpr
    (ensemble.configurationGreenOfRegulator_isSelfEnergy energy regulator hregulator ω).leftDyson
  have hdiff := ensemble.norm_configurationGreen_sub_free_le
    energy regulator hregulator ω potentialBound hpotential
  rw [sub_right_comm, hdyson, firstDysonInsertionOfRegulator, ← mul_sub]
  exact (norm_mul_le_of_le (norm_mul_le_of_le hfree hpotential) hdiff).trans_eq (by ring)

/-- The exact centered configuration-wise resolvent fluctuation differs from the
first Dyson insertion `G₀ Vω G₀` by at most `2 |γ|⁻³ M²`. In particular,
this controls a centered random operator, not an averaged Born–Dyson closure. -/
theorem norm_configurationGreen_fluctuation_sub_firstDyson_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) (ω : Ω)
    (potentialBound : ℝ)
    (hpotential : ∀ ξ, ‖(ensemble.impurityPotential ξ).1‖ ≤ potentialBound) :
    ‖(ensemble.configurationGreenOfRegulator energy regulator ω -
        ensemble.averagedGreenOfRegulator energy regulator) -
      ensemble.firstDysonInsertionOfRegulator energy regulator ω‖ ≤
      2 * (|regulator|⁻¹) ^ 3 * potentialBound ^ 2 := by
  let G := ensemble.configurationGreenOfRegulator energy regulator
  let A := ensemble.firstDysonInsertionOfRegulator energy regulator
  have h := LinearMap.norm_sub_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum (G - A)
    (ensemble.freeGreenOfRegulator energy regulator) _ (fun ξ =>
      ensemble.norm_configurationGreen_sub_firstDyson_sub_free_le energy regulator
        hregulator ξ potentialBound (hpotential ξ)) ω
  change ‖G ω - A ω - ensemble.average (G - A)‖ ≤ _ at h
  rw [map_sub, ensemble.average_firstDysonInsertion_eq_zero energy regulator hcentered,
    sub_zero, sub_right_comm] at h
  rw [mul_assoc (2 : ℝ)]
  exact h

end FiniteDisorderEnsemble

end
end QuantumTheory.Transport
