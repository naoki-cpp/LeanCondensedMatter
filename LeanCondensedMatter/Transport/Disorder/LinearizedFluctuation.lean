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
      ensemble.freeGreenOfRegulator energy regulator *
        (ensemble.impurityPotential ω).1 *
          ensemble.freeGreenOfRegulator energy regulator‖ ≤
      2 * (|regulator|⁻¹) ^ 3 * potentialBound ^ 2 := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let G : Ω → H →L[ℂ] H :=
    fun ξ => ensemble.configurationGreenOfRegulator energy regulator ξ
  let V : Ω → H →L[ℂ] H :=
    fun ξ => (ensemble.impurityPotential ξ).1
  let A : Ω → H →L[ℂ] H := fun ξ => G₀ * V ξ * G₀
  let B : ℝ := |regulator|⁻¹
  have hfree : ‖G₀‖ ≤ B :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energy regulator hregulator
  have hpoint (ξ : Ω) : ‖(G - A) ξ - G₀‖ ≤ B ^ 3 * potentialBound ^ 2 := by
    have hdyson : G ξ - G₀ = G₀ * V ξ * G ξ :=
      sub_eq_iff_eq_add'.mpr (ensemble.configurationGreenOfRegulator_isSelfEnergy
        energy regulator hregulator ξ).leftDyson
    have hdiff : ‖G ξ - G₀‖ ≤ B ^ 2 * potentialBound :=
      ensemble.norm_configurationGreen_sub_free_le energy regulator hregulator ξ
        potentialBound (hpotential ξ)
    rw [Pi.sub_apply, sub_right_comm, hdyson, show A ξ = G₀ * V ξ * G₀ from rfl, ← mul_sub]
    calc
      _ ≤ B * potentialBound * (B ^ 2 * potentialBound) :=
        norm_mul_le_of_le (norm_mul_le_of_le hfree (hpotential ξ)) hdiff
      _ = B ^ 3 * potentialBound ^ 2 := by ring
  have hAavg : ensemble.average A = 0 := by
    have h := (LinearMap.map_finiteWeightedSum (fun ω => (ensemble.probability ω : ℂ))
      ((ContinuousLinearMap.mulLeftRight ℂ (H →L[ℂ] H)) G₀ G₀).toLinearMap V).symm
    change ensemble.average A = G₀ * ensemble.average V * G₀ at h
    rw [show ensemble.average V = 0 from hcentered, mul_zero, zero_mul] at h
    exact h
  have h := LinearMap.norm_sub_finiteWeightedAverage_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum (G - A) G₀ _ hpoint ω
  change ‖G ω - A ω - ensemble.average (G - A)‖ ≤ _ at h
  rw [map_sub, hAavg, sub_zero, sub_right_comm] at h
  rw [mul_assoc (2 : ℝ)]
  exact h

end FiniteDisorderEnsemble

end
end QuantumTheory.Transport
