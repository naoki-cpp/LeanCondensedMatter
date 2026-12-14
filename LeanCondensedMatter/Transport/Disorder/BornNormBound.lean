import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Born
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Uniform fixed-regulator error bound for centered finite-disorder Born transport

At a nonzero signed regulator, both the clean and each configuration-dependent self-adjoint
resolvent have operator norm at most `|γ|⁻¹`. Thus the exact cubic remainder in the
centered Born expansion is bounded by the *third absolute impurity norm moment*:

```text
‖Ḡ(E,γ) - (G₀(E,γ) + G₀(E,γ) Σ_B(E,γ) G₀(E,γ))‖
    ≤ |γ|⁻⁴ E[‖Vω‖³].
```

Use the resolvent identity of Piraud et al. (arXiv:1211.5872, Eq. (2)) without assuming
convergence of the series in Eq. (3). The remainder retains an exact configuration
resolvent, so vanishing odd impurity moments need not make it zero. This estimate
requires no smallness assumption and is not uniform as `γ → 0`.
-/

namespace QuantumTheory.Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Normalized third absolute operator-norm moment of the finite impurity ensemble. -/
noncomputable def impurityThirdNormMoment : ℝ :=
  ∑ ω, ensemble.probability ω * ‖(ensemble.impurityPotential ω).1‖ ^ 3

/-- Fixed-regulator norm bound on the exact finite-ensemble cubic remainder appearing
in the centered Born expansion, independent of a separate centering hypothesis. -/
theorem norm_exactBornRemainder_le_thirdNormMoment
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    ‖ensemble.average (fun ω =>
      ensemble.freeGreenOfRegulator energy regulator *
        (ensemble.impurityPotential ω).1 *
        ensemble.freeGreenOfRegulator energy regulator *
        (ensemble.impurityPotential ω).1 *
        ensemble.configurationGreenOfRegulator energy regulator ω *
        (ensemble.impurityPotential ω).1 *
        ensemble.freeGreenOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment := by
  let B : ℝ := |regulator|⁻¹
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let V : Ω → H →L[ℂ] H := fun ω => (ensemble.impurityPotential ω).1
  let G : Ω → H →L[ℂ] H :=
    fun ω => ensemble.configurationGreenOfRegulator energy regulator ω
  let remainder : Ω → H →L[ℂ] H :=
    fun ω => G₀ * V ω * G₀ * V ω * G ω * V ω * G₀
  have hfree : ‖G₀‖ ≤ B :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
  have hpoint (ω : Ω) : ‖remainder ω‖ ≤ B ^ 4 * ‖V ω‖ ^ 3 := by
    have hconfig : ‖G ω‖ ≤ B :=
      norm_resolvent_spectralParameterOfRegulator_le
        (ensemble.configurationHamiltonian ω).1
        (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
    have hleft : ‖G₀ * V ω‖ ≤ B * ‖V ω‖ := norm_mul_le_of_le hfree le_rfl
    have hright : ‖V ω * G₀‖ ≤ ‖V ω‖ * B := norm_mul_le_of_le le_rfl hfree
    calc
      ‖remainder ω‖ = ‖(G₀ * V ω) * (G₀ * V ω) * G ω * (V ω * G₀)‖ := by
        simp only [remainder, mul_assoc]
      _ ≤ (B * ‖V ω‖) * (B * ‖V ω‖) * B * (‖V ω‖ * B) :=
        norm_mul_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le hleft hleft) hconfig) hright
      _ = B ^ 4 * ‖V ω‖ ^ 3 := by ring
  refine (LinearMap.norm_finiteWeightedAverage_le_sum_of_forall ensemble.probability
    ensemble.probability_nonneg remainder _ hpoint).trans_eq ?_
  unfold impurityThirdNormMoment
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _

/-- The exact quenched Green operator is within the third norm moment of its centered
second-order Born approximation at every nonzero signed regulator. -/
theorem norm_averagedGreen_sub_bornSecondOrder_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (hcentered : ensemble.IsCentered) :
    ‖ensemble.averagedGreenOfRegulator energy regulator -
      (ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          ensemble.bornSelfEnergyOfRegulator energy regulator *
            ensemble.freeGreenOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ ^ 4 * ensemble.impurityThirdNormMoment := by
  rw [ensemble.averagedGreenOfRegulator_eq_born_add_exactRemainder_of_centered
    energy regulator hregulator hcentered]
  simpa only [add_sub_cancel_left] using
    ensemble.norm_exactBornRemainder_le_thirdNormMoment energy regulator hregulator

end FiniteDisorderEnsemble

end
end QuantumTheory.Transport
