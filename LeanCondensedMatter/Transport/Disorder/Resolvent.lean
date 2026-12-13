import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Resolvent.SelfEnergy

import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact finite-disorder Green operators and Dyson identities

This module owns exact Green-operator data for a finite disorder ensemble before any moment
assumption or weak-disorder closure is imposed. The analytic core is parameterized by an arbitrary
signed imaginary regulator

```text
z(E, γ) = E + iγ.
```

Physical retarded/advanced branches specialize this core through `γ = side.regulator η`. Exact Dyson
identities are stated only for the arbitrary-regulator core; consumers specialize the regulator
locally when physical branch semantics are needed.

No centering, covariance, Born approximation, closure hypothesis, self-consistency, effective
self-energy identification, trace-per-volume construction, or thermodynamic limit is introduced here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Exact clean Green operator at an arbitrary signed imaginary regulator. -/
noncomputable def freeGreenOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  resolvent ensemble.baseHamiltonian.1 (spectralParameterOfRegulator energy regulator)

/-- Exact Green operator of one disordered configuration at an arbitrary signed regulator. -/
noncomputable def configurationGreenOfRegulator
    (energy regulator : ℝ) (ω : Ω) : H →L[ℂ] H :=
  resolvent (ensemble.configurationHamiltonian ω).1
    (spectralParameterOfRegulator energy regulator)

/-- Exact finite disorder average of the complete configuration Green operator at an arbitrary
signed regulator. No Born or self-consistent closure is imposed. -/
noncomputable def averagedGreenOfRegulator
    (energy regulator : ℝ) : H →L[ℂ] H :=
  ensemble.average (fun ω => ensemble.configurationGreenOfRegulator energy regulator ω)

/-- Adjointing the exact finite disorder-averaged Green operator reverses the signed regulator. -/
theorem star_averagedGreenOfRegulator
    (energy regulator : ℝ) :
    star (ensemble.averagedGreenOfRegulator energy regulator) =
      ensemble.averagedGreenOfRegulator energy (-regulator) := by
  unfold averagedGreenOfRegulator
  simp only [average, ← LinearMap.finiteWeightedAverage_star]
  apply congrArg ensemble.average
  funext ω
  unfold configurationGreenOfRegulator
  exact star_resolvent_spectralParameterOfRegulator
    (ensemble.configurationHamiltonian ω).1
    (ensemble.configurationHamiltonian ω).2 energy regulator

/-- The exact Green operator of each disorder configuration satisfies the canonical two-sided
Dyson self-energy relation, with the configuration potential as the self-energy insertion. -/
theorem configurationGreenOfRegulator_isSelfEnergy
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) :
    IsSelfEnergy
      (ensemble.freeGreenOfRegulator energy regulator)
      (ensemble.configurationGreenOfRegulator energy regulator ω)
      (ensemble.impurityPotential ω).1 := by
  let shift₀ : H →L[ℂ] H :=
    algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
      ensemble.baseHamiltonian.1
  let shiftω : H →L[ℂ] H :=
    algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
      (ensemble.configurationHamiltonian ω).1
  refine IsSelfEnergy.of_shift (freeShift := shift₀) (dressedShift := shiftω)
    ?_ ?_ ?_ ?_ ?_
  · exact resolvent_spectralParameterOfRegulator_mul_spectralShift
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
  · exact spectralShift_mul_resolvent_spectralParameterOfRegulator
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator
  · exact spectralShift_mul_resolvent_spectralParameterOfRegulator
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
  · exact resolvent_spectralParameterOfRegulator_mul_spectralShift
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
  · change _ - ensemble.baseHamiltonian.1 =
      _ - (ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1) +
        (ensemble.impurityPotential ω).1
    rw [sub_add_eq_sub_sub, sub_add_cancel]

/-- Exact left-oriented configuration Dyson identity at an arbitrary nonzero signed regulator,
`Gω = G₀ + G₀ Vω Gω`. -/
theorem configurationGreenOfRegulator_eq_free_add_dyson_left
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) :
    ensemble.configurationGreenOfRegulator energy regulator ω =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          (ensemble.impurityPotential ω).1 *
            ensemble.configurationGreenOfRegulator energy regulator ω := by
  exact (ensemble.configurationGreenOfRegulator_isSelfEnergy
    energy regulator hregulator ω).leftDyson

/-- Exact right-oriented configuration Dyson identity at an arbitrary nonzero signed regulator,
`Gω = G₀ + Gω Vω G₀`. -/
theorem configurationGreenOfRegulator_eq_free_add_dyson_right
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) :
    ensemble.configurationGreenOfRegulator energy regulator ω =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.configurationGreenOfRegulator energy regulator ω *
          (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator := by
  exact (ensemble.configurationGreenOfRegulator_isSelfEnergy
    energy regulator hregulator ω).rightDyson

/-- Exact left-oriented second-order Dyson expansion at an arbitrary nonzero signed regulator. -/
theorem configurationGreenOfRegulator_eq_secondOrder_add_exactRemainder_left
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) :
    ensemble.configurationGreenOfRegulator energy regulator ω =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator *
              (ensemble.impurityPotential ω).1 *
                ensemble.configurationGreenOfRegulator energy regulator ω := by
  have hdyson := configurationGreenOfRegulator_eq_free_add_dyson_left
    ensemble energy regulator hregulator ω
  nth_rw 1 [hdyson, hdyson]
  noncomm_ring

/-- Exact right-oriented second-order Dyson expansion at an arbitrary nonzero signed regulator. -/
theorem configurationGreenOfRegulator_eq_secondOrder_add_exactRemainder_right
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω) :
    ensemble.configurationGreenOfRegulator energy regulator ω =
      ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator *
          (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator +
        ensemble.configurationGreenOfRegulator energy regulator ω *
          (ensemble.impurityPotential ω).1 *
            ensemble.freeGreenOfRegulator energy regulator *
              (ensemble.impurityPotential ω).1 *
                ensemble.freeGreenOfRegulator energy regulator := by
  have hdyson := configurationGreenOfRegulator_eq_free_add_dyson_right
    ensemble energy regulator hregulator ω
  nth_rw 1 [hdyson, hdyson]
  noncomm_ring

/-- A single exact resolvent differs from the clean resolvent by at most a first-order
impurity contribution, uniformly at a fixed nonzero signed regulator. -/
theorem norm_configurationGreen_sub_free_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω)
    (potentialBound : ℝ)
    (hpotential : ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.configurationGreenOfRegulator energy regulator ω -
        ensemble.freeGreenOfRegulator energy regulator‖ ≤
      (|regulator|⁻¹) ^ 2 * potentialBound := by
  let G₀ := ensemble.freeGreenOfRegulator energy regulator
  let Gω := ensemble.configurationGreenOfRegulator energy regulator ω
  let V := (ensemble.impurityPotential ω).1
  let B : ℝ := |regulator|⁻¹
  have hfree : ‖G₀‖ ≤ B :=
    norm_resolvent_spectralParameterOfRegulator_le
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2
      energy regulator hregulator
  have hconfig : ‖Gω‖ ≤ B :=
    norm_resolvent_spectralParameterOfRegulator_le
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
  have hdyson : Gω - G₀ = G₀ * V * Gω := by
    have h := ensemble.configurationGreenOfRegulator_eq_free_add_dyson_left
      energy regulator hregulator ω
    change Gω = G₀ + G₀ * V * Gω at h
    nth_rw 1 [h]
    abel
  change ‖Gω - G₀‖ ≤ B ^ 2 * potentialBound
  rw [hdyson]
  calc
    ‖G₀ * V * Gω‖ ≤ (‖G₀‖ * ‖V‖) * ‖Gω‖ :=
      norm_mul₃_le
    _ ≤ (B * potentialBound) * B := by
      gcongr
      exact mul_nonneg (inv_nonneg.mpr (abs_nonneg regulator))
        ((norm_nonneg V).trans hpotential)
    _ = B ^ 2 * potentialBound := by ring

/-- A finite disorder average is as close to the clean Green operator as each configuration
at a common uniform potential bound. -/
theorem norm_averagedGreen_sub_free_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.averagedGreenOfRegulator energy regulator -
        ensemble.freeGreenOfRegulator energy regulator‖ ≤
      (|regulator|⁻¹) ^ 2 * potentialBound := by
  exact LinearMap.norm_finiteWeightedAverage_sub_le_of_forall ensemble.probability
    ensemble.probability_nonneg ensemble.probability_sum
    (ensemble.configurationGreenOfRegulator energy regulator)
    (ensemble.freeGreenOfRegulator energy regulator) _
    (fun ω => ensemble.norm_configurationGreen_sub_free_le
      energy regulator hregulator ω potentialBound (hpotential ω))

/-- The configuration-to-average Green fluctuation is first order in a uniform
impurity bound, without any centering or Gaussian assumption. -/
theorem norm_configurationGreen_sub_averaged_le
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (ω : Ω)
    (potentialBound : ℝ)
    (hpotential : ∀ ξ, ‖(ensemble.impurityPotential ξ).1‖ ≤ potentialBound) :
    ‖ensemble.configurationGreenOfRegulator energy regulator ω -
        ensemble.averagedGreenOfRegulator energy regulator‖ ≤
      2 * (|regulator|⁻¹) ^ 2 * potentialBound := by
  rw [mul_assoc]
  exact LinearMap.norm_sub_finiteWeightedAverage_le_of_forall ensemble.probability
      ensemble.probability_nonneg ensemble.probability_sum
      (ensemble.configurationGreenOfRegulator energy regulator)
      (ensemble.freeGreenOfRegulator energy regulator) _
      (fun ξ => ensemble.norm_configurationGreen_sub_free_le
        energy regulator hregulator ξ potentialBound (hpotential ξ)) ω

end FiniteDisorderEnsemble

end
end Transport
end QuantumTheory
