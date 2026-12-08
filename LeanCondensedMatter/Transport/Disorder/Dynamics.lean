import LeanCondensedMatter.Transport.Disorder.Moments
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.EquationsOfMotion
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Exact disorder-averaged von Neumann dynamics

The normalized configuration average and its fluctuation obey coupled
equations before any Born or Markov approximation. This is the bounded,
finite-ensemble version of the density-matrix decomposition in Culcer,
Sekine and MacDonald, Phys. Rev. B 96, 035106 (2017), Sec. IV,
doi:10.1103/PhysRevB.96.035106.

The impurity mean is assumed zero relative to the supplied base Hamiltonian.
No continuum, kinetic closure, or long-time limit is taken.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

open QuantumTheory.LinearResponse
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

local notation "Op" => (H →L[ℂ] H)

/-- The exact average of the configuration commutator is the clean mean
commutator plus the impurity-density fluctuation correlation. -/
theorem average_configuration_lie
    (hcentered : ensemble.IsCentered) (X : Ω → Op) :
    ensemble.average (fun ω => ⁅(ensemble.configurationHamiltonian ω).1, X ω⁆) =
      ⁅ensemble.baseHamiltonian.1, ensemble.average X⁆ +
        ensemble.average (fun ω =>
          ⁅(ensemble.impurityPotential ω).1, X ω - ensemble.average X⁆) := by
  let K : Ω → Op := fun ω => (ensemble.configurationHamiltonian ω).1
  let V : Ω → Op := fun ω => (ensemble.impurityPotential ω).1
  let B : Op →ₗ[ℂ] Op →ₗ[ℂ] Op :=
    LinearMap.mul ℂ Op - (LinearMap.mul ℂ Op).flip
  have hK : ensemble.average K = ensemble.baseHamiltonian.1 := by
    change ensemble.average ((fun _ : Ω => ensemble.baseHamiltonian.1) + V) = _
    rw [map_add, ensemble.average_const, show ensemble.average V = 0 from hcentered,
      add_zero]
  have hfluc (ω : Ω) : K ω - ensemble.baseHamiltonian.1 = V ω := by
    change ensemble.baseHamiltonian.1 + V ω - ensemble.baseHamiltonian.1 = V ω
    abel
  have h := LinearMap.finiteWeightedSum_bilinear_eq_mean_add_centered
    (fun ω => (ensemble.probability ω : ℂ))
    (by exact_mod_cast ensemble.probability_sum) B K X
  change ensemble.average (fun ω => K ω * X ω - X ω * K ω) =
    (ensemble.average K * ensemble.average X - ensemble.average X * ensemble.average K) +
      ensemble.average (fun ω =>
        (K ω - ensemble.average K) * (X ω - ensemble.average X) -
          (X ω - ensemble.average X) * (K ω - ensemble.average K)) at h
  rw [hK] at h
  simp_rw [hfluc] at h
  simpa only [LieRing.of_associative_ring_bracket, K, V] using h

/-- Exact averaged von Neumann equation for a configuration-wise operator
trajectory. The hypothesis is the original microscopic equation, not a
kinetic closure; it is supplied by the canonical bounded von Neumann
theorem for evolved density operators. -/
theorem hasDerivAt_average_of_vonNeumann
    (hcentered : ensemble.IsCentered) (hbar : ℝ)
    (X : Ω → ℝ → Op) (t : ℝ)
    (hX : ∀ ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω t⁆) t) :
    HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
      ((-(Complex.I / (hbar : ℂ))) •
        (⁅ensemble.baseHamiltonian.1, ensemble.average (fun ω => X ω t)⁆ +
          ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
            X ω t - ensemble.average (fun ξ => X ξ t)⁆))) t := by
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let F : Ω → Op := fun ω => ⁅(ensemble.configurationHamiltonian ω).1, X ω t⁆
  have hd : HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
      (ensemble.average (fun ω => c • F ω)) t := by
    simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
    exact HasDerivAt.fun_sum (fun ω _ => (hX ω).const_smul (ensemble.probability ω : ℂ))
  change HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
    (ensemble.average (c • F)) t at hd
  rw [map_smul] at hd
  dsimp only [F] at hd
  rw [ensemble.average_configuration_lie hcentered] at hd
  exact hd

/-- Subtracting the exact mean equation gives the fluctuation dynamics.
The last two terms form a centered impurity commutator; neither may be
dropped in the exact equation. -/
theorem hasDerivAt_fluctuation_of_vonNeumann
    (hcentered : ensemble.IsCentered) (hbar : ℝ)
    (X : Ω → ℝ → Op) (t : ℝ)
    (hX : ∀ ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω t⁆) t)
    (ω : Ω) :
    HasDerivAt (fun s => X ω s - ensemble.average (fun ξ => X ξ s))
      ((-(Complex.I / (hbar : ℂ))) •
        (⁅ensemble.baseHamiltonian.1, X ω t - ensemble.average (fun ξ => X ξ t)⁆ +
          ⁅(ensemble.impurityPotential ω).1, X ω t⁆ -
          ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1,
            X ξ t - ensemble.average (fun ζ => X ζ t)⁆))) t := by
  have hd := (hX ω).sub (ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar X t hX)
  rw [← smul_sub] at hd
  convert hd using 1
  rw [show (ensemble.configurationHamiltonian ω).1 =
    ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1 from rfl]
  simp only [LieRing.of_associative_ring_bracket, mul_add, add_mul, mul_sub, sub_mul]
  congr 1
  abel

/-- The mean equation holds for the actual configuration-wise bounded
density evolution, with arbitrary initial density operators. -/
theorem hasDerivAt_average_evolveDensityOperator
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (ρ : Ω → DensityOperator H) (t : ℝ) :
    let X := fun ω s =>
      (evolveDensityOperator (ensemble.configurationSystem hbar hbar_pos ω) (ρ ω) s).op
    HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
      ((-(Complex.I / (hbar : ℂ))) •
        (⁅ensemble.baseHamiltonian.1, ensemble.average (fun ω => X ω t)⁆ +
          ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
            X ω t - ensemble.average (fun ξ => X ξ t)⁆))) t := by
  dsimp only
  apply ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar
  intro ω
  exact vonNeumannEquation (ensemble.configurationSystem hbar hbar_pos ω) (ρ ω) t

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
