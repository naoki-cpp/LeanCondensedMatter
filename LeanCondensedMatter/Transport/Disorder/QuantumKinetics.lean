import LeanCondensedMatter.Transport.Disorder.BornCollision.Kernel
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.Dynamics.EquationsOfMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Quantum kinetics of a finite disorder ensemble

For centered impurities the mean and fluctuation obey the coupled von Neumann
equations of Culcer, Sekine and MacDonald, arXiv:1612.06865, Eq. (20).
We bound the error in replacing the mean history by free backward evolution.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

open QuantumTheory.LinearResponse MeasureTheory
open ContinuousLinearMap (commutator)
open scoped Interval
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
    (fun ω => (ensemble.law.weights ω : ℂ))
    (by exact_mod_cast ensemble.law.total_of_fintype) B K X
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
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (_hhbar : hbar ≠ 0)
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
    exact HasDerivAt.fun_sum (fun ω _ => (hX ω).const_smul (ensemble.law.weights ω : ℂ))
  change HasDerivAt (fun s => ensemble.average (fun ω => X ω s))
    (ensemble.average (c • F)) t at hd
  simpa only [map_smul, F, ensemble.average_configuration_lie hcentered] using hd

/-- Subtracting the exact mean equation gives the fluctuation dynamics.
The last two terms form a centered impurity commutator; neither may be
dropped in the exact equation. -/
theorem hasDerivAt_fluctuation_of_vonNeumann
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (_hhbar : hbar ≠ 0)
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
  have hd := (hX ω).sub (ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar _hhbar X t hX)
  rw [← smul_sub] at hd
  convert hd using 1
  rw [show (ensemble.configurationHamiltonian ω).1 =
    ensemble.baseHamiltonian.1 + (ensemble.impurityPotential ω).1 from rfl]
  simp only [LieRing.of_associative_ring_bracket, mul_add, add_mul, mul_sub, sub_mul]
  congr 1
  abel

private theorem intervalIntegrable_evolved_impurity_source
    (system : BoundedFreeSystem H) (c : ℂ) (ω : Ω) (A : ℝ → Op) (g : Ω → ℝ → Op)
    (hA : Continuous A) (hg : ∀ ξ, Continuous (g ξ)) (a b : ℝ) :
    IntervalIntegrable (fun s => heisenbergEvolution (freePropagatorGroup system) s
      (c • (⁅(ensemble.impurityPotential ω).1, A s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))))
      volume a b := by
  apply Continuous.intervalIntegrable
  apply continuous_heisenbergEvolution_of_continuous
  exact (((commutator ℂ Op (ensemble.impurityPotential ω).1).continuous.comp hA).sub
    (LinearMap.continuous_finiteWeightedAverage ensemble.law.weights
      (fun ξ s => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)
      (fun ξ => (commutator ℂ Op (ensemble.impurityPotential ξ).1).continuous.comp
        (hg ξ)))).const_smul c

/-- Exact finite-time interaction-picture fluctuation equation. The source
retains the entire impurity commutator minus its ensemble mean; the initial
fluctuation is not assumed to vanish. This is prior to the Born truncation
in Culcer, Sekine and MacDonald (2017), Sec. IV.

The microscopic differentiability hypothesis guarantees finite-time source
integrability. No infinite-time integral or time-local approximation is asserted. -/
theorem fluctuation_interactionPicture_eq_initial_add_integral
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (ω : Ω) (t₀ t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let g := fun s => X ω s - ensemble.average (fun ξ => X ξ s)
    let F := fun s => (-(Complex.I / (hbar : ℂ))) •
      (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1,
          X ξ s - ensemble.average (fun ζ => X ζ s)⁆))
    heisenbergEvolution (freePropagatorGroup system) t (g t) =
      heisenbergEvolution (freePropagatorGroup system) t₀ (g t₀) +
        ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s (F s) := by
  intro system g F
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
  have hmean := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X hcont
  have hF := ensemble.intervalIntegrable_evolved_impurity_source system
    (-(Complex.I / (hbar : ℂ))) ω (X ω)
    (fun ξ s => X ξ s - ensemble.average (fun ζ => X ζ s))
    (hcont ω) (fun ξ => (hcont ξ).sub hmean) t₀ t
  refine heisenbergEvolution_eq_add_integral_of_vonNeumann_source system g F t₀ t
    (fun s => ?_) hF
  simpa only [system, g, F, smul_add, smul_sub, add_sub_assoc] using
    ensemble.hasDerivAt_fluctuation_of_vonNeumann hcentered hbar hbar_pos.ne' X s (hX s) ω

/-- Exact separation of the first impurity insertion in the fluctuation
from its initial value and the remaining centered fluctuation source.
This is a finite-time identity preceding the Born approximation of
Culcer, Sekine and MacDonald (2017), Sec. IV. The last integral is retained,
not assumed small. -/
theorem fluctuation_interactionPicture_eq_born_add_remainder
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (ω : Ω) (t₀ t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let g := fun ξ s => X ξ s - m s
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    heisenbergEvolution (freePropagatorGroup system) t (g ω t) =
      heisenbergEvolution (freePropagatorGroup system) t₀ (g ω t₀) +
        (∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s
          (c • ⁅(ensemble.impurityPotential ω).1, m s⁆)) +
        ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s
          (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
            ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))) := by
  intro system m g c
  let A : ℝ → Op := fun s => c • ⁅(ensemble.impurityPotential ω).1, m s⁆
  let B : ℝ → Op := fun s => c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
    ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
  have hm : Continuous m := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X hcont
  have hg (ξ : Ω) : Continuous (g ξ) := (hcont ξ).sub hm
  have hA : Continuous A :=
    ((commutator ℂ Op (ensemble.impurityPotential ω).1).continuous.comp hm).const_smul c
  have hB : Continuous B :=
    (((commutator ℂ Op (ensemble.impurityPotential ω).1).continuous.comp (hg ω)).sub
      (LinearMap.continuous_finiteWeightedAverage ensemble.law.weights
        (fun ξ s => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)
        (fun ξ => (commutator ℂ Op (ensemble.impurityPotential ξ).1).continuous.comp (hg ξ)))).const_smul c
  have hsplit (s : ℝ) :
      c • (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆)) =
        A s + B s := by
    dsimp only [A, B, g]
    simp only [lie_sub, smul_sub]
    abel
  have _hF := ensemble.intervalIntegrable_evolved_impurity_source system c ω (X ω) g
    (hcont ω) hg t₀ t
  have _hAB := (continuous_heisenbergEvolution_of_continuous system (fun s => A s + B s)
    (hA.add hB)).intervalIntegrable (μ := volume) t₀ t
  have hEA := (continuous_heisenbergEvolution_of_continuous system A hA).intervalIntegrable (μ := volume) t₀ t
  have hEB := (continuous_heisenbergEvolution_of_continuous system B hB).intervalIntegrable (μ := volume) t₀ t
  have _hsum := hEA.add hEB
  have h := ensemble.fluctuation_interactionPicture_eq_initial_add_integral
    hcentered hbar hbar_pos X hX ω t₀ t
  change heisenbergEvolution (freePropagatorGroup system) t (g ω t) =
    heisenbergEvolution (freePropagatorGroup system) t₀ (g ω t₀) +
      ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s
        (c • (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
          ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))) at h
  simp_rw [hsplit, map_add] at h
  rw [intervalIntegral.integral_add hEA hEB] at h
  simpa only [← add_assoc] using h

/-- Exact finite-time decomposition of the mean equation in the
Schrödinger picture. The initial-fluctuation contribution, the two impurity
commutators (Born scattering term), and the remaining centered source are all
retained. In particular no weak-disorder remainder estimate is claimed. -/
theorem hasDerivAt_average_eq_born_add_remainder
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (t₀ t : ℝ) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let g := fun ξ s => X ξ s - m s
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    let E := heisenbergEvolution (freePropagatorGroup system)
    have hcont : ∀ ξ, Continuous (X ξ) :=
      fun ξ => continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
    have hm : Continuous m := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X hcont
    have _hborn (ω : Ω) : IntervalIntegrable
        (fun s => E s ⁅(ensemble.impurityPotential ω).1, m s⁆) volume t₀ t :=
      (continuous_heisenbergEvolution_of_continuous system _
        ((commutator ℂ Op (ensemble.impurityPotential ω).1).continuous.comp hm)).intervalIntegrable t₀ t
    have _hrem (ω : Ω) := ensemble.intervalIntegrable_evolved_impurity_source system c ω (g ω) g
      ((hcont ω).sub hm) (fun ξ => (hcont ξ).sub hm) t₀ t
    let initial := fun ω => E (t₀ - t) (g ω t₀)
    let born := fun ω => E (-t) (∫ s in t₀..t, E s
      ⁅(ensemble.impurityPotential ω).1, m s⁆)
    let remainder := fun ω => E (-t) (∫ s in t₀..t, E s
      (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))))
    HasDerivAt m
      (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
        c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, initial ω⁆) +
        c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆)) +
        c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆)) t := by
  intro system m g c E _hcont _hm hborn _hrem initial born remainder
  have hsplit (ω : Ω) : g ω t = initial ω + c • born ω + remainder ω := by
    have _hscaled : IntervalIntegrable (fun s =>
        c • E s ⁅(ensemble.impurityPotential ω).1, m s⁆) volume t₀ t := (hborn ω).smul c
    have _hfirst : IntervalIntegrable (fun s =>
        E s (c • ⁅(ensemble.impurityPotential ω).1, m s⁆)) volume t₀ t := by
      simp_rw [map_smul]
      exact _hscaled
    have hbornIntegral : (∫ s in t₀..t, E s (c • ⁅(ensemble.impurityPotential ω).1, m s⁆)) =
        c • (∫ s in t₀..t, E s ⁅(ensemble.impurityPotential ω).1, m s⁆) := by
      simp_rw [map_smul]
      rw [intervalIntegral.integral_smul]
    have h := ensemble.fluctuation_interactionPicture_eq_born_add_remainder
      hcentered hbar hbar_pos X hX ω t₀ t
    change E t (g ω t) = E t₀ (g ω t₀) +
      (∫ s in t₀..t, E s (c • ⁅(ensemble.impurityPotential ω).1, m s⁆)) +
      ∫ s in t₀..t, E s (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))) at h
    rw [hbornIntegral] at h
    have he := congrArg (E (-t)) h
    rw [map_add, map_add, map_smul] at he
    simp only [E, heisenbergEvolution_heisenbergEvolution, add_neg_cancel, heisenbergEvolution_zero] at he
    simpa only [initial, born, remainder, E, sub_eq_add_neg t₀ t] using he
  have hd := ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar hbar_pos.ne' X t (hX t)
  change HasDerivAt m (c • (⁅ensemble.baseHamiltonian.1, m t⁆ +
    ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, g ω t⁆))) t at hd
  have hfun : (fun ω => ⁅(ensemble.impurityPotential ω).1, g ω t⁆) =
      (fun ω => ⁅(ensemble.impurityPotential ω).1, initial ω⁆) +
      c • (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆) +
      (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆) := by
    funext ω
    rw [hsplit ω]
    simp only [Pi.add_apply, Pi.smul_apply, lie_add, lie_smul]
  rw [hfun, map_add, map_add, map_smul] at hd
  simp only [smul_add] at hd
  convert hd using 1
  abel

private theorem norm_impurity_source_le
    (ω : Ω) (X : Op) (Y : Ω → Op) (c : ℂ) (M B D : ℝ)
    (hV : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (hX : ‖X‖ ≤ B) (hY : ∀ ξ, ‖Y ξ‖ ≤ D) :
    ‖c • (⁅(ensemble.impurityPotential ω).1, X⁆ -
      ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, Y ξ⁆))‖ ≤
      ‖c‖ * (2 * M * B + 2 * M * D) := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (norm_lie_le_of_le _ _ (hV ω) hX)
      (ensemble.norm_average_impurity_lie_le Y M D hV hY))) (norm_nonneg _)

/-- For a configuration-independent initial operator, unitary evolution bounds
the microscopic trajectories. The exact disorder fluctuation is first order in
the uniform impurity norm on every fixed finite time interval. -/
theorem norm_fluctuation_le_of_common_initial
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (ω : Ω) (t : ℝ) :
    ‖X ω t - ensemble.average (fun ξ => X ξ t)‖ ≤
      6 * ‖Complex.I / (hbar : ℂ)‖ * M * ‖X₀‖ * |t| := by
  let B := ‖X₀‖
  have htrajectory (s : ℝ) (ω : Ω) : ‖X ω s‖ ≤ B := by
    rw [eq_heisenbergEvolution_neg_of_vonNeumann
      (ensemble.configurationSystem hbar hbar_pos ω) (X ω) (fun u => hX u ω) s,
      norm_heisenbergEvolution, hinit ω]
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let g := fun ξ s => X ξ s - ensemble.average (fun ζ => X ζ s)
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let F : ℝ → Op := fun s => c • (⁅(ensemble.impurityPotential ω).1, X ω s⁆ -
    ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
  have hm := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X hcont
  have _hi := ensemble.intervalIntegrable_evolved_impurity_source
    system c ω (X ω) g (hcont ω) (fun ξ => (hcont ξ).sub hm) 0 t
  have hg (ξ : Ω) (s : ℝ) : ‖g ξ s‖ ≤ 2 * B := by
    exact ensemble.law.norm_sub_finiteWeightedAverage_le_of_forall
      (fun ζ => X ζ s) 0 B
      (fun ζ => by simpa only [sub_zero] using htrajectory s ζ) ξ
  have hsource (s : ℝ) : ‖E s (F s)‖ ≤ 6 * ‖c‖ * M * B := by
    simp only [E, norm_heisenbergEvolution]
    exact (ensemble.norm_impurity_source_le ω (X ω s) (fun ξ => g ξ s) c
      M B (2 * B) hpotential (htrajectory s ω) (fun ξ => hg ξ s)).trans_eq (by ring)
  have h := ensemble.fluctuation_interactionPicture_eq_initial_add_integral
    hcentered hbar hbar_pos X hX ω 0 t
  change E t (g ω t) = E 0 (g ω 0) + ∫ s in (0 : ℝ)..t, E s (F s) at h
  have hz : g ω 0 = 0 := by simp only [g, hinit, ensemble.average_const, sub_self]
  rw [hz, map_zero, zero_add] at h
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := t) (C := 6 * ‖c‖ * M * B)
    (f := fun s => E s (F s)) (fun s _ => hsource s)
  rw [← h] at hint
  simp only [E, norm_heisenbergEvolution, sub_zero] at hint
  simpa only [g, c, norm_neg] using hint

/-- A uniform bound on the difference between two histories bounds the
difference of their Born scattering contributions. In particular, one may
take the second history to be the free backward evolution of the present
mean operator. This does not assume that the history error is small. -/
theorem norm_bornScatteringTerm_sub_le
    (hbar : ℝ) (hbar_pos : 0 < hbar) (m n : ℝ → Op)
    (hm : Continuous m) (hn : Continuous n)
    (M D : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (t : ℝ) (hD : ∀ s ∈ Set.uIoc 0 t, ‖m s - n s‖ ≤ D) :
    ‖ensemble.bornScatteringTerm hbar hbar_pos m hm t -
      ensemble.bornScatteringTerm hbar hbar_pos n hn t‖ ≤
      4 * ‖Complex.I / (hbar : ℂ)‖ ^ 2 * M ^ 2 * D * |t| := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let F (p : ℝ → Op) (_hp : Continuous p) (ω : Ω) : Op :=
    ⁅(ensemble.impurityPotential ω).1, E (-t) (∫ s in (0 : ℝ)..t,
      E s ⁅(ensemble.impurityPotential ω).1, p s⁆)⁆
  let d : ℝ → Op := fun s => m s - n s
  have hF (ω : Ω) : F m hm ω - F n hn ω = F d (hm.sub hn) ω := by
    let C := commutator ℂ Op (ensemble.impurityPotential ω).1
    have him : IntervalIntegrable (fun s => E s ⁅(ensemble.impurityPotential ω).1, m s⁆)
        MeasureTheory.volume 0 t :=
      (continuous_heisenbergEvolution_of_continuous system _ (C.continuous.comp hm)).intervalIntegrable 0 t
    have hin : IntervalIntegrable (fun s => E s ⁅(ensemble.impurityPotential ω).1, n s⁆)
        MeasureTheory.volume 0 t :=
      (continuous_heisenbergEvolution_of_continuous system _ (C.continuous.comp hn)).intervalIntegrable 0 t
    have _hid := him.sub hin
    have hsplit (s : ℝ) : E s ⁅(ensemble.impurityPotential ω).1, d s⁆ =
        E s ⁅(ensemble.impurityPotential ω).1, m s⁆ -
          E s ⁅(ensemble.impurityPotential ω).1, n s⁆ := by
      dsimp only [d]
      rw [lie_sub, map_sub]
    dsimp only [F]
    simp_rw [hsplit]
    rw [intervalIntegral.integral_sub him hin, map_sub, lie_sub]
  change ‖c • (c • ensemble.average (F m hm)) -
    c • (c • ensemble.average (F n hn))‖ ≤ _
  rw [← smul_sub, ← smul_sub, ← map_sub]
  have heq : F m hm - F n hn = F d (hm.sub hn) := funext hF
  rw [heq, norm_smul, norm_smul]
  have hbound (ω : Ω) : ‖F d (hm.sub hn) ω‖ ≤ 2 * M * ((2 * M * D) * |t|) := by
    apply norm_lie_le_of_le _ _ (hpotential ω)
    simp only [E, norm_heisenbergEvolution]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := 2 * M * D)
      (f := fun s => E s ⁅(ensemble.impurityPotential ω).1, d s⁆) (fun s hs => by
        simp only [E, norm_heisenbergEvolution]
        exact norm_lie_le_of_le _ _ (hpotential ω) (hD s hs))
  have havg := ensemble.law.norm_finiteWeightedAverage_le_of_forall (F d (hm.sub hn))
    (2 * M * ((2 * M * D) * |t|)) hbound
  calc
    _ ≤ ‖c‖ * (‖c‖ * (2 * M * ((2 * M * D) * |t|))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left havg (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by simp only [c, norm_neg]; ring

/-- The averaged microscopic equation differs from its clean and second-order
Born scattering terms by at most a cubic impurity contribution for a common
initial operator. This is an estimate on the equation itself, at fixed time,
not a bound on the difference between solutions of two evolution equations. -/
theorem norm_deriv_average_sub_born_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M) (t : ℝ) :
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    have _hd := (ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar hbar_pos.ne'
      X t (hX t)).differentiableAt
    ‖deriv m t - (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      ensemble.bornScatteringTerm hbar hbar_pos m
        (LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X
          (fun ξ => continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt)) t)‖ ≤
      48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * |t| ^ 2 := by
  intro m c _hd
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt
  have hm : Continuous m := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X hcont
  have _hi (ω : Ω) := intervalIntegrable_heisenberg_impurity_commutator
    system (ensemble.impurityPotential ω).1 m hm t
  let born := fun ω => E (-t) (∫ s in (0 : ℝ)..t, E s
    ⁅(ensemble.impurityPotential ω).1, m s⁆)
  change ‖deriv m t - (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
    c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆)))‖ ≤ _
  let g := fun ξ s => X ξ s - m s
  have hgc (ξ : Ω) : Continuous (g ξ) := (hcont ξ).sub hm
  have _hr (ω : Ω) := ensemble.intervalIntegrable_evolved_impurity_source
    system c ω (g ω) g (hgc ω) hgc 0 t
  let remainder := fun ω => E (-t) (∫ s in (0 : ℝ)..t, E s
      (c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
        ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))))
  have hd := ensemble.hasDerivAt_average_eq_born_add_remainder
    hcentered hbar hbar_pos X hX 0 t
  change HasDerivAt m
    (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, E (0 - t) (g ω 0)⁆) +
      c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, born ω⁆)) +
      c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, remainder ω⁆)) t at hd
  have hg (ω : Ω) : g ω 0 = 0 := by
    simp only [g, m, hinit, ensemble.average_const, sub_self]
  simp only [hg, map_zero, lie_zero, ensemble.average_const, smul_zero, add_zero] at hd
  rw [hd.deriv, add_sub_cancel_left]
  let B := ‖X₀‖
  have hB : 0 ≤ B := norm_nonneg _
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpotential ensemble.law.nonempty.some)
  let D : ℝ := 6 * ‖c‖ * M * B * |t|
  have hg (ξ : Ω) (s : ℝ) (hs : s ∈ Set.uIoc 0 t) : ‖g ξ s‖ ≤ D := by
    have hm : min 0 t ≤ s ∧ s ≤ max 0 t := Set.uIoc_subset_uIcc hs
    have hsAbs : |s| ≤ |t| :=
      abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg t)) (neg_abs_le t)).trans hm.1,
        hm.2.trans (max_le (abs_nonneg t) (le_abs_self t))⟩
    have h := ensemble.norm_fluctuation_le_of_common_initial hcentered hbar hbar_pos
      X hX X₀ hinit M hpotential ξ s
    change ‖g ξ s‖ ≤ _ at h
    dsimp only [D]
    calc
      _ ≤ 6 * ‖c‖ * M * B * |s| := by simpa only [c, norm_neg] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left hsAbs (by positivity)
  have hrem (ω : Ω) : ‖remainder ω‖ ≤ (4 * ‖c‖ * M * D) * |t| := by
    let F : ℝ → Op := fun s => c • (⁅(ensemble.impurityPotential ω).1, g ω s⁆ -
      ensemble.average (fun ξ => ⁅(ensemble.impurityPotential ξ).1, g ξ s⁆))
    have hsource (s : ℝ) (hs : s ∈ Set.uIoc 0 t) :
        ‖E s (F s)‖ ≤ 4 * ‖c‖ * M * D := by
      simp only [E, norm_heisenbergEvolution]
      exact (ensemble.norm_impurity_source_le ω (g ω s) (fun ξ => g ξ s) c
        M D D hpotential (hg ω s hs) (fun ξ => hg ξ s hs)).trans_eq (by ring)
    change ‖E (-t) (∫ s in (0 : ℝ)..t, E s (F s))‖ ≤ _
    simp only [E, norm_heisenbergEvolution]
    simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := t) (C := 4 * ‖c‖ * M * D)
      (f := fun s => E s (F s)) hsource
  have havg := ensemble.norm_average_impurity_lie_le remainder M _ hpotential hrem
  rw [norm_smul]
  calc
    _ ≤ ‖c‖ * (2 * M * ((4 * ‖c‖ * M * D) * |t|)) :=
      mul_le_mul_of_nonneg_left havg (norm_nonneg _)
    _ = _ := by dsimp only [D]; ring

/-- The exact mean history differs from free backward propagation of its
present value only at second order in the impurity norm. The estimate uses
the first-order fluctuation bound, not a Markov approximation. -/
theorem norm_average_sub_free_backward_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let m := fun u => ensemble.average (fun ξ => X ξ u)
    ‖m s - heisenbergEvolution (freePropagatorGroup system) (t - s) (m t)‖ ≤
      12 * ‖Complex.I / (hbar : ℂ)‖ ^ 2 * M ^ 2 * ‖X₀‖ * t * (t - s) := by
  intro system m
  let E := heisenbergEvolution (freePropagatorGroup system)
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let g := fun ξ u => X ξ u - m u
  let F : ℝ → Op := fun u => c • ensemble.average (fun ξ =>
    ⁅(ensemble.impurityPotential ξ).1, g ξ u⁆)
  have hcont (ξ : Ω) : Continuous (X ξ) :=
    continuous_iff_continuousAt.2 fun u => (hX u ξ).continuousAt
  have hm : Continuous m := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X hcont
  have hF : Continuous F :=
    (LinearMap.continuous_finiteWeightedAverage ensemble.law.weights
      (fun ξ u => ⁅(ensemble.impurityPotential ξ).1, g ξ u⁆)
      (fun ξ => (commutator ℂ Op (ensemble.impurityPotential ξ).1).continuous.comp
        ((hcont ξ).sub hm))).const_smul c
  have hi : IntervalIntegrable (fun u => E u (F u)) MeasureTheory.volume s t :=
    (continuous_heisenbergEvolution_of_continuous system F hF).intervalIntegrable s t
  have hFTC : (∫ u in s..t, E u (F u)) = E t (m t) - E s (m s) := by
    have h := heisenbergEvolution_eq_add_integral_of_vonNeumann_source system m F s t
      (fun u => by
        simpa only [system, m, g, F, c, smul_add] using
          ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar hbar_pos.ne' X u (hX u)) hi
    rw [show E t (m t) = _ from h, add_sub_cancel_left]
  have hM : 0 ≤ M := (norm_nonneg _).trans (hpotential ensemble.law.nonempty.some)
  let C : ℝ := 12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t
  have hbound (u : ℝ) (hu : u ∈ Set.uIoc s t) : ‖E u (F u)‖ ≤ C := by
    rw [Set.uIoc_of_le hst] at hu
    have hu₀ : 0 ≤ u := hs.trans hu.1.le
    let D : ℝ := 6 * ‖c‖ * M * ‖X₀‖ * u
    have hg (ξ : Ω) : ‖g ξ u‖ ≤ D := by
      simpa only [g, m, D, c, norm_neg, abs_of_nonneg hu₀] using
        ensemble.norm_fluctuation_le_of_common_initial hcentered hbar hbar_pos
          X hX X₀ hinit M hpotential ξ u
    have havg := ensemble.norm_average_impurity_lie_le (fun ξ => g ξ u) M D hpotential hg
    simp only [E, norm_heisenbergEvolution]
    dsimp only [F]
    rw [norm_smul]
    calc
      _ ≤ ‖c‖ * (2 * M * D) := mul_le_mul_of_nonneg_left havg (norm_nonneg _)
      _ = (12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖) * u := by dsimp only [D]; ring
      _ ≤ C := mul_le_mul_of_nonneg_left hu.2 (by positivity)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := s) (b := t) (C := C) (f := fun u => E u (F u)) hbound
  rw [hFTC, abs_of_nonneg (sub_nonneg.mpr hst)] at hnorm
  have heq : E s (E (t - s) (m t)) = E t (m t) := by
    simp only [E, heisenbergEvolution_heisenbergEvolution, sub_add_cancel]
  change ‖m s - E (t - s) (m t)‖ ≤ _
  calc
    _ = ‖E s (m s - E (t - s) (m t))‖ := (norm_heisenbergEvolution _ _ _).symm
    _ = ‖E t (m t) - E s (m s)‖ := by rw [map_sub, heq, norm_sub_rev]
    _ ≤ _ := by simpa only [C, c, norm_neg] using hnorm

/-- Finite-time time-local Born equation: in addition to the cubic Born
remainder, replacing the actual history by the clean backward evolution
costs at most a fourth-order impurity contribution. The estimate is on
the exact derivative, not on a long-time kinetic limit. -/
theorem norm_deriv_average_add_collisionIntegral_le
    (hcentered : ensemble.IsCentered) (hbar : ℝ) (hbar_pos : 0 < hbar)
    (X : Ω → ℝ → Op)
    (hX : ∀ s ω, HasDerivAt (X ω)
      ((-(Complex.I / (hbar : ℂ))) •
        ⁅(ensemble.configurationHamiltonian ω).1, X ω s⁆) s)
    (X₀ : Op) (hinit : ∀ ω, X ω 0 = X₀)
    (M : ℝ) (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (t : ℝ) (ht : 0 ≤ t) :
    let m := fun s => ensemble.average (fun ξ => X ξ s)
    let c : ℂ := -(Complex.I / (hbar : ℂ))
    have _hd := (ensemble.hasDerivAt_average_of_vonNeumann hcentered hbar hbar_pos.ne'
      X t (hX t)).differentiableAt
    ‖deriv m t - c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos 0 t (m t)‖ ≤
      48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * t ^ 2 +
        48 * ‖c‖ ^ 4 * M ^ 4 * ‖X₀‖ * t ^ 3 := by
  intro m c _hd
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let E := heisenbergEvolution (freePropagatorGroup system)
  let n : ℝ → Op := fun s => E (t - s) (m t)
  let D : ℝ := 12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t ^ 2
  have hm : Continuous m := LinearMap.continuous_finiteWeightedAverage ensemble.law.weights X
    (fun ξ => continuous_iff_continuousAt.2 fun s => (hX s ξ).continuousAt)
  have hn : Continuous n := (continuous_heisenbergEvolution system (m t)).comp
    (continuous_const.sub continuous_id)
  have hD (s : ℝ) (hs : s ∈ Set.uIoc 0 t) : ‖m s - n s‖ ≤ D := by
    rw [Set.uIoc_of_le ht] at hs
    have h := ensemble.norm_average_sub_free_backward_le hcentered hbar hbar_pos
      X hX X₀ hinit M hpotential s t hs.1.le hs.2
    change ‖m s - n s‖ ≤ _ at h
    calc
      _ ≤ 12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t * (t - s) := by
        simpa only [c, norm_neg] using h
      _ ≤ (12 * ‖c‖ ^ 2 * M ^ 2 * ‖X₀‖ * t) * t :=
        mul_le_mul_of_nonneg_left (sub_le_self t hs.1.le) (by positivity)
      _ = D := by dsimp only [D]; ring
  have hlocal := ensemble.norm_bornScatteringTerm_sub_le hbar hbar_pos m n
    hm hn M D hpotential t hD
  have heq : ensemble.bornScatteringTerm hbar hbar_pos n hn t =
      -ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos 0 t (m t) :=
    ensemble.bornScatteringTerm_free_backward_eq_neg_collisionIntegral hbar hbar_pos t (m t)
  rw [heq, sub_neg_eq_add, abs_of_nonneg ht] at hlocal
  have hborn := ensemble.norm_deriv_average_sub_born_le hcentered hbar hbar_pos
    X hX X₀ hinit M hpotential t
  change ‖deriv m t - (c • ⁅ensemble.baseHamiltonian.1, m t⁆ +
      ensemble.bornScatteringTerm hbar hbar_pos m hm t)‖ ≤ _ at hborn
  rw [abs_of_nonneg ht] at hborn
  let P := ensemble.bornScatteringTerm hbar hbar_pos m hm t
  let J := ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos 0 t (m t)
  let Q := c • ⁅ensemble.baseHamiltonian.1, m t⁆
  change ‖deriv m t - Q + J‖ ≤ _
  rw [show deriv m t - Q + J = (deriv m t - (Q + P)) + (P + J) by abel]
  calc
    _ ≤ ‖deriv m t - (Q + P)‖ + ‖P + J‖ := norm_add_le _ _
    _ ≤ 48 * ‖c‖ ^ 3 * M ^ 3 * ‖X₀‖ * t ^ 2 +
        4 * ‖c‖ ^ 2 * M ^ 2 * D * t :=
      add_le_add hborn (by simpa only [P, J, c, norm_neg] using hlocal)
    _ = _ := by dsimp only [D]; ring

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
