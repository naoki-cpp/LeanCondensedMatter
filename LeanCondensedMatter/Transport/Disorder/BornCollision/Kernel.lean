import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Switched Born collision integral

The kernel follows Culcer, Sekine and MacDonald, arXiv:1612.06865, Eqs. (23)–(24).
The infinite-time limit keeps a positive switching rate. The final identity
evaluates the scattering term on a prescribed free backward trajectory.
-/

namespace QuantumTheory.Transport.FiniteDisorderEnsemble

open QuantumTheory.LinearResponse MeasureTheory
open ContinuousLinearMap (commutator finiteDimensionalOperatorTrace finiteDimensionalOperatorTrace_mul_comm)
open scoped Interval
open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype Ω]
variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

local notation "Op" => (H →L[ℂ] H)

/-- Uniform bound on the averaged impurity commutator. -/
theorem norm_average_impurity_lie_le
    (Y : Ω → Op) (M D : ℝ)
    (hV : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ M)
    (hY : ∀ ω, ‖Y ω‖ ≤ D) :
    ‖ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1, Y ω⁆)‖ ≤ 2 * M * D :=
  ensemble.law.norm_finiteWeightedAverage_le_of_forall _ _
    (fun ω => norm_lie_le_of_le _ _ (hV ω) (hY ω))

private noncomputable def bornCollisionLinearMap (ω : Ω) (A : Op) : Op →L[ℂ] Op :=
  let C := ContinuousLinearMap.commutator ℂ Op
  (C (ensemble.impurityPotential ω).1).comp (C.flip A)

/-- Configuration-wise double commutator with the switched backward free orbit.
At `η = 0` it is the pointwise Born kernel of Culcer, Sekine and MacDonald,
Phys. Rev. B 96, 035106 (2017), Eq. (24), without a half-line integrability claim. -/
private noncomputable def configurationBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (ω : Ω) (A : Op) : ℝ → Op :=
  ensemble.bornCollisionLinearMap ω A ∘
    backwardHeisenbergLaplaceIntegrand ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩ η
      (ensemble.impurityPotential ω).1

/-- Ensemble-averaged switched Born kernel determined entirely by the second-moment map.
The free propagators are evaluated at opposite times; no on-shell limit is taken. -/
noncomputable def regularizedBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (A : Op) (τ : ℝ) : Op :=
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let P := freePropagator system τ
  let Q := freePropagator system (-τ)
  Complex.exp (-(η : ℂ) * (τ : ℂ)) •
    (ensemble.secondMoment P * Q * A - ensemble.secondMoment (A * P) * Q -
      P * ensemble.secondMoment (Q * A) + A * P * ensemble.secondMoment Q)

private theorem average_configurationBornCollisionKernel_eq
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (A : Op) (τ : ℝ) :
    ensemble.average (fun ω => ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ) =
      ensemble.regularizedBornCollisionKernel hbar hbar_pos η A τ := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let P := freePropagator system τ
  let Q := freePropagator system (-τ)
  let c := Complex.exp (-(η : ℂ) * (τ : ℂ))
  let V := fun ω => (ensemble.impurityPotential ω).1
  have h (ω : Ω) : ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ =
      c • ⁅V ω, (⁅P * V ω * Q, A⁆)⁆ := by
    change ⁅V ω, (⁅backwardHeisenbergLaplaceIntegrand system η (V ω) τ, A⁆)⁆ = _
    simp only [backwardHeisenbergLaplaceIntegrand, heisenbergEvolution_freePropagatorGroup_apply,
      neg_neg, smul_lie, lie_smul, P, Q, c]
  simp_rw [h]
  change ensemble.average (c • (fun ω => ⁅V ω, (⁅P * V ω * Q, A⁆)⁆)) = _
  rw [map_smul]
  simp only [LieRing.of_associative_ring_bracket, V]
  rw [ensemble.average_doubleCommutator_eq_secondMoment P Q A]
  rfl

private theorem continuous_configurationBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (ω : Ω) (A : Op) :
    Continuous (ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A) := by
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  apply (ensemble.bornCollisionLinearMap ω A).continuous.comp
  exact (by fun_prop : Continuous (fun τ : ℝ => Complex.exp (-(η : ℂ) * (τ : ℂ)))).smul
    ((continuous_heisenbergEvolution system (ensemble.impurityPotential ω).1).comp continuous_neg)

private theorem integrable_configurationBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (ω : Ω) (A : Op) :
    Integrable (ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A)
      (volume.restrict (Set.Ioi 0)) :=
  (ensemble.bornCollisionLinearMap ω A).integrable_comp
    (integrableOn_backwardHeisenbergLaplaceIntegrand
      ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩ η hη (ensemble.impurityPotential ω).1)

/-- The averaged collision kernel is integrable on each finite time window, even at zero rate. -/
private theorem intervalIntegrable_regularizedBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (A : Op) (t : ℝ) :
    IntervalIntegrable (ensemble.regularizedBornCollisionKernel hbar hbar_pos η A) volume 0 t := by
  have hc : Continuous (ensemble.regularizedBornCollisionKernel hbar hbar_pos η A) := by
    change Continuous (fun τ => ensemble.regularizedBornCollisionKernel hbar hbar_pos η A τ)
    simp_rw [← ensemble.average_configurationBornCollisionKernel_eq]
    exact LinearMap.continuous_finiteWeightedAverage ensemble.law.weights _
      (fun ω => ensemble.continuous_configurationBornCollisionKernel hbar hbar_pos η ω A)
  exact hc.intervalIntegrable 0 t

/-- Finite upper-time-cutoff version of the Born collision integral, with switching
rate `η` in inverse time units. Set `η = 0` for the unswitched finite-time equation.
The upper time cutoff is not part of the half-line integral in Culcer et al., Eq. (24). -/
noncomputable def finiteTimeRegularizedBornCollisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η t : ℝ) (A : Op) : Op :=
  ((1 / hbar ^ 2 : ℝ) : ℂ) •
    ∫ τ in (0 : ℝ)..t, ensemble.regularizedBornCollisionKernel hbar hbar_pos η A τ

private theorem finiteTimeRegularizedBornCollisionIntegral_eq_average
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η t : ℝ) (A : Op) :
    ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos η t A =
      ((1 / hbar ^ 2 : ℝ) : ℂ) • ensemble.average (fun ω =>
        ∫ τ in (0 : ℝ)..t, ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ) := by
  have havg : IntervalIntegrable (fun τ => ensemble.average (fun ω =>
      ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ)) volume 0 t := by
    simp_rw [ensemble.average_configurationBornCollisionKernel_eq]
    exact ensemble.intervalIntegrable_regularizedBornCollisionKernel hbar hbar_pos η A t
  have _hsum := havg
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply] at _hsum
  unfold finiteTimeRegularizedBornCollisionIntegral
  simp_rw [← ensemble.average_configurationBornCollisionKernel_eq]
  congr 1
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_smul]
  · intro ω _
    exact ((ensemble.continuous_configurationBornCollisionKernel hbar hbar_pos η ω A).const_smul
      (ensemble.law.weights ω : ℂ)).intervalIntegrable 0 t

/-- Exponentially regularized half-line collision integral. This is not
a claim of existence of the unregularized Markov limit. -/
noncomputable def regularizedBornCollisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (_hη : 0 < η) (A : Op) : Op :=
  ((1 / hbar ^ 2 : ℝ) : ℂ) • ensemble.average (fun ω =>
    ∫ τ in Set.Ioi (0 : ℝ), ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ)

/-- Positive switching rate also gives integrability after disorder averaging. -/
theorem integrable_regularizedBornCollisionKernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    Integrable (ensemble.regularizedBornCollisionKernel hbar hbar_pos η A)
      (volume.restrict (Set.Ioi 0)) := by
  change Integrable (fun τ => ensemble.regularizedBornCollisionKernel hbar hbar_pos η A τ) _
  simp_rw [← ensemble.average_configurationBornCollisionKernel_eq]
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
  apply integrable_finsetSum
  exact fun ω _ => (ensemble.integrable_configurationBornCollisionKernel hbar hbar_pos η hη ω A).smul (ensemble.law.weights ω : ℂ)

/-- At positive switching rate the half-line collision integral is the integral
of the same second-moment kernel as the finite-time collision. -/
theorem regularizedBornCollisionIntegral_eq_integral_kernel
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A =
      ((1 / hbar ^ 2 : ℝ) : ℂ) •
        ∫ τ in Set.Ioi (0 : ℝ), ensemble.regularizedBornCollisionKernel hbar hbar_pos η A τ := by
  have havg : Integrable (fun τ => ensemble.average (fun ω =>
      ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ)) (volume.restrict (Set.Ioi 0)) := by
    simp_rw [ensemble.average_configurationBornCollisionKernel_eq]
    exact ensemble.integrable_regularizedBornCollisionKernel hbar hbar_pos η hη A
  have _hsum : Integrable (fun τ => ∑ ω, (ensemble.law.weights ω : ℂ) •
      ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A τ)
      (volume.restrict (Set.Ioi 0)) := by
    simpa only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply] using havg
  unfold regularizedBornCollisionIntegral
  simp_rw [← ensemble.average_configurationBornCollisionKernel_eq]
  congr 1
  simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply]
  rw [MeasureTheory.integral_finsetSum]
  · simp only [MeasureTheory.integral_smul]
  · exact fun ω _ => (ensemble.integrable_configurationBornCollisionKernel hbar hbar_pos η hη ω A).smul (ensemble.law.weights ω : ℂ)

/-- The switched half-line integral transports the same double commutator
through the backward Heisenberg Laplace transform. -/
theorem regularizedBornCollisionIntegral_eq_laplaceTransform
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A =
      ((1 / hbar ^ 2 : ℝ) : ℂ) • ensemble.average (fun ω =>
        ⁅(ensemble.impurityPotential ω).1,
          (⁅backwardHeisenbergLaplaceTransform system η hη
            (ensemble.impurityPotential ω).1, A⁆)⁆) := by
  intro system
  unfold regularizedBornCollisionIntegral
  congr 1
  apply congrArg ensemble.average
  funext ω
  exact (ensemble.bornCollisionLinearMap ω A).integral_comp_comm
    (integrableOn_backwardHeisenbergLaplaceIntegrand system η hη _)

/-- The switched Born collision integral has zero trace for every input,
including coherences. Cyclicity kills the outer commutator in each configuration
before averaging. This does not imply that diagonal inputs remain diagonal. -/
theorem trace_regularizedBornCollisionIntegral_eq_zero [FiniteDimensional ℂ H]
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    finiteDimensionalOperatorTrace (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A) = 0 := by
  let T := finiteDimensionalOperatorTrace (H := H)
  have hz (B C : Op) : T ⁅B, C⁆ = 0 := by
    change T (B * C - C * B) = 0
    rw [map_sub, sub_eq_zero]
    exact finiteDimensionalOperatorTrace_mul_comm B C
  change T _ = _
  rw [ensemble.regularizedBornCollisionIntegral_eq_laplaceTransform hbar hbar_pos η hη, map_smul]
  change _ • T.toLinearMap (ensemble.average _) = _
  rw [ensemble.map_average]
  simp only [ContinuousLinearMap.coe_coe, hz, ensemble.average_const, smul_zero]

/-- At fixed positive switching rate, the finite observation-time
collision integral converges in operator norm to the half-line integral.
Regulator removal and kinetic scaling are separate limits. -/
theorem tendsto_finiteTimeRegularizedBornCollisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (η : ℝ) (hη : 0 < η) (A : Op) :
    Filter.Tendsto
      (fun t : ℝ => ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos η t A)
      Filter.atTop
      (nhds (ensemble.regularizedBornCollisionIntegral hbar hbar_pos η hη A)) := by
  simp_rw [ensemble.finiteTimeRegularizedBornCollisionIntegral_eq_average]
  let f := fun ω => ensemble.configurationBornCollisionKernel hbar hbar_pos η ω A
  have hω (ω : Ω) : Filter.Tendsto
      (fun t : ℝ => ∫ τ in (0 : ℝ)..t, f ω τ)
      Filter.atTop (nhds (∫ τ in Set.Ioi (0 : ℝ), f ω τ)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi
      (μ := MeasureTheory.volume) (f := f ω) (b := fun t : ℝ => t) 0
      (ensemble.integrable_configurationBornCollisionKernel hbar hbar_pos η hη ω A)
      Filter.tendsto_id
  exact tendsto_const_nhds.smul
    (LinearMap.tendsto_finiteWeightedAverage ensemble.law.weights hω)

/-- A continuous operator history gives an integrable interaction-picture commutator. -/
theorem intervalIntegrable_heisenberg_impurity_commutator
    (system : BoundedFreeSystem H) (V : Op) (m : ℝ → Op) (hm : Continuous m) (t : ℝ) :
    IntervalIntegrable (fun s => heisenbergEvolution (freePropagatorGroup system) s ⁅V, m s⁆)
      volume 0 t :=
  (continuous_heisenbergEvolution_of_continuous system _
    ((commutator ℂ Op V).continuous.comp hm)).intervalIntegrable 0 t

/-- Second-order Born scattering contribution to the Schrödinger-picture
mean equation, with the entire earlier operator trajectory retained. -/
noncomputable def bornScatteringTerm (hbar : ℝ) (hbar_pos : 0 < hbar)
    (m : ℝ → Op) (_hm : Continuous m) (t : ℝ) : Op :=
  let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  let E := heisenbergEvolution (freePropagatorGroup system)
  c • (c • ensemble.average (fun ω => ⁅(ensemble.impurityPotential ω).1,
    E (-t) (∫ s in (0 : ℝ)..t, E s ⁅(ensemble.impurityPotential ω).1, m s⁆)⁆))

/-- If the earlier mean operator is reconstructed by free backward
evolution of its present value, the time-nonlocal Born scattering term
is exactly the negative finite-time collision integral. This is an
identity for the specified trajectory, not a claim that the actual
disordered mean follows the clean equation. -/
theorem bornScatteringTerm_free_backward_eq_neg_collisionIntegral
    (hbar : ℝ) (hbar_pos : 0 < hbar) (t : ℝ) (A : Op) :
    let system : BoundedFreeSystem H := ⟨ensemble.baseHamiltonian, hbar, hbar_pos⟩
    let E := heisenbergEvolution (freePropagatorGroup system)
    ensemble.bornScatteringTerm hbar hbar_pos (fun s => E (t - s) A)
        ((continuous_heisenbergEvolution system A).comp (continuous_const.sub continuous_id)) t =
      -ensemble.finiteTimeRegularizedBornCollisionIntegral hbar hbar_pos 0 t A := by
  intro system E
  let c : ℂ := -(Complex.I / (hbar : ℂ))
  have hc : c * c = -((1 / hbar ^ 2 : ℝ) : ℂ) := by
    have hh : (hbar : ℂ) ≠ 0 := by exact_mod_cast hbar_pos.ne'
    dsimp only [c]
    push_cast
    field_simp [hh]
    simp
  rw [ensemble.finiteTimeRegularizedBornCollisionIntegral_eq_average]
  unfold bornScatteringTerm
  change c • (c • ensemble.average _) =
    -(((1 / hbar ^ 2 : ℝ) : ℂ) • ensemble.average _)
  rw [smul_smul, hc, ← neg_smul]
  have heq (ω : Ω) (τ : ℝ) :
      ensemble.configurationBornCollisionKernel hbar hbar_pos 0 ω A τ =
      ⁅(ensemble.impurityPotential ω).1, (⁅E (-τ) (ensemble.impurityPotential ω).1, A⁆)⁆ := by
    simp only [configurationBornCollisionKernel, Function.comp_apply, backwardHeisenbergLaplaceIntegrand,
      Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero, one_smul]
    rfl
  have hk (ω : Ω) : Continuous (fun τ : ℝ =>
      ⁅(ensemble.impurityPotential ω).1, (⁅E (-τ) (ensemble.impurityPotential ω).1, A⁆)⁆) := by
    simp_rw [← heq]
    exact ensemble.continuous_configurationBornCollisionKernel hbar hbar_pos 0 ω A
  have _hkint (ω : Ω) := (hk ω).intervalIntegrable (μ := volume) 0 t
  simp_rw [heq]
  have hpoint (ω : Ω) :
      ⁅(ensemble.impurityPotential ω).1, E (-t) (∫ s in (0 : ℝ)..t,
        E s ⁅(ensemble.impurityPotential ω).1, E (t - s) A⁆)⁆ =
      ∫ τ in (0 : ℝ)..t, ⁅(ensemble.impurityPotential ω).1,
        (⁅E (-τ) (ensemble.impurityPotential ω).1, A⁆)⁆ := by
    let V := (ensemble.impurityPotential ω).1
    let L := ContinuousLinearMap.mulLeftRight ℂ Op
      (freePropagator system t) (freePropagator system (-t))
    let C := ContinuousLinearMap.commutator ℂ Op V
    have hL (Y : Op) : L Y = E (-t) Y := by
      simp only [L, ContinuousLinearMap.mulLeftRight_apply, E,
        heisenbergEvolution_freePropagatorGroup_apply, neg_neg]
    have hC (Y : Op) : C Y = ⁅V, Y⁆ := rfl
    let f : ℝ → Op := fun s => E s ⁅V, E (t - s) A⁆
    have hf : Continuous f := by
      apply continuous_heisenbergEvolution_of_continuous
      exact (commutator ℂ Op V).continuous.comp
        ((continuous_heisenbergEvolution system A).comp (continuous_const.sub continuous_id))
    have hi : IntervalIntegrable f MeasureTheory.volume 0 t :=
      hf.intervalIntegrable 0 t
    have _hmap : IntervalIntegrable (fun x => ⁅V, E (-t) (f x)⁆) volume 0 t := by
      simp_rw [← hL, ← hC]
      exact ((C.comp L).continuous.comp hf).intervalIntegrable 0 t
    have hmap := ((C.comp L).intervalIntegral_comp_comm hi).symm
    simp only [ContinuousLinearMap.comp_apply, hL, hC] at hmap
    change ⁅V, E (-t) (∫ s in (0 : ℝ)..t, f s)⁆ = _
    rw [hmap]
    let k : ℝ → Op := fun τ => ⁅V, (⁅E (-τ) V, A⁆)⁆
    have _hint : IntervalIntegrable k volume 0 t := (hk ω).intervalIntegrable 0 t
    have _hrev : IntervalIntegrable (fun s => k (t - s)) volume 0 t :=
      ((hk ω).comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t
    calc
      _ = ∫ s in (0 : ℝ)..t, k (t - s) := by
        apply intervalIntegral.integral_congr
        intro s _
        have hrel (Y : Op) : E (-t) (E s Y) = E (s - t) Y := by
          simpa only [E, sub_eq_add_neg] using
            heisenbergEvolution_heisenbergEvolution (freePropagatorGroup system) Y s (-t)
        have hc : E (s - t) (E (t - s) A) = A := by
          simp only [E, heisenbergEvolution_heisenbergEvolution,
            show t - s + (s - t) = 0 by ring, heisenbergEvolution_zero]
        dsimp only [f, k]
        rw [hrel]
        simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul, hc,
          show -(t - s) = s - t by ring]
      _ = ∫ τ in (0 : ℝ)..t, k τ := by
        simpa using intervalIntegral.integral_comp_sub_left
          (f := k) (a := (0 : ℝ)) (b := t) t
  congr 1
  exact congrArg ensemble.average (funext hpoint)

end

end QuantumTheory.Transport.FiniteDisorderEnsemble
