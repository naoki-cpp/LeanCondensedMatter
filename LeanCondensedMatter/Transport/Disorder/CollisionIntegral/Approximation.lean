import LeanCondensedMatter.QuantumTheory.Disorder.Dynamics
import LeanCondensedMatter.Transport.Disorder.CollisionIntegral.Kernel
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.Dynamics.EquationsOfMotion
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-time Born approximation for the mean evolution

Compare the exact mean equation with the second-order history term and then
with the time-local collision integral of Culcer, Sekine and MacDonald,
arXiv:1612.06865, Eqs. (23)–(24).
-/

namespace QuantumTheory.FiniteDisorderEnsemble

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

end QuantumTheory.FiniteDisorderEnsemble
