import LeanCondensedMatter.Math.Analysis.Fourier.OscillatoryIntegral
import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.TransitionProbability
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Transitions between energy eigenvectors and static perturbations

The first Dyson matrix element keeps the time-dependent perturbation inside its
phase integral. For a static perturbation a single sinc-squared kernel includes
resonant t² growth. No long-time or continuum limit is asserted.
-/
namespace QuantumTheory.LinearResponse
open Filter Set
open scoped Topology
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)

/-- Interaction-picture amplitude (Kruczenski, QMII §9.2, Eq. 9.28). The two eigenvector
equations fix the phase without a complete eigenbasis or state probabilities. -/
theorem inner_timeDependentPropagatorFirstVariation_of_eigenvectors
    (initial final : H) (energyInitial energyFinal : ℝ)
    (hinitial : system.hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (energyFinal : ℂ) • final)
    (V : ℝ → H →L[ℂ] H) (time : ℝ)
    (hV : IntervalIntegrable (timeDependentInteractionPerturbation (freePropagatorGroup system) V)
      MeasureTheory.volume 0 time) :
    inner ℂ final
        (timeDependentPropagatorFirstVariation (freePropagatorGroup system) system.hbar V time hV initial) =
      -(Complex.I / (system.hbar : ℂ)) * ∫ s in (0 : ℝ)..time,
        Complex.exp (Complex.I * ((((energyFinal - energyInitial) / system.hbar) * s : ℝ) : ℂ)) *
          inner ℂ final (V s initial) := by
  let L := (innerSL ℂ final).comp (ContinuousLinearMap.apply ℂ H initial)
  have hphase : (fun s => L (timeDependentInteractionPerturbation (freePropagatorGroup system) V s)) =
      (fun s => Complex.exp (Complex.I * ((((energyFinal - energyInitial) / system.hbar) * s : ℝ) : ℂ)) *
        inner ℂ final (V s initial)) := by
    funext s
    simpa only [mul_div_right_comm] using!
      inner_heisenbergEvolution_of_eigenvectors system initial final
        energyInitial energyFinal hinitial hfinal (V s) s
  have hL : IntervalIntegrable
      (fun s => L (timeDependentInteractionPerturbation (freePropagatorGroup system) V s))
      MeasureTheory.volume 0 time :=
    ⟨L.integrableOn_comp hV.1, L.integrableOn_comp hV.2⟩
  have _hphaseInt : IntervalIntegrable
      (fun s => Complex.exp (Complex.I * ((((energyFinal - energyInitial) / system.hbar) * s : ℝ) : ℂ)) *
        inner ℂ final (V s initial)) MeasureTheory.volume 0 time := hphase ▸ hL
  change L (timeDependentPropagatorFirstVariation _ system.hbar _ _ hV) = _
  rw [timeDependentPropagatorFirstVariation, map_smul, smul_eq_mul,
    ← L.intervalIntegral_comp_comm hV, hphase]

/-- The squared first variation uses the continuous sinc kernel, including at zero gap.
The identity needs neither normalized states nor a self-adjoint perturbation. -/
theorem norm_staticTransitionFirstVariation_sq
    (initial final : H) (energyInitial energyFinal : ℝ)
    (hinitial : system.hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (energyFinal : ℂ) • final)
    (V : H →L[ℂ] H) (time : ℝ) :
    ‖inner ℂ final
        (timeDependentPropagatorFirstVariation (freePropagatorGroup system) system.hbar
          (fun _ => V) time ((continuous_heisenbergEvolution system V).intervalIntegrable 0 time) initial)‖ ^ 2 =
      (‖inner ℂ final (V initial)‖ ^ 2 / system.hbar ^ 2) *
        (time ^ 2 * Real.sinc (((energyFinal - energyInitial) / system.hbar) * time / 2) ^ 2) := by
  have hphase : Continuous
      (fun s : ℝ => Complex.exp (Complex.I * ((((energyFinal - energyInitial) / system.hbar) * s : ℝ) : ℂ))) := by
    fun_prop
  have _hphaseInt := hphase.intervalIntegrable (μ := MeasureTheory.volume) 0 time
  have _hamplitude := (hphase.mul (continuous_const (y := inner ℂ final (V initial)))).intervalIntegrable
    (μ := MeasureTheory.volume) 0 time
  rw [inner_timeDependentPropagatorFirstVariation_of_eigenvectors system initial final
    energyInitial energyFinal hinitial hfinal (fun _ => V) time
    ((continuous_heisenbergEvolution system V).intervalIntegrable 0 time),
    intervalIntegral.integral_mul_const]
  change ‖_ * (OscillatoryIntegral.timeIntegral ((energyFinal - energyInitial) / system.hbar) time *
    inner ℂ final (V initial))‖ ^ 2 = _
  simp only [norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, div_pow, one_pow, sq_abs, OscillatoryIntegral.norm_timeIntegral_sq]
  ring

/-- The finite-time kernel controls the leading squared amplitude of the exact Dyson
propagator at fixed finite time, not merely a postulated first-order ansatz.
Orthogonality removes the constant term. The norm-square becomes a transition
probability for normalized states only when the exact dynamics is unitary. -/
theorem tendsto_staticTransitionWeight_div_sq_zero_of_eigenvectors
    (initial final : H) (energyInitial energyFinal : ℝ)
    (hinitial : system.hamiltonian.1 initial = (energyInitial : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (energyFinal : ℂ) • final)
    (horthogonal : inner ℂ final initial = 0) (V : H →L[ℂ] H)
    (time : ℝ) (htime : 0 ≤ time) :
    Tendsto
      (fun lam : ℝ =>
        ‖inner ℂ final (timeDependentInteractionPropagator (freePropagatorGroup system)
          system.hbar (fun _ => V) lam time initial)‖ ^ 2 / lam ^ 2)
      (𝓝[≠] 0)
      (𝓝 ((‖inner ℂ final (V initial)‖ ^ 2 / system.hbar ^ 2) *
        ‖OscillatoryIntegral.timeIntegral ((energyFinal - energyInitial) / system.hbar) time‖ ^ 2)) := by
  have hbound : ∀ s ∈ Icc (0 : ℝ) time,
      ‖timeDependentInteractionPerturbation (freePropagatorGroup system) (fun _ => V) s‖ ≤ ‖V‖ := by
    exact fun s _ => (norm_heisenbergEvolution (freePropagatorGroup system) V s).le
  rw [OscillatoryIntegral.norm_timeIntegral_sq, ← norm_staticTransitionFirstVariation_sq
    system initial final energyInitial energyFinal hinitial hfinal V time]
  exact tendsto_timeDependentTransitionWeight_div_sq_zero_of_bound
    (freePropagatorGroup system) system.hbar initial final horthogonal
    hbound ⟨htime, le_rfl⟩ ((continuous_heisenbergEvolution system V).intervalIntegrable 0 time)

end
end QuantumTheory.LinearResponse
