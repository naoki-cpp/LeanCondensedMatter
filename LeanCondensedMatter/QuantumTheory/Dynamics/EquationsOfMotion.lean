import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaws
import LeanCondensedMatter.QuantumTheory.Dynamics.HeisenbergDerivation
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
import LeanCondensedMatter.Math.Analysis.ODE.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Bounded quantum equations of motion

This module differentiates the bounded free propagator and derives the Schrödinger, Heisenberg,
and von Neumann equations with the convention

`U₀(t) = exp (-(i t / ℏ) H₀)`.

All derivatives are norm derivatives of bounded operators or Hilbert-space vectors. No
finite-dimensional assumption or unbounded-operator domain argument is used.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

open ContinuousLinearMap
open scoped Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)

/-- The bounded free propagator is norm differentiable, with derivative generated on the left by
`-(i/ℏ) H₀`. -/
theorem hasDerivAt_freePropagator (t : ℝ) :
    HasDerivAt (freePropagator system)
      (schrodingerGenerator system * freePropagator system t) t := by
  change HasDerivAt (fun s => freePropagator system s) _ t
  simpa only [freePropagator_eq_exp, Complex.coe_smul] using
    hasDerivAt_exp_smul_const' (schrodingerGenerator system) t

/-- Explicit bounded Schrödinger equation
`dψ/dt = -(i/ℏ) H₀ ψ`. -/
theorem schrodingerEquation (ψ : H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => freePropagator system s ψ)
      ((-(Complex.I / (system.hbar : ℂ))) •
        system.hamiltonian.1 (freePropagator system t ψ)) t := by
  let evaluation := (ContinuousLinearMap.apply ℂ H ψ).restrictScalars ℝ
  have h := evaluation.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_freePropagator system t)
  simpa [evaluation, Function.comp_def, schrodingerGenerator, mul_apply_eq_comp,
    smul_apply] using h

/-- A continuous linear map intertwining bounded Hamiltonians at the same ℏ
intertwines their Schrödinger evolutions. The map need not be surjective. -/
theorem freePropagator_apply_intertwine {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (target : BoundedFreeSystem K) (j : H →L[ℂ] K)
    (hH : ∀ x, target.hamiltonian.1 (j x) = j (system.hamiltonian.1 x))
    (hhbar : target.hbar = system.hbar) (t : ℝ) (x : H) :
    freePropagator target t (j x) = j (freePropagator system t x) := by
  let G := (schrodingerGenerator target).restrictScalars ℝ
  have hj (s : ℝ) : HasDerivAt (fun r => j (freePropagator system r x))
      (G (j (freePropagator system s x))) s := by
    change HasDerivAt _ ((-(Complex.I / (target.hbar : ℂ))) •
      target.hamiltonian.1 (j (freePropagator system s x))) s
    rw [hhbar, hH, ← map_smul]
    exact (j.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (schrodingerEquation system x s)
  exact congrFun (NormedSpace.eq_of_hasDerivAt_linear (G := fun _ => G) continuous_const
    (schrodingerEquation target (j x)) hj (s := 0) (by simp)) t

/-- Explicit bounded Heisenberg equation
`dA_H/dt = (i/ℏ) [H₀, A_H]`. -/
theorem heisenbergEquation (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun t => heisenbergEvolution (freePropagatorGroup system) t A)
      (ConservationLaw.heisenbergDerivation system.hbar system.hamiltonian.1
        (heisenbergEvolution (freePropagatorGroup system) t A)) t := by
  simpa only [ConservationLaw.heisenbergDerivation_apply, ConservationLaw.heisenbergScale, heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
    Complex.coe_smul, LieRing.of_associative_ring_bracket, schrodingerGenerator,
    neg_smul, smul_neg, neg_neg, mul_smul_comm, smul_mul_assoc, smul_sub] using
    hasDerivAt_exp_conjugate (-schrodingerGenerator system) A t

/-- The bounded Heisenberg derivative is the evolution of the initial
commutator with the same Hamiltonian. -/
theorem heisenbergEquation_initial (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heisenbergEvolution (freePropagatorGroup system) s A)
      (heisenbergEvolution (freePropagatorGroup system) t
        (ConservationLaw.heisenbergDerivation system.hbar system.hamiltonian.1 A)) t := by
  have hH := heisenbergEvolution_eq_self_of_commute_hamiltonian system
    system.hamiltonian.1 (Commute.refl system.hamiltonian.1) t
  simpa only [ConservationLaw.heisenbergDerivation_apply, ConservationLaw.heisenbergScale, map_smul, LieRing.of_associative_ring_bracket, map_sub, map_mul, hH] using
    (heisenbergEquation system A t)

/-- Finite-time Duhamel formula for the forced bounded von Neumann equation in the
interaction picture. The source must be integrable after conjugation, and the initial
operator is retained at either orientation of the interval. -/
theorem heisenbergEvolution_eq_add_integral_of_vonNeumann_source
    (X F : ℝ → H →L[ℂ] H) (t₀ t : ℝ)
    (hX : ∀ s, HasDerivAt X
      ((-(Complex.I / (system.hbar : ℂ))) • ⁅system.hamiltonian.1, X s⁆ + F s) s)
    (hF : IntervalIntegrable (fun s =>
      heisenbergEvolution (freePropagatorGroup system) s (F s)) MeasureTheory.volume t₀ t) :
    heisenbergEvolution (freePropagatorGroup system) t (X t) =
      heisenbergEvolution (freePropagatorGroup system) t₀ (X t₀) +
        ∫ s in t₀..t, heisenbergEvolution (freePropagatorGroup system) s (F s) := by
  let a := schrodingerGenerator system
  have hevol (s : ℝ) (Y : H →L[ℂ] H) :
      heisenbergEvolution (freePropagatorGroup system) s Y =
        NormedSpace.exp (s • (-a)) * Y * NormedSpace.exp (s • a) := by
    simp only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
      a, Complex.coe_smul, neg_smul, smul_neg]
  have hx (s : ℝ) : HasDerivAt X (a * X s - X s * a + F s) s := by
    simpa only [a, schrodingerGenerator, LieRing.of_associative_ring_bracket,
      smul_mul_assoc, mul_smul_comm, smul_sub] using hX s
  have hi : IntervalIntegrable (fun s =>
      NormedSpace.exp (s • -a) * F s * NormedSpace.exp (s • a)) MeasureTheory.volume t₀ t := by
    simpa only [hevol] using hF
  simp_rw [hevol]
  exact exp_conjugate_eq_initial_add_integral_of_forced_commutator a X F t₀ t hx hi

/-- Every norm-differentiable solution of the bounded von Neumann equation
is the unitary orbit of its initial operator, even without positivity or
trace-class assumptions. -/
theorem eq_heisenbergEvolution_neg_of_vonNeumann
    (X : ℝ → H →L[ℂ] H)
    (hX : ∀ s, HasDerivAt X
      ((-(Complex.I / (system.hbar : ℂ))) • ⁅system.hamiltonian.1, X s⁆) s)
    (t : ℝ) :
    X t = heisenbergEvolution (freePropagatorGroup system) (-t) (X 0) := by
  let a := schrodingerGenerator system
  have hx (s : ℝ) : HasDerivAt X (a * X s - X s * a) s := by
    simpa only [a, schrodingerGenerator, LieRing.of_associative_ring_bracket,
      smul_mul_assoc, mul_smul_comm, smul_sub] using hX s
  simpa only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
    a, Complex.coe_smul, neg_smul, neg_neg] using eq_exp_conjugate_of_hasDerivAt a X hx t

/-- Explicit bounded von Neumann equation
`dρ/dt = -(i/ℏ) [H₀, ρ]`. -/
theorem vonNeumannEquation (ρ : DensityOperator H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (evolveDensityOperator system ρ s).op)
      ((-(Complex.I / (system.hbar : ℂ))) •
        ⁅system.hamiltonian.1, (evolveDensityOperator system ρ t).op⁆) t := by
  simpa only [ConservationLaw.heisenbergDerivation_apply, ConservationLaw.heisenbergScale, Function.comp_def, heisenbergEvolution_freePropagatorGroup_apply,
    evolveDensityOperator_op, adjointConjugate, star_freePropagator,
    neg_neg, neg_smul, one_smul] using
    (heisenbergEquation system ρ.op (-t)).scomp t (hasDerivAt_neg t)

/-- For a bounded free Hamiltonian, a density is stationary exactly when it commutes with the
Hamiltonian. No Gibbs hypothesis or nondegeneracy of the spectrum is needed. -/
theorem isStationary_expectation_iff_commute_hamiltonian (ρ : DensityOperator H) :
    IsStationary (freePropagatorGroup system) ρ.expectation ↔
      Commute system.hamiltonian.1 ρ.op := by
  refine ⟨fun h => ?_, isStationary_expectation_of_commute_hamiltonian system ρ⟩
  have hd := vonNeumannEquation system ρ 0
  simp_rw [evolveDensityOperator_eq_self_of_isStationary system ρ h] at hd
  have hzero := hd.unique (hasDerivAt_const (0 : ℝ) ρ.op)
  have hc : -(Complex.I / (system.hbar : ℂ)) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr system.hbar_pos.ne'))
  exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left hc)

/-- A stationary ray is an energy eigenstate; its vector need not be fixed pointwise. -/
theorem isStationary_pure_iff_exists_eigenvalue (ψ : ↥(Metric.sphere (0 : H) 1)) :
    IsStationary (freePropagatorGroup system) (pure ψ).expectation ↔
      ∃ E : ℝ, system.hamiltonian.1 ψ.1 = (E : ℂ) • ψ.1 := by
  refine ⟨fun h => ?_, fun ⟨E, hE⟩ => isStationary_pure_of_eigenvector system ψ E hE⟩
  have hc := (isStationary_expectation_iff_commute_hamiltonian system (pure ψ)).mp h
  refine ⟨diagonalExpectationValue system.hamiltonian.1 system.hamiltonian.2 ψ.1, ?_⟩
  rw [coe_diagonalExpectationValue_right]
  simpa only [mul_apply_eq_comp, pure, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere, one_pow, RCLike.ofReal_one, one_smul] using
    congrArg (fun A : H →L[ℂ] H => A ψ.1) hc.eq

end
end LinearResponse
end QuantumTheory
