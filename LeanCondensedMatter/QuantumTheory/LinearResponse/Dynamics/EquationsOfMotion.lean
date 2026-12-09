import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.ConservationLaws
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)

/-- The bounded free propagator is norm differentiable, with derivative generated on the left by
`-(i/ℏ) H₀`. -/
theorem hasDerivAt_freePropagator (t : ℝ) :
    HasDerivAt (freePropagator system)
      (schrodingerGenerator system * freePropagator system t) t := by
  have h := hasDerivAt_exp_smul_const' (schrodingerGenerator system) t
  rw [hasDerivAt_iff_tendsto]
  rw [hasDerivAt_iff_tendsto] at h
  simpa only [freePropagator_eq_exp, Complex.coe_smul] using h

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

/-- Explicit bounded Heisenberg equation
`dA_H/dt = (i/ℏ) [H₀, A_H]`. -/
theorem heisenbergEquation (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun t => heisenbergEvolution (freePropagatorGroup system) t A)
      ((Complex.I / (system.hbar : ℂ)) •
        ⁅system.hamiltonian.1, heisenbergEvolution (freePropagatorGroup system) t A⁆) t := by
  have h := hasDerivAt_exp_conjugate (-schrodingerGenerator system) A t
  have hfun (s : ℝ) :
      NormedSpace.exp (s • (-schrodingerGenerator system)) * A *
          NormedSpace.exp (-(s • (-schrodingerGenerator system))) =
        heisenbergEvolution (freePropagatorGroup system) s A := by
    simp only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp, Complex.coe_smul,
      smul_neg, neg_smul, neg_neg]
  have hderiv :
      (-schrodingerGenerator system) * heisenbergEvolution (freePropagatorGroup system) t A -
          heisenbergEvolution (freePropagatorGroup system) t A * (-schrodingerGenerator system) =
        (Complex.I / (system.hbar : ℂ)) •
          ⁅system.hamiltonian.1, heisenbergEvolution (freePropagatorGroup system) t A⁆ := by
    rw [LieRing.of_associative_ring_bracket, schrodingerGenerator]
    simp only [neg_smul, neg_neg, mul_smul_comm, smul_mul_assoc]
    module
  rw [hasDerivAt_iff_tendsto] at h ⊢
  simpa only [hfun, hderiv] using h

/-- The bounded Heisenberg derivative is the evolution of the initial
commutator with the same Hamiltonian. -/
theorem heisenbergEquation_initial (A : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => heisenbergEvolution (freePropagatorGroup system) s A)
      (heisenbergEvolution (freePropagatorGroup system) t
        ((Complex.I / (system.hbar : ℂ)) • ⁅system.hamiltonian.1, A⁆)) t := by
  have hH := heisenbergEvolution_eq_self_of_commute_hamiltonian system
    system.hamiltonian.1 (Commute.refl system.hamiltonian.1) t
  simpa only [map_smul, LieRing.of_associative_ring_bracket, map_sub, map_mul, hH] using
    (heisenbergEquation system A t)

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
  let E := heisenbergEvolution (freePropagatorGroup system)
  have hevol (s : ℝ) (Y : H →L[ℂ] H) :
      E s Y = NormedSpace.exp (s • (-a)) * Y * NormedSpace.exp (s • a) := by
    simp only [E, heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
      a, Complex.coe_smul, neg_smul, smul_neg]
  have hd (s : ℝ) : HasDerivAt (fun u => E u (X u)) 0 s := by
    have hx : HasDerivAt X (a * X s - X s * a + 0) s := by
      convert hX s using 1
      simp only [add_zero, a, schrodingerGenerator, LieRing.of_associative_ring_bracket,
        smul_mul_assoc, mul_smul_comm, smul_sub]
    have h := hasDerivAt_exp_conjugate_of_forced_commutator a X 0 s hx
    simp only [mul_zero, zero_mul] at h
    simpa only [hevol] using h
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0
  change E t (X t) = E 0 (X 0) at hconst
  have he := congrArg (E (-t)) hconst
  simpa only [E, heisenbergEvolution_heisenbergEvolution, add_neg_cancel,
    zero_add, heisenbergEvolution_zero] using he

/-- Explicit bounded von Neumann equation
`dρ/dt = -(i/ℏ) [H₀, ρ]`. -/
theorem vonNeumannEquation (ρ : DensityOperator H) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (evolveDensityOperator system ρ s).op)
      ((-(Complex.I / (system.hbar : ℂ))) •
        ⁅system.hamiltonian.1, (evolveDensityOperator system ρ t).op⁆) t := by
  have h := (heisenbergEquation system ρ.op (-t)).scomp t (hasDerivAt_neg t)
  have hevolved (s : ℝ) :
      heisenbergEvolution (freePropagatorGroup system) (-s) ρ.op = (evolveDensityOperator system ρ s).op := by
    simp only [evolveDensityOperator_op, adjointConjugate,
      heisenbergEvolution_freePropagatorGroup_apply, star_freePropagator, neg_neg]
  rw [show ((fun t => heisenbergEvolution (freePropagatorGroup system) t ρ.op) ∘ Neg.neg) =
      fun s : ℝ => (evolveDensityOperator system ρ s).op by
        funext s
        exact hevolved s] at h
  rw [hevolved t] at h
  simpa [LieRing.of_associative_ring_bracket] using h

end
end LinearResponse
end QuantumTheory
