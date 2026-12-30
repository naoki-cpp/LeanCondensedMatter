import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.Dynamics.Stationarity
import LeanCondensedMatter.QuantumTheory.Dynamics.Eigenstate
import Mathlib.Analysis.Normed.Algebra.Exponential

set_option linter.style.header false

/-!
# Conservation laws for bounded free quantum dynamics

For bounded free dynamics, the same trace pairing gives two conservation laws:
an operator commuting with the Hamiltonian has constant expectation in every state;
a density commuting with it gives stationary expectations even for nonconserved operators.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H) (ρ : DensityOperator H)

/-- Any bounded operator commuting with the Hamiltonian also commutes with the free propagator. -/
theorem commute_freePropagator_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    Commute (freePropagator system t) A := by
  rw [freePropagator_eq_exp, schrodingerGenerator]
  exact ((hA.smul_left _).smul_left _).exp_left

/-- A bounded operator commuting with the Hamiltonian is fixed by Heisenberg evolution. -/
theorem heisenbergEvolution_eq_self_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    heisenbergEvolution (freePropagatorGroup system) t A = A := by
  rw [Unitary.conjStarAlgAut_star_apply]
  exact (commute_unitary_iff_star_left_conjugate
    ((freePropagatorGroup system) (Multiplicative.ofAdd t)).property).mp
      (commute_freePropagator_of_commute_hamiltonian system A hA t)

open NormedSpace in
/-- Adding a conserved term to the Hamiltonian leaves the Heisenberg orbit of
each operator commuting with that term unchanged. -/
theorem heisenbergEvolution_eq_of_commutingShift
    (shifted unshifted : BoundedFreeSystem H)
    (hbar : shifted.hbar = unshifted.hbar) (C A : H →L[ℂ] H)
    (hH : shifted.hamiltonian.1 = unshifted.hamiltonian.1 + C)
    (hCH : Commute C unshifted.hamiltonian.1) (hCA : Commute C A) (t : ℝ) :
    heisenbergEvolution (freePropagatorGroup shifted) t A =
      heisenbergEvolution (freePropagatorGroup unshifted) t A := by
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let c := (t : ℂ) * (-(Complex.I / (unshifted.hbar : ℂ)))
  let B := c • unshifted.hamiltonian.1
  let D := c • C
  have hBD : Commute B D := (hCH.symm.smul_left c).smul_right c
  have hAD : Commute A D := hCA.symm.smul_right c
  simp only [heisenbergEvolution_freePropagatorGroup_apply, freePropagator_eq_exp,
    Complex.ofReal_neg, neg_smul]
  simp only [schrodingerGenerator, hbar, hH, smul_smul, smul_add]
  change exp (-(B + D)) * A * exp (B + D) = exp (-B) * A * exp B
  rw [neg_add, exp_add_of_commute hBD.neg_left.neg_right, add_comm B D,
    exp_add_of_commute hBD.symm]
  calc
    _ = exp (-B) * (exp (-D) * A * exp D) * exp B := by simp only [mul_assoc]
    _ = _ := by rw [SemiconjBy.exp_neg_mul_mul_exp_eq_self hAD]

/-- An observable commuting with the Hamiltonian is fixed as a bundled Heisenberg observable. -/
theorem heisenbergObservable_eq_self_of_commute_hamiltonian
    (A : Observable H) (hA : Commute system.hamiltonian.1 A.1) (t : ℝ) :
    heisenbergObservable system A t = A :=
  Subtype.ext (heisenbergEvolution_eq_self_of_commute_hamiltonian system A.1 hA t)

private theorem expectation_evolveDensityOperator (A : H →L[ℂ] H) (t : ℝ) :
    (evolveDensityOperator system ρ t).expectation A =
      ρ.expectation (heisenbergEvolution (freePropagatorGroup system) t A) := by
  rw [evolveDensityOperator, DensityOperator.expectation_unitaryConjugate,
    Unitary.conjStarAlgAut_star_apply]

/-- Complex density-state expectations of bounded operators commuting with the Hamiltonian are
conserved. -/
theorem expectation_evolveDensityOperator_eq_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    (evolveDensityOperator system ρ t).expectation A = ρ.expectation A := by
  rw [expectation_evolveDensityOperator,
    heisenbergEvolution_eq_self_of_commute_hamiltonian system A hA t]

/-- The Hamiltonian expectation is conserved in every density state. -/
theorem expectation_hamiltonian_evolveDensityOperator (t : ℝ) :
    (evolveDensityOperator system ρ t).expectation system.hamiltonian.1 =
      ρ.expectation system.hamiltonian.1 :=
  expectation_evolveDensityOperator_eq_of_commute_hamiltonian system ρ
    system.hamiltonian.1 (Commute.refl system.hamiltonian.1) t

/-- A bounded operator commuting with the Hamiltonian is unchanged by Schrödinger-picture unitary
conjugation. -/
theorem adjointConjugate_freePropagator_eq_self_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    adjointConjugate (freePropagator system t) A = A := by
  simpa only [adjointConjugate, heisenbergEvolution_freePropagatorGroup_apply,
    star_freePropagator, neg_neg] using
    heisenbergEvolution_eq_self_of_commute_hamiltonian system A hA (-t)

/-- A density operator commuting with the Hamiltonian is stationary under Schrödinger evolution. -/
theorem evolveDensityOperator_eq_self_of_commute_hamiltonian
    (hρ : Commute system.hamiltonian.1 ρ.op) (t : ℝ) :
    evolveDensityOperator system ρ t = ρ :=
  DensityOperator.ext
    (adjointConjugate_freePropagator_eq_self_of_commute_hamiltonian system ρ.op hρ t)

/-- A density commuting with the Hamiltonian gives a stationary normalized expectation. -/
theorem isStationary_expectation_of_commute_hamiltonian
    (hρ : Commute system.hamiltonian.1 ρ.op) :
    IsStationary (freePropagatorGroup system) ρ.expectation := by
  intro t A
  rw [← expectation_evolveDensityOperator,
    evolveDensityOperator_eq_self_of_commute_hamiltonian system ρ hρ]

/-- Stationary expectations on all bounded operators fix the density operator itself. -/
theorem evolveDensityOperator_eq_self_of_isStationary (ρ : DensityOperator H)
    (h : IsStationary (freePropagatorGroup system) ρ.expectation) (t : ℝ) :
    evolveDensityOperator system ρ t = ρ := by
  apply DensityOperator.ext
  apply (evolveDensityOperator system ρ t).isTraceClass.eq_of_tracePairing_eq ρ.isTraceClass
  intro A
  exact (expectation_evolveDensityOperator system ρ A t).trans (h t A)

/-- A normalized real-energy eigenvector supplies a stationary physical
rank-one density expectation, including on non-self-adjoint operators. -/
theorem isStationary_pure_of_eigenvector
    (ψ : ↥(Metric.sphere (0 : H) 1)) (energy : ℝ)
    (hψ : system.hamiltonian.1 ψ.1 = (energy : ℂ) • ψ.1) :
    IsStationary (freePropagatorGroup system) (pure ψ).expectation := by
  intro t A
  simp only [DensityOperator.expectation_pure]
  rw [inner_heisenbergEvolution_of_eigenvectors system ψ.1 ψ.1 energy energy hψ hψ A t]
  simp

end
end LinearResponse
end QuantumTheory
