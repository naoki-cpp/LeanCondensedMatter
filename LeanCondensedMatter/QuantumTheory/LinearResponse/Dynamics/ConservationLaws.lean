import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Free
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Stationarity
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Eigenstate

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
theorem isStationary_toNormalizedFunctional_of_commute_hamiltonian
    (hρ : Commute system.hamiltonian.1 ρ.op) :
    IsStationary (freePropagatorGroup system) ρ.toNormalizedFunctional := by
  intro t A
  rw [ρ.toNormalizedFunctional_apply, ← expectation_evolveDensityOperator,
    evolveDensityOperator_eq_self_of_commute_hamiltonian system ρ hρ, ρ.toNormalizedFunctional_apply]

/-- Stationary expectations on all bounded operators fix the density operator itself. -/
theorem evolveDensityOperator_eq_self_of_isStationary (ρ : DensityOperator H)
    (h : IsStationary (freePropagatorGroup system) ρ.toNormalizedFunctional) (t : ℝ) :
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
    IsStationary (freePropagatorGroup system) (pure ψ).toNormalizedFunctional := by
  intro t A
  simp only [DensityOperator.toNormalizedFunctional_apply, DensityOperator.expectation_pure]
  rw [inner_heisenbergEvolution_of_eigenvectors system ψ.1 ψ.1 energy energy hψ hψ A t]
  simp

end
end LinearResponse
end QuantumTheory
