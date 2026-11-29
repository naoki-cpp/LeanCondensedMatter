import LeanCondensedMatter.QuantumTheory.LinearResponse.Expectation.Density
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.PictureEquivalence
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Stationarity
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Eigenstate

set_option linter.style.header false

/-!
# Conservation laws for bounded free quantum dynamics

For the bounded free system `U₀(t) = exp (-(i t / ℏ) H₀)`, every bounded operator commuting with
`H₀` is fixed by Heisenberg evolution. Schrödinger–Heisenberg picture equivalence then gives the
corresponding pure- and density-state expectation conservation laws without integrating the
equations of motion.

A density operator commuting with the Hamiltonian is also stationary under Schrödinger evolution
and supplies a stationary normalized expectation for the existing linear-response API.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (system : BoundedFreeSystem H)

/-- Any bounded operator commuting with the Hamiltonian also commutes with the free propagator. -/
theorem commute_freePropagator_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    Commute (freePropagator system t) A := by
  have hgenerator : Commute (schrodingerGenerator system) A := by
    simpa [schrodingerGenerator] using
      hA.smul_left (-(Complex.I / (system.hbar : ℂ)))
  simpa [freePropagator_eq_exp] using (hgenerator.smul_left (t : ℂ)).exp_left

/-- A bounded operator commuting with the Hamiltonian is fixed by Heisenberg evolution. -/
theorem heisenbergEvolution_eq_self_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    heisenbergEvolution (freePropagatorGroup system) t A = A := by
  have hU := commute_freePropagator_of_commute_hamiltonian system A hA t
  calc
    heisenbergEvolution (freePropagatorGroup system) t A =
        freePropagator system (-t) * A * freePropagator system t :=
      heisenbergEvolution_freePropagatorGroup_apply system t A
    _ = freePropagator system (-t) * (A * freePropagator system t) :=
      mul_assoc _ _ _
    _ = freePropagator system (-t) * (freePropagator system t * A) := by
      rw [← hU.eq]
    _ = (freePropagator system (-t) * freePropagator system t) * A :=
      (mul_assoc _ _ _).symm
    _ = A := by rw [← star_freePropagator system t, star_mul_freePropagator, one_mul]

/-- An observable commuting with the Hamiltonian is fixed as a bundled Heisenberg observable. -/
theorem heisenbergObservable_eq_self_of_commute_hamiltonian
    (A : Observable H) (hA : Commute system.hamiltonian.1 A.1) (t : ℝ) :
    heisenbergObservable system A t = A :=
  Subtype.ext (heisenbergEvolution_eq_self_of_commute_hamiltonian system A.1 hA t)

/-- Complex pure-state expectations of observables commuting with the Hamiltonian are conserved. -/
theorem expValue_evolveState_eq_of_commute_hamiltonian
    (A : Observable H) (hA : Commute system.hamiltonian.1 A.1)
    (ψ : StateVector H) (t : ℝ) :
    inner ℂ (evolveState system ψ t).1 (A.1 (evolveState system ψ t).1) =
      inner ℂ ψ.1 (A.1 ψ.1) := by
  rw [expValue_evolveState_eq_heisenberg system,
    heisenbergObservable_eq_self_of_commute_hamiltonian system A hA t]

/-- Real pure-state expectations of observables commuting with the Hamiltonian are conserved. -/
theorem observableExpValue_evolveState_eq_of_commute_hamiltonian
    (A : Observable H) (hA : Commute system.hamiltonian.1 A.1)
    (ψ : StateVector H) (t : ℝ) :
    observableExpValue A (evolveState system ψ t) = observableExpValue A ψ := by
  rw [observableExpValue_evolveState_eq_heisenberg system,
    heisenbergObservable_eq_self_of_commute_hamiltonian system A hA t]

/-- Complex density-state expectations of bounded operators commuting with the Hamiltonian are
conserved. -/
theorem expectation_evolveDensityOperator_eq_of_commute_hamiltonian
    (ρ : DensityOperator H) (A : H →L[ℂ] H)
    (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    (evolveDensityOperator system ρ t).expectation A = ρ.expectation A := by
  rw [expectation_evolveDensityOperator_eq_heisenberg system,
    heisenbergEvolution_eq_self_of_commute_hamiltonian system A hA t]

/-- Real density-state expectations of observables commuting with the Hamiltonian are conserved. -/
theorem observableExpectation_evolveDensityOperator_eq_of_commute_hamiltonian
    (ρ : DensityOperator H) (A : Observable H)
    (hA : Commute system.hamiltonian.1 A.1) (t : ℝ) :
    (evolveDensityOperator system ρ t).observableExpectation A =
      ρ.observableExpectation A := by
  rw [observableExpectation_evolveDensityOperator_eq_heisenberg system,
    heisenbergObservable_eq_self_of_commute_hamiltonian system A hA t]

/-- The Hamiltonian expectation is conserved in every pure state. -/
theorem expValue_hamiltonian_evolveState (ψ : StateVector H) (t : ℝ) :
    inner ℂ (evolveState system ψ t).1 (system.hamiltonian.1 (evolveState system ψ t).1) =
      inner ℂ ψ.1 (system.hamiltonian.1 ψ.1) :=
  expValue_evolveState_eq_of_commute_hamiltonian system
    system.hamiltonian (Commute.refl system.hamiltonian.1) ψ t

/-- The lossless real Hamiltonian expectation is conserved in every pure state. -/
theorem observableExpValue_hamiltonian_evolveState (ψ : StateVector H) (t : ℝ) :
    observableExpValue system.hamiltonian (evolveState system ψ t) =
      observableExpValue system.hamiltonian ψ :=
  observableExpValue_evolveState_eq_of_commute_hamiltonian system
    system.hamiltonian (Commute.refl system.hamiltonian.1) ψ t

/-- The Hamiltonian expectation is conserved in every density state. -/
theorem expectation_hamiltonian_evolveDensityOperator
    (ρ : DensityOperator H) (t : ℝ) :
    (evolveDensityOperator system ρ t).expectation system.hamiltonian.1 =
      ρ.expectation system.hamiltonian.1 :=
  expectation_evolveDensityOperator_eq_of_commute_hamiltonian system ρ
    system.hamiltonian.1 (Commute.refl system.hamiltonian.1) t

/-- The lossless real Hamiltonian expectation is conserved in every density state. -/
theorem observableExpectation_hamiltonian_evolveDensityOperator
    (ρ : DensityOperator H) (t : ℝ) :
    (evolveDensityOperator system ρ t).observableExpectation system.hamiltonian =
      ρ.observableExpectation system.hamiltonian :=
  observableExpectation_evolveDensityOperator_eq_of_commute_hamiltonian system ρ
    system.hamiltonian (Commute.refl system.hamiltonian.1) t

/-- A bounded operator commuting with the Hamiltonian is unchanged by Schrödinger-picture unitary
conjugation. -/
theorem adjointConjugate_freePropagator_eq_self_of_commute_hamiltonian
    (A : H →L[ℂ] H) (hA : Commute system.hamiltonian.1 A) (t : ℝ) :
    adjointConjugate (freePropagator system t) A = A := by
  simpa [adjointConjugate, heisenbergEvolution_freePropagatorGroup_apply, star_freePropagator] using
    heisenbergEvolution_eq_self_of_commute_hamiltonian system A hA (-t)

/-- A density operator commuting with the Hamiltonian is stationary under Schrödinger evolution. -/
theorem evolveDensityOperator_eq_self_of_commute_hamiltonian
    (ρ : DensityOperator H) (hρ : Commute system.hamiltonian.1 ρ.op) (t : ℝ) :
    evolveDensityOperator system ρ t = ρ :=
  DensityOperator.ext
    (adjointConjugate_freePropagator_eq_self_of_commute_hamiltonian system ρ.op hρ t)

/-- A density operator commuting with the Hamiltonian defines a stationary normalized expectation
for the existing linear-response API. -/
theorem isStationary_toNormalizedExpectation_of_commute_hamiltonian
    (ρ : DensityOperator H) (hρ : Commute system.hamiltonian.1 ρ.op) :
    IsStationary (freePropagatorGroup system) ρ.toNormalizedExpectation := by
  intro t A
  rw [DensityOperator.toNormalizedExpectation_apply,
    DensityOperator.toNormalizedExpectation_apply]
  rw [← expectation_evolveDensityOperator_eq_heisenberg system ρ A t]
  rw [evolveDensityOperator_eq_self_of_commute_hamiltonian system ρ hρ t]

/-- A normalized real-energy eigenvector supplies a stationary physical
rank-one density expectation, including on non-self-adjoint operators. -/
theorem isStationary_pure_of_eigenvector
    (ψ : StateVector H) (energy : ℝ)
    (hψ : system.hamiltonian.1 ψ.1 = (energy : ℂ) • ψ.1) :
    IsStationary (freePropagatorGroup system) (pure ψ).toNormalizedExpectation := by
  intro t A
  simp only [DensityOperator.toNormalizedExpectation_apply, DensityOperator.expectation_pure]
  rw [inner_heisenbergEvolution_of_eigenvectors system ψ.1 ψ.1 energy energy hψ hψ A t]
  simp

end
end LinearResponse
end QuantumTheory
