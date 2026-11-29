import LeanCondensedMatter.QuantumTheory.POVM.ScalarSpectral

/-!
# Energy expectation values

Energy expectation is the mean of the Hamiltonian's scalar spectral measure on its compact
real spectrum. The analytic trace formula is a representation theorem in every Hilbert space.
-/

namespace QuantumTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The mean of the Hamiltonian's scalar spectral distribution. -/
noncomputable def energyExpValue (ρ : DensityOperator H) (Hop : Observable H) : ℝ :=
  Hop.measurementExpectation ρ

/-- The physical energy mean is represented by the real trace expectation. -/
theorem energyExpValue_eq_observableExpectation (ρ : DensityOperator H) (Hop : Observable H) :
    energyExpValue ρ Hop = ρ.observableExpectation Hop :=
  Hop.measurementExpectation_eq_observableExpectation ρ

end QuantumTheory
