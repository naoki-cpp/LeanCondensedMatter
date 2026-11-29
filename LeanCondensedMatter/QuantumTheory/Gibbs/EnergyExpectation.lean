import LeanCondensedMatter.QuantumTheory.POVM.Spectral

/-!
# Energy expectation values

In finite dimension, energy expectation is the mean of the Hamiltonian's sharp measurement.
The analytic trace formula is a representation theorem. Countable pure-point energy series and
dimension-independent bounded-operator trace functionals remain available separately.
-/

namespace QuantumTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [FiniteDimensional ℂ H]

/-- The mean of the Hamiltonian's spectral measurement outcomes. -/
noncomputable def energyExpValue (ρ : DensityOperator H) (Hop : Observable H) : ℝ :=
  Hop.measurementExpectation ρ

/-- The physical energy mean is represented by the real trace expectation. -/
theorem energyExpValue_eq_observableExpectation (ρ : DensityOperator H) (Hop : Observable H) :
    energyExpValue ρ Hop = ρ.observableExpectation Hop :=
  Hop.measurementExpectation_eq_observableExpectation ρ

end QuantumTheory
