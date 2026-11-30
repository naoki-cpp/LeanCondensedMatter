import LeanCondensedMatter.Analysis.Inequalities.Gibbs
import LeanCondensedMatter.QuantumTheory.Gibbs.FreeEnergy
import LeanCondensedMatter.Analysis.Inequalities.PeierlsBogoliubov

/-!
# Equality components of the Gibbs variational bound

The equality case of the Gibbs–Klein free-energy bound determines the diagonal Gibbs weights,
saturation of the Gibbs trace, and equality in the Peierls–Bogoliubov inequality. Scalar and
summable-family equality conditions are supplied by `Analysis.Inequalities.Gibbs`.
-/

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For nonzero inverse temperature, equality in the Helmholtz bound forces the three equality
components needed for uniqueness: the Gibbs diagonal sum saturates the trace, every density
eigenvalue equals the normalized Gibbs diagonal weight, and every Peierls–Bogoliubov bound is
saturated. -/
theorem helmholtzFreeEnergy_eq_components [Nontrivial H] [FiniteDimensional ℂ H]
    (ρ : DensityOperator H) (hamiltonian : Observable H) (β : ℝ) (hβ : β ≠ 0)
    (hfree : hamiltonian.measurementExpectation ρ -
        (1 / β) * (vonNeumannEntropy ρ).toReal =
      -(1 / β) * Real.log (spectralTrace (gibbsOp hamiltonian β))) :
    (∑' a : EigenvectorIndex ρ.op,
        diagonalExpectationValue (gibbsOp hamiltonian β)
          (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
          (eigenvectorFamily ρ.spectralTraceClass.compact a)) =
        spectralTrace (gibbsOp hamiltonian β) ∧
      (∀ a : EigenvectorIndex ρ.op,
        a.1.1 =
          diagonalExpectationValue (gibbsOp hamiltonian β)
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
            (eigenvectorFamily ρ.spectralTraceClass.compact a) /
              spectralTrace (gibbsOp hamiltonian β)) ∧
      (∀ a : EigenvectorIndex ρ.op,
        Real.exp (-β * diagonalExpectationValue hamiltonian.1 hamiltonian.2
          (eigenvectorFamily ρ.spectralTraceClass.compact a)) =
          diagonalExpectationValue (gibbsOp hamiltonian β)
            (gibbsOp_isPositive hamiltonian β).isSelfAdjoint
            (eigenvectorFamily ρ.spectralTraceClass.compact a)) := by
  apply (vonNeumannEntropy_le_gibbs_and_eq_components ρ hamiltonian β).2.2
  field_simp [hβ] at hfree
  linarith

end QuantumTheory
