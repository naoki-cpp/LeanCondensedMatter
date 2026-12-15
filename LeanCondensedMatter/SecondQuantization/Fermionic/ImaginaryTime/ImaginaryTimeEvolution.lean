import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false

/-!
# Imaginary-time evolution under the free Hamiltonian

On `OccupationFock Mode`, the diagonal free Hamiltonian gives each basis vector
the factor `exp(τ E(n))`, with `E(n) = fermionEnergy ε n`. Creation and annihilation
carry shifts `+εᵢ` and `-εᵢ` respectively. This construction is algebraic; it does
not assert a bounded operator exponential on completed Fock space.

The algebraic evolution and energy-shift laws are defined in
`SecondQuantization.Common.ImaginaryTime.DiagonalEvolution`.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*} [LinearOrder Mode]

/-- **The imaginary-time evolution operator `e^{τH₀}` for the free Hamiltonian**: the algebraic,
basis-diagonal realization from `Common.diagonalEvolution`, specialized to `fermionEnergy`. -/
noncomputable def imaginaryTimeEvolveFree (ε : Mode → ℝ) (τ : ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.diagonalEvolution (fermionEnergy ε) τ

/-! ## Algebraic Heisenberg-type evolution of a general operator -/

/-- **The algebraic imaginary-time conjugation of an operator `A` under the free diagonal
evolution**: notation `A(τ) := e^{τH₀} A e^{-τH₀}` for the two basis-diagonal realizations above.
It is well-defined for *any* algebraic linear map `A`, but this file does not construct analytic
operators or a completed Hilbert-space conjugation. -/
noncomputable def imaginaryTimeEvolve (ε : Mode → ℝ) (τ : ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.heisenbergEvolve (fermionEnergy ε) τ A

/-! ## Energy shifts of creation and annihilation -/

/-- Annihilation at mode `i` carries energy shift `-ε i`. -/
theorem carriesEnergyShift_annihilate (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (fermionEnergy ε) (annihilate i) (-ε i) := by
  refine Finsupp.CarriesShift.of_single_smul (annihilate_basisState_eq i) ?_
  intro n hn
  by_cases hi : i ∈ n
  · rw [fermionEnergy_removeOccupation_of_mem hi, sub_eq_add_neg]
  · simp [hi] at hn

/-- Creation at mode `i` carries energy shift `+ε i`. -/
theorem carriesEnergyShift_create (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (fermionEnergy ε) (create i) (ε i) := by
  refine Finsupp.CarriesShift.of_single_smul (create_basisState_eq i) ?_
  intro n hn
  by_cases hi : i ∈ n
  · simp [hi] at hn
  · exact fermionEnergy_insertOccupation_of_not_mem hi

/-! ## Evolved creation and annihilation operators -/

/-- **The imaginary-time-evolved annihilation operator**: `c_i(τ) = e^{-τε_i} c_i`. -/
theorem imaginaryTimeEvolve_annihilate (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (annihilate i) = Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i := by
  change Common.heisenbergEvolve (fermionEnergy ε) τ (annihilate i) = _
  simpa [mul_neg, neg_mul] using
    Common.heisenbergEvolve_eq_smul_of_carriesShift
      (fermionEnergy ε) (-ε i) τ (annihilate i) (carriesEnergyShift_annihilate ε i)

/-- **The imaginary-time-evolved creation operator**: `c_i†(τ) = e^{τε_i} c_i†`. -/
theorem imaginaryTimeEvolve_create (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (create i) = Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i := by
  change Common.heisenbergEvolve (fermionEnergy ε) τ (create i) = _
  simpa using
    Common.heisenbergEvolve_eq_smul_of_carriesShift
      (fermionEnergy ε) (ε i) τ (create i) (carriesEnergyShift_create ε i)

end Fermionic
end SecondQuantization
