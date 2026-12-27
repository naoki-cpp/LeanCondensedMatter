import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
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

/-! ## Algebraic Heisenberg-type evolution of a general operator -/

/-- **The algebraic imaginary-time conjugation of an operator `A` under the free diagonal
evolution**: notation `A(τ) := e^{τH₀} A e^{-τH₀}` for the common basis-diagonal evolution at times `τ` and `-τ`.
It is well-defined for *any* algebraic linear map `A`, but this file does not construct analytic
operators or a completed Hilbert-space conjugation. -/
noncomputable def imaginaryTimeEvolve (ε : Mode → ℝ) (τ : ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.heisenbergEvolve (fermionEnergy ε) τ A

omit [LinearOrder Mode] in
@[simp]
theorem imaginaryTimeEvolve_zero (ε : Mode → ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    imaginaryTimeEvolve ε 0 A = A :=
  Common.heisenbergEvolve_zero _ _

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

/-- The free Hamiltonian commutator with the creation operator. -/
theorem lie_freeHamiltonian_create (ε : Mode → ℝ) (i : Mode) :
    ⁅freeHamiltonian ε, create i⁆ = ((ε i : ℝ) : ℂ) • create i :=
  (Finsupp.carriesShift_iff_lie_diagonalOperator
    (fun n => (fermionEnergy ε n : ℂ)) (create i) _).mp
    ((carriesEnergyShift_create ε i).map Complex.ofRealHom.toAddMonoidHom)

/-- The free Hamiltonian commutator with the annihilation operator. -/
theorem lie_freeHamiltonian_annihilate (ε : Mode → ℝ) (i : Mode) :
    ⁅freeHamiltonian ε, annihilate i⁆ = ((-ε i : ℝ) : ℂ) • annihilate i :=
  (Finsupp.carriesShift_iff_lie_diagonalOperator
    (fun n => (fermionEnergy ε n : ℂ)) (annihilate i) _).mp
    ((carriesEnergyShift_annihilate ε i).map Complex.ofRealHom.toAddMonoidHom)

/-- **The imaginary-time-evolved annihilation operator**: `c_i(τ) = e^{-τε_i} c_i`. -/
theorem imaginaryTimeEvolve_annihilate (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (annihilate i) = Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i := by
  change Common.heisenbergEvolve (fermionEnergy ε) τ (annihilate i) = _
  simpa [mul_neg, neg_mul] using
    Common.heisenbergEvolve_eq_smul_of_lie
      (fermionEnergy ε) (-ε i) τ (annihilate i) (lie_freeHamiltonian_annihilate ε i)

/-- **The imaginary-time-evolved creation operator**: `c_i†(τ) = e^{τε_i} c_i†`. -/
theorem imaginaryTimeEvolve_create (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (create i) = Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i := by
  change Common.heisenbergEvolve (fermionEnergy ε) τ (create i) = _
  simpa using
    Common.heisenbergEvolve_eq_smul_of_lie
      (fermionEnergy ε) (ε i) τ (create i) (lie_freeHamiltonian_create ε i)

end Fermionic
end SecondQuantization
