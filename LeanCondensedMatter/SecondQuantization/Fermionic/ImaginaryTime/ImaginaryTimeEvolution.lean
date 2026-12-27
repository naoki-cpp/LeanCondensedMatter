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

open scoped Classical in
private theorem occupation_indicator {ι : Type*} (n : Occupation ι) (k : ι) :
    Common.OccupationBasis.occupation n k = if k ∈ n then 1 else 0 := rfl

variable {Mode : Type*} [LinearOrder Mode]

/-! ## Algebraic Heisenberg-type evolution of a general operator -/

/-- **The algebraic imaginary-time conjugation of an operator `A` under the free diagonal
evolution**: notation `A(τ) := e^{τH₀} A e^{-τH₀}` for the common basis-diagonal evolution at times `τ` and `-τ`.
It is well-defined for *any* algebraic linear map `A`, but this file does not construct analytic
operators or a completed Hilbert-space conjugation. -/
noncomputable def imaginaryTimeEvolve (ε : Mode → ℝ) (τ : ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Common.heisenbergEvolve (Common.diagonalEvolutionEquiv (fermionEnergy ε)) τ A

omit [LinearOrder Mode] in
@[simp]
theorem imaginaryTimeEvolve_zero (ε : Mode → ℝ)
    (A : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :
    imaginaryTimeEvolve ε 0 A = A :=
  Common.heisenbergEvolve_zero _ _

/-! ## Energy shifts of creation and annihilation -/

private theorem number_eq (k : Mode) :
    create k * annihilate k = Finsupp.diagonalOperator
      (fun n : Occupation Mode => (Common.OccupationBasis.occupation n k : ℂ)) := by
  rw [create_comp_annihilate_eq_numberOperator, numberOperator]
  congr 1
  funext n
  rw [occupation_indicator]
  by_cases h : k ∈ n <;> simp [h]

/-- Annihilation at mode `i` carries energy shift `-ε i`. -/
theorem carriesEnergyShift_annihilate (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (fermionEnergy ε) (annihilate i) (-ε i) := by
  exact (exchangeAlgebra (Mode := Mode)).carriesShift_annihilate number_eq ε i

/-- Creation at mode `i` carries energy shift `+ε i`. -/
theorem carriesEnergyShift_create (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (fermionEnergy ε) (create i) (ε i) := by
  exact (exchangeAlgebra (Mode := Mode)).carriesShift_create number_eq ε i

/-! ## Evolved creation and annihilation operators -/

/-- **The imaginary-time-evolved annihilation operator**: `c_i(τ) = e^{-τε_i} c_i`. -/
theorem imaginaryTimeEvolve_annihilate (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (annihilate i) = Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i := by
  simpa [imaginaryTimeEvolve, mul_neg, neg_mul] using
    Common.heisenbergEvolve_eq_smul_of_lie
      (fermionEnergy ε) (-ε i) τ (annihilate i)
      (Common.lie_diagonalOperator_of_carriesShift (carriesEnergyShift_annihilate ε i))

/-- **The imaginary-time-evolved creation operator**: `c_i†(τ) = e^{τε_i} c_i†`. -/
theorem imaginaryTimeEvolve_create (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (create i) = Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i :=
  Common.heisenbergEvolve_eq_smul_of_lie (fermionEnergy ε) (ε i) τ (create i)
    (Common.lie_diagonalOperator_of_carriesShift (carriesEnergyShift_create ε i))

end Fermionic
end SecondQuantization
