import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.FieldProduct
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.QuarticInteraction
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false

/-!
# Imaginary-time evolution under the free Hamiltonian

The free imaginary-time evolution is realized as a basis-diagonal algebraic operator for
`H₀ = freeHamiltonian ε`. The diagonal density-density interaction Hamiltonian is invariant under
this evolution; creation and annihilation acquire their canonical free-energy shifts.

This file defines the scalar action of free evolution directly on each basis vector:
`Complex.exp (τ * E(n)) • |n⟩`, where `E(n) := fermionEnergy ε n`. This is an algebraic,
basis-diagonal realization, not an analytic operator exponential: `FockSpace Mode` has
no topology or Hilbert completion in this development. The construction does not require an
operator-norm limit, but that is because no operator exponential is being constructed here. This
diagonal definition is specific to a *diagonal* Hamiltonian; it does not extend to a general
`H = H₀ + V` (that is exactly why the interaction picture and Dyson series are needed for anything
beyond the free theory).

Generic semigroup, inverse, zero-time laws for the diagonal and Heisenberg evolutions are owned
by `SecondQuantization.Common.ImaginaryTime.DiagonalEvolution`. Fixed energy-shift eigenoperator
laws are owned by `SecondQuantization.Common.ImaginaryTime.EnergyShift`.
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

/-- Annihilation at mode `i` carries free-energy shift `-ε i`. -/
theorem carriesEnergyShift_annihilate (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (fermionEnergy ε) (annihilate i) (-ε i) := by
  refine Finsupp.CarriesShift.of_single_smul
    (target := removeOccupation i)
    (coeff := fun n : Occupation Mode =>
      if i ∈ n then (fermionSign i n : ℂ) else 0)
    (annihilate_basisState_eq i) ?_
  intro n hn
  by_cases hi : i ∈ n
  · rw [fermionEnergy_removeOccupation_of_mem hi]
    ring
  · simp [hi] at hn

/-- Creation at mode `i` carries free-energy shift `+ε i`. -/
theorem carriesEnergyShift_create (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (fermionEnergy ε) (create i) (ε i) := by
  refine Finsupp.CarriesShift.of_single_smul
    (target := insertOccupation i)
    (coeff := fun n : Occupation Mode =>
      if i ∈ n then 0 else (fermionSign i n : ℂ))
    (create_basisState_eq i) ?_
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

/-- A uniform chemical-potential shift leaves the imaginary-time evolution of a
number-conserving quartic vertex unchanged. -/
theorem interactionPicture_quarticVertexOperator_sub_chemicalPotential
    (ε : Mode → ℝ) (μ τ : ℝ) (q : QuarticVertexLabel Mode) :
    Common.interactionPicture (fermionEnergy ε) (quarticVertexOperator q) τ =
      Common.interactionPicture (fermionEnergy (fun k => ε k - μ))
        (quarticVertexOperator q) τ := by
  have hevolve (η : Mode → ℝ) :
      Common.interactionPicture (fermionEnergy η) (quarticVertexOperator q) τ =
        Common.vertexTimeFactor η Common.quarticLocalLeg q τ • quarticVertexOperator q :=
    Common.heisenbergEvolve_fieldProduct (fermionEnergy η) η
      create annihilate Common.quarticLocalLeg q τ (imaginaryTimeEvolve_create η τ)
      (imaginaryTimeEvolve_annihilate η τ)
  have hshift :
      Common.FieldLabel.totalEnergyShift (fun k => ε k - μ) (Common.quarticLocalLeg q) =
        Common.FieldLabel.totalEnergyShift ε (Common.quarticLocalLeg q) := by
    simp [Common.FieldLabel.totalEnergyShift, Common.quarticLocalLeg,
      Common.NumberConservingVertexLabel.localLeg_two, Fin.sum_univ_succ]
    ring
  rw [hevolve ε, hevolve (fun k => ε k - μ)]
  simp only [Common.vertexTimeFactor, hshift]

end Fermionic
end SecondQuantization
