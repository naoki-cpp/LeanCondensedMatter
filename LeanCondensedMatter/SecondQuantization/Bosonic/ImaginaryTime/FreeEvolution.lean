import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.FreeHamiltonian
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false

/-!
# Free bosonic imaginary-time evolution

Conjugating a creator or annihilator gives opposite energy exponents
(Fröhlich et al., arXiv:1605.07095, (2.12)–(2.13), with mode energy λₖ/τ).
These are algebraic maps, not bounded exponentials on Hilbert space.
-/

namespace SecondQuantization.Bosonic

variable {Mode : Type*}

/-- Conjugation by the free diagonal evolution. -/
noncomputable def imaginaryTimeEvolve (ε : Mode → ℝ) (τ : ℝ)
    (A : FockSpace Mode →ₗ[ℂ] FockSpace Mode) :
    FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  Common.heisenbergEvolve (freeEigenvalue ε) τ A

/-! ## Energy shifts of creation and annihilation -/

/-- Annihilation at mode `i` carries energy shift `-ε i`. -/
theorem carriesEnergyShift_annihilate (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (freeEigenvalue ε) (annihilate i) (-ε i) := by
  refine Finsupp.CarriesShift.of_single_smul (annihilate_basisState_eq i) ?_
  intro n hn
  have hi : n i ≠ 0 := fun h => hn (by simp [h])
  rw [freeEigenvalue_removeOccupation_of_pos hi, sub_eq_add_neg]

/-- Creation at mode `i` carries energy shift `+ε i`. -/
theorem carriesEnergyShift_create (ε : Mode → ℝ) (i : Mode) :
    Finsupp.CarriesShift (freeEigenvalue ε) (create i) (ε i) := by
  exact Finsupp.CarriesShift.of_single_smul (create_basisState_eq i) fun n _ =>
    freeEigenvalue_createOccupation ε i n

/-- The free Hamiltonian commutator with the creation operator. -/
theorem lie_freeHamiltonian_create (ε : Mode → ℝ) (i : Mode) :
    ⁅freeHamiltonian ε, create i⁆ = ((ε i : ℝ) : ℂ) • create i :=
  (Finsupp.carriesShift_iff_lie_diagonalOperator
    (fun n => (freeEigenvalue ε n : ℂ)) (create i) _).mp
    ((carriesEnergyShift_create ε i).map Complex.ofRealHom.toAddMonoidHom)

/-- The free Hamiltonian commutator with the annihilation operator. -/
theorem lie_freeHamiltonian_annihilate (ε : Mode → ℝ) (i : Mode) :
    ⁅freeHamiltonian ε, annihilate i⁆ = ((-ε i : ℝ) : ℂ) • annihilate i :=
  (Finsupp.carriesShift_iff_lie_diagonalOperator
    (fun n => (freeEigenvalue ε n : ℂ)) (annihilate i) _).mp
    ((carriesEnergyShift_annihilate ε i).map Complex.ofRealHom.toAddMonoidHom)

/-- The annihilation operator evolves with energy shift `-ε i`. -/
theorem imaginaryTimeEvolve_annihilate (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (annihilate i) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) • annihilate i := by
  simpa [imaginaryTimeEvolve, mul_neg, neg_mul] using
    Common.heisenbergEvolve_eq_smul_of_lie
      (freeEigenvalue ε) (-ε i) τ (annihilate i) (lie_freeHamiltonian_annihilate ε i)

/-- The creation operator evolves with energy shift `ε i`. -/
theorem imaginaryTimeEvolve_create (ε : Mode → ℝ) (τ : ℝ) (i : Mode) :
    imaginaryTimeEvolve ε τ (create i) =
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) • create i :=
  Common.heisenbergEvolve_eq_smul_of_lie
    (freeEigenvalue ε) (ε i) τ (create i) (lie_freeHamiltonian_create ε i)

open scoped Classical in
/-- The occupation-diagonal coefficient of an evolved annihilator followed by a creator.
This is an algebraic coordinate evaluation, not a thermal expectation or operator trace. -/
theorem diagonalCoeff_evolve_annihilate_comp_create
    (ε : Mode → ℝ) (τ : ℝ) (i j : Mode) (n : Occupation Mode) :
    Common.matrixCoeff ((imaginaryTimeEvolve ε τ (annihilate i)).comp (create j)) n n =
      if i = j then Complex.exp (-(τ : ℂ) * (ε i : ℂ)) * ((n i : ℂ) + 1) else 0 := by
  rw [imaginaryTimeEvolve_annihilate]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Common.matrixCoeff, LinearMap.comp_apply, LinearMap.smul_apply,
      annihilate_create_basisState_same, smul_smul]
    simp [basisState]
  · rw [ite_eq_right hij]
    -- Grade by occupation of j, not physical energy: ε i and ε j may coincide.
    let p : Mode → ℝ := fun k => if k = j then 1 else 0
    exact (((carriesEnergyShift_annihilate p i).smul _).comp
      (carriesEnergyShift_create p j)).diagonal_eq_zero (by simp [p, hij]) n

end SecondQuantization.Bosonic
