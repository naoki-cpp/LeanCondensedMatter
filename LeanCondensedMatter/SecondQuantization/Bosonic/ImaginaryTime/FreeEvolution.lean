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

open scoped Classical in
/-- The occupation-diagonal coefficient of an evolved annihilator followed by a creator.
This is an algebraic coordinate evaluation, not a thermal expectation or operator trace. -/
theorem diagonalCoeff_evolve_annihilate_comp_create
    (ε : Mode → ℝ) (τ : ℝ) (i j : Mode) (n : Occupation Mode) :
    Common.matrixCoeff ((Common.interactionPicture (freeEigenvalue ε) (annihilate i) τ).comp
      (create j)) n n =
      if i = j then Complex.exp (-(τ : ℂ) * (ε i : ℂ)) * ((n i : ℂ) + 1) else 0 := by
  have he : Common.interactionPicture (freeEigenvalue ε) (annihilate i) τ =
      Complex.exp ((τ : ℂ) * ((-ε i : ℝ) : ℂ)) • annihilate i :=
    (exchangeAlgebra (Mode := Mode)).heisenbergEvolve_ladderOperator
      numberOperator_eq_diagonalOperator ε τ (.annihilation i)
  rw [he, Complex.ofReal_neg, mul_neg, neg_mul]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Common.matrixCoeff, LinearMap.comp_apply, LinearMap.smul_apply,
      annihilate_create_basisState_same, smul_smul]
    simp [basisState]
  · rw [ite_eq_right hij]
    -- Grade by occupation of j, not physical energy: ε i and ε j may coincide.
    let p : Mode → ℝ := fun k => if k = j then 1 else 0
    have hs := (exchangeAlgebra (Mode := Mode)).carriesShift_ladderOperator
      numberOperator_eq_diagonalOperator p
    exact (((hs (.annihilation i)).smul _).comp
      (hs (.creation j))).diagonal_eq_zero (by simp [p, hij]) n

end SecondQuantization.Bosonic
