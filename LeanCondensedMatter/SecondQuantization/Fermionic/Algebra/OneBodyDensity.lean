import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.DensityOperator.Gram
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.FiniteHilbertCreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# One-body density matrix of a finite fermionic Fock state

We use particle-number normalization. With the usual row and column indices
`Aᵢⱼ = ⟨i|A|j⟩`, the coefficient of `cᵢ† cⱼ` corresponds to `H_{j,i}` in
[Tafuri et al., Eqs. (2.163)–(2.164)](https://arxiv.org/pdf/2507.09229#page=83).
-/

namespace SecondQuantization.Fermionic

open AlgebraicFock (occupationDgamma occupationDgamma_eq_sum finiteHilbertDgamma
  finiteHilbertDgamma_eq_occupationDgamma finiteHilbertSecondQuantization)
open scoped ComplexOrder MatrixOrder

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]
variable (ρ : QuantumTheory.DensityOperator (Common.FiniteHilbertFock (Occupation Mode)))

/-- The one-body reduced density matrix, with entries γᵢⱼ = ⟨cⱼ† cᵢ⟩ across all sectors. -/
def oneBodyDensityMatrix : Matrix Mode Mode ℂ :=
  Matrix.of fun i j => ρ.expectation (finiteHilbertCreate j * finiteHilbertAnnihilate i)

/-- The transpose of γ is the Gram matrix of the annihilators. -/
theorem oneBodyDensityMatrix_nonneg : 0 ≤ oneBodyDensityMatrix ρ := by
  rw [Matrix.nonneg_iff_posSemidef]
  have h := (ρ.posSemidef_expectation_star_mul (finiteHilbertAnnihilate (Mode := Mode))).transpose
  simp only [star_finiteHilbertAnnihilate] at h
  exact h

theorem oneBodyDensityMatrix_isHermitian : (oneBodyDensityMatrix ρ).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (oneBodyDensityMatrix_nonneg ρ)).isHermitian

/-- The CAR identify the hole density with the complement of the particle density. -/
theorem expectation_annihilate_create (i j : Mode) :
    ρ.expectation (finiteHilbertAnnihilate i * finiteHilbertCreate j) =
      (1 - oneBodyDensityMatrix ρ) i j := by
  have h := anticomm_annihilate_create i j
  rw [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add] at h
  rw [Matrix.sub_apply, eq_sub_iff_add_eq, oneBodyDensityMatrix, Matrix.of_apply,
    ← map_add, finiteHilbertAnnihilate, finiteHilbertCreate, ← map_mul, ← map_mul,
    ← map_add, h, Matrix.one_apply]
  split
  · rw [← Module.End.one_eq_id, map_one]
    exact ρ.expectation_id
  · rw [map_zero, map_zero]

/-- Pauli's upper bound in the Löwner order holds in every Fock state. -/
theorem oneBodyDensityMatrix_le_one : oneBodyDensityMatrix ρ ≤ 1 := by
  rw [Matrix.le_iff]
  convert ρ.posSemidef_expectation_star_mul (finiteHilbertCreate (Mode := Mode)) using 1
  apply Matrix.ext
  intro i j
  rw [Matrix.of_apply, star_finiteHilbertCreate, expectation_annihilate_create]

/-- The expectation of a lifted kernel is its trace pairing with the one-body density. -/
theorem expectation_occupationDgamma (K : Mode → Mode → ℂ) :
    ρ.expectation (Common.finiteHilbertOperatorAlgEquiv (occupationDgamma K)) =
      (Matrix.of K * oneBodyDensityMatrix ρ).trace := by
  rw [occupationDgamma_eq_sum]
  simp only [map_sum, map_smul, map_mul, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.of_apply, oneBodyDensityMatrix, finiteHilbertCreate, finiteHilbertAnnihilate]

/-- The trace formula holds for any one-particle operator in the chosen coordinates. -/
theorem expectation_finiteHilbertDgamma {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis Mode ℂ V) (A : V →ₗ[ℂ] V) :
    ρ.expectation (finiteHilbertDgamma b A) =
      (LinearMap.toMatrix b b A * oneBodyDensityMatrix ρ).trace := by
  rw [finiteHilbertDgamma_eq_occupationDgamma, expectation_occupationDgamma]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, LinearMap.toMatrix_apply]

/-- Taking the identity as the one-particle operator gives the mean particle number. -/
theorem trace_oneBodyDensityMatrix :
    (oneBodyDensityMatrix ρ).trace =
      ρ.expectation (Common.finiteHilbertOperatorAlgEquiv (totalNumberOperator (Mode := Mode))) := by
  let b : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  rw [← AlgebraicFock.occupationConjugate_totalNumberOperator b]
  change _ = ρ.expectation (finiteHilbertDgamma b LinearMap.id)
  rw [expectation_finiteHilbertDgamma, LinearMap.toMatrix_id, one_mul]

/-- Diagonal one-body density is equivalent to the diagonal mean formula for all
one-body operators. Matrix units give the converse, including the off-diagonal entries. -/
theorem oneBodyDensityMatrix_eq_diagonal_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (b : OrthonormalBasis Mode ℂ H) (n : Mode → ℝ) :
    oneBodyDensityMatrix ρ = Matrix.diagonal (fun i => (n i : ℂ)) ↔
      ∀ A : H →L[ℂ] H, ρ.expectation (finiteHilbertSecondQuantization b A) =
        ∑ i, inner ℂ (b i) (A (b i)) * (n i : ℂ) := by
  have hd (A : H →L[ℂ] H) :
      (∑ i, inner ℂ (b i) (A (b i)) * (n i : ℂ)) =
        (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap *
          Matrix.diagonal (fun i => (n i : ℂ))).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply, ContinuousLinearMap.coe_coe]
  constructor
  · intro h A
    rw [hd, ← h]
    exact expectation_finiteHilbertDgamma ρ b.toBasis A.toLinearMap
  · intro h
    apply Matrix.ext
    intro i j
    obtain ⟨T, hT⟩ := (LinearMap.toMatrix b.toBasis b.toBasis).surjective (Matrix.single j i 1)
    have he := (expectation_finiteHilbertDgamma ρ b.toBasis T).symm.trans
      ((h T.toContinuousLinearMap).trans (hd T.toContinuousLinearMap))
    change (LinearMap.toMatrix b.toBasis b.toBasis T * oneBodyDensityMatrix ρ).trace =
      (LinearMap.toMatrix b.toBasis b.toBasis T * Matrix.diagonal (fun k => (n k : ℂ))).trace at he
    simpa only [hT, Matrix.trace_single_mul, one_smul] using he

end
end SecondQuantization.Fermionic
