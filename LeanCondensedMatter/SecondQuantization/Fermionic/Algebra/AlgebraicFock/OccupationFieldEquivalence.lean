import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Annihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.RankOne
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

set_option linter.style.header false

/-!
# Field operators under the occupation/exterior equivalence

The occupation/exterior equivalence intertwines the ladder operators in
`OccupationEquivalence`. Here it is applied to the additive second quantization of rank-one,
general finite-dimensional, and diagonal one-particle operators.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]
variable {𝓗₁ : Type*} [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The rank-one map from a basis vector and a coordinate covector becomes the
corresponding occupation creation-annihilation bilinear, without finite-dimensionality. -/
theorem occupationConjugate_dGamma_dualRankOne
    (b : Module.Basis Mode ℂ 𝓗₁) (i j : Mode) :
    occupationConjugate b (dGamma 𝓗₁ ((b.coord j).smulRight (b i))) =
      (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  simp only [dGamma_dualRankOne, map_mul,
    occupationConjugate_create, occupationConjugate_annihilateDual]

/-- The canonical free-module matrix unit is the coordinate rank-one map. -/
theorem occupationConjugate_dGamma_matrixUnit (i j : Mode) :
    occupationConjugate (Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ))
      (dGamma (Mode →₀ ℂ) (Finsupp.matrixUnit i j)) =
      (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  have h : Finsupp.matrixUnit (R := ℂ) i j =
      ((Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ)).coord j).smulRight
        ((Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ)) i) := by
    apply LinearMap.ext
    intro ψ
    change Finsupp.single i (ψ j) = (ψ j) • Finsupp.single i 1
    exact (Finsupp.smul_single_one i (ψ j)).symm
  rw [h]
  exact occupationConjugate_dGamma_dualRankOne Finsupp.basisSingleOne i j

/-- In a finite ordered one-particle basis, second quantization has the
creation-annihilation expansion with the original operator's matrix entries. -/
theorem occupationConjugate_dGamma_eq_sum [Fintype Mode]
    (b : Module.Basis Mode ℂ 𝓗₁) (A : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    occupationConjugate b (dGamma 𝓗₁ A) =
      ∑ i : Mode, ∑ j : Mode, b.repr (A (b j)) i •
        (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  classical
  have hA : A = ∑ i : Mode, ∑ j : Mode,
      b.repr (A (b j)) i • (b.coord j).smulRight (b i) := by
    apply b.ext
    intro k
    calc
      A (b k) = ∑ i : Mode, b.repr (A (b k)) i • b i := (b.sum_repr _).symm
      _ = _ := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single k]
        · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
        · intro j _ hj
          simp [Module.Basis.coord_apply, Module.Basis.repr_self, hj]
        · simp
  conv_lhs => rw [hA]
  change occupationConjugate b (dGammaLinear 𝓗₁ _) = _
  simp only [map_sum, map_smul, dGammaLinear_apply,
    occupationConjugate_dGamma_dualRankOne]


/-- A diagonal one-particle operator lifts to the sum of its eigenvalues over the occupied modes. -/
theorem occupationConjugate_dGamma_eq_diagonalOperator [Finite Mode]
    (b : Module.Basis Mode ℂ 𝓗₁) (A : 𝓗₁ →ₗ[ℂ] 𝓗₁)
    (a : Mode → ℂ) (ha : ∀ i, A (b i) = a i • b i) :
    occupationConjugate b (dGamma 𝓗₁ A) =
      Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i) := by
  classical
  letI : Fintype Mode := Fintype.ofFinite Mode
  rw [occupationConjugate_dGamma_eq_sum]
  have hcoord (i j : Mode) :
      b.repr (A (b j)) i = if j = i then a j else 0 := by
    rw [ha, map_smul, Finsupp.smul_apply, b.repr_self_apply]
    split <;> simp_all
  calc
    _ = ∑ i : Mode, a i • numberOperator i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [hcoord, create_comp_annihilate_eq_numberOperator]
      · intro j _ hji
        simp [hcoord, hji]
      · simp
    _ = Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i) := by
      apply Common.linearMap_ext_basisState
      intro n
      change (∑ i : Mode, a i • numberOperator i)
          (Common.basisState n) =
        Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i)
          (Common.basisState n)
      rw [Finsupp.diagonalOperator_single]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, numberOperator_basisState,
        smul_ite, smul_zero]
      rw [← Finset.sum_filter]
      have hs : (Finset.univ : Finset Mode).filter (fun i => i ∈ n) = n := by
        ext i
        simp
      rw [hs, ← Finset.sum_smul]

end
end AlgebraicFock
end Fermionic
end SecondQuantization
