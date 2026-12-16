import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.LinearAlgebra.LinearPMap

set_option linter.style.header false

/-!
# Diagonal operators on generic completed Fock space

A scalar weight `w : Config → ℂ` acts by coordinatewise multiplication on the generic completed
Fock space. Uniformly bounded weights give continuous linear maps through Mathlib's canonical
`lp.mapCLM`; arbitrary weights give maximal partial linear maps on the weighted `ℓ²` domain.
-/

namespace SecondQuantization
namespace Common

open scoped ENNReal

noncomputable section

variable {Config : Type*}

/-- Coordinatewise multiplication by a uniformly bounded scalar weight on completed Fock space. -/
noncomputable def completedBoundedDiagonalOperator
    (w : Config → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ c, ‖w c‖ ≤ C) :
    CompletedFock Config →L[ℂ] CompletedFock Config :=
  lp.mapCLM 2
    (fun c : Config => (ContinuousLinearMap.lsmul ℂ ℂ (w c) : ℂ →L[ℂ] ℂ)) hC
    (fun c =>
      (ContinuousLinearMap.opNorm_lsmul_apply_le (𝕜 := ℂ) (R := ℂ) (E := ℂ) (w c)).trans
        (hw c))

@[simp]
theorem completedBoundedDiagonalOperator_apply
    (w : Config → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ c, ‖w c‖ ≤ C)
    (ψ : CompletedFock Config) (c : Config) :
    completedBoundedDiagonalOperator w hC hw ψ c = w c * ψ c := by
  rfl

/-- The operator norm of bounded diagonal multiplication is controlled by the uniform weight bound. -/
theorem norm_completedBoundedDiagonalOperator_le
    (w : Config → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ c, ‖w c‖ ≤ C) :
    ‖completedBoundedDiagonalOperator w hC hw‖ ≤ C :=
  lp.norm_mapCLM_le 2 _ hC _

/-- Uniformly bounded diagonal multiplication satisfies the corresponding pointwise norm bound. -/
theorem norm_completedBoundedDiagonalOperator_apply_le
    (w : Config → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ c, ‖w c‖ ≤ C)
    (ψ : CompletedFock Config) :
    ‖completedBoundedDiagonalOperator w hC hw ψ‖ ≤ C * ‖ψ‖ :=
  (completedBoundedDiagonalOperator w hC hw).le_of_opNorm_le
    (norm_completedBoundedDiagonalOperator_le w hC hw) ψ

/-- A uniformly bounded diagonal algebraic Fock operator acts on the dense core as its
canonical continuous extension. No finite configuration hypothesis is needed. -/
theorem completedBoundedDiagonalOperator_comp_algebraicToCompleted
    (w : Config → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ c, ‖w c‖ ≤ C) :
    (completedBoundedDiagonalOperator w hC hw).toLinearMap.comp algebraicToCompleted =
      algebraicToCompleted.comp (Finsupp.diagonalOperator w) :=
  rfl

private theorem diagonal_apply_basisState_of_core {D : Type*} [AddCommGroup D] [Module ℂ D]
    {A : D →ₗ[ℂ] CompletedFock Config} {ι : AlgebraicFock Config →ₗ[ℂ] D}
    {w : Config → ℂ} (h : A.comp ι = algebraicToCompleted.comp (Finsupp.diagonalOperator w))
    (c : Config) : A (ι (basisState c)) = w c • completedBasisState c := by
  simpa only [LinearMap.comp_apply, Finsupp.diagonalOperator_single, map_smul,
    algebraicToCompleted_basisState] using LinearMap.congr_fun h (basisState c)

/-- A canonical basis state is an eigenvector of bounded diagonal multiplication. -/
@[simp]
theorem completedBoundedDiagonalOperator_basisState
    (w : Config → ℂ) {C : ℝ} (hC : 0 ≤ C) (hw : ∀ c, ‖w c‖ ≤ C) (c : Config) :
    completedBoundedDiagonalOperator w hC hw (completedBasisState c) =
      w c • completedBasisState c := by
  simpa only [ContinuousLinearMap.coe_coe, algebraicToCompleted_basisState] using
    diagonal_apply_basisState_of_core
      (completedBoundedDiagonalOperator_comp_algebraicToCompleted w hC hw) c

/-- An algebraic diagonal operator extends continuously to the completed Fock space if and
only if its weights are uniformly bounded. This condition replaces finite dimensionality
for diagonal operators, but not for arbitrary algebraic endomorphisms. -/
theorem exists_bounded_diagonal_extension_iff (w : Config → ℂ) :
    (∃ A : CompletedFock Config →L[ℂ] CompletedFock Config,
      A.toLinearMap.comp algebraicToCompleted =
        algebraicToCompleted.comp (Finsupp.diagonalOperator w)) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ c, ‖w c‖ ≤ C := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨‖A‖, norm_nonneg _, ?_⟩
    intro c
    have hvec := diagonal_apply_basisState_of_core hA c
    simp only [ContinuousLinearMap.coe_coe, algebraicToCompleted_basisState] at hvec
    have hn := (completedHilbertBasis (Config := Config)).orthonormal.1 c
    rw [completedHilbertBasis_apply] at hn
    simpa only [hvec, norm_smul, hn, mul_one] using A.le_opNorm (completedBasisState c)
  · rintro ⟨C, hC, hw⟩
    exact ⟨completedBoundedDiagonalOperator w hC hw,
      completedBoundedDiagonalOperator_comp_algebraicToCompleted w hC hw⟩

private noncomputable def completedDiagonalCoordinates (w : Config → ℂ) :
    CompletedFock Config →ₗ[ℂ] PreLp (fun _ : Config => ℂ) where
  toFun ψ := fun c => w c * ψ c
  map_add' ψ φ := funext fun c => mul_add (w c) (ψ c) (φ c)
  map_smul' a ψ := funext fun c => mul_left_comm (w c) a (ψ c)

/-- Maximal weighted `ℓ²` domain associated with a scalar configuration weight. -/
noncomputable def completedDiagonalDomain (w : Config → ℂ) :
    Submodule ℂ (CompletedFock Config) :=
  (lpSubmodule ℂ (fun _ : Config => ℂ) 2).comap (completedDiagonalCoordinates w)

@[simp]
theorem mem_completedDiagonalDomain_iff (w : Config → ℂ) (ψ : CompletedFock Config) :
    ψ ∈ completedDiagonalDomain w ↔ Memℓp (fun c => w c * ψ c) 2 := by
  rfl

/-- Maximal diagonal partial linear map associated with `w`. -/
noncomputable def completedDiagonalOperator (w : Config → ℂ) :
    CompletedFock Config →ₗ.[ℂ] CompletedFock Config where
  domain := completedDiagonalDomain w
  toFun := (completedDiagonalCoordinates w).restrict
    (q := lpSubmodule ℂ (fun _ : Config => ℂ) 2) (fun _ h => h)

@[simp]
theorem completedDiagonalOperator_apply (w : Config → ℂ)
    (ψ : (completedDiagonalOperator w).domain) (c : Config) :
    completedDiagonalOperator w ψ c = w c * (ψ : CompletedFock Config) c := by
  rfl

/-- Membership in a diagonal weighted `ℓ²` domain is stable under adding a finite scalar constant
to the weight. -/
theorem mem_completedDiagonalDomain_add_const
    (w : Config → ℂ) (c : ℂ) {ψ : CompletedFock Config}
    (hψ : ψ ∈ completedDiagonalDomain w) :
    ψ ∈ completedDiagonalDomain (fun n => w n + c) := by
  simp only [mem_completedDiagonalDomain_iff, add_mul] at hψ ⊢
  exact hψ.add ((lp.memℓp ψ).const_smul c)

/-- Every finite-support algebraic Fock vector belongs to every weighted diagonal domain. -/
theorem algebraicToCompleted_mem_completedDiagonalDomain (w : Config → ℂ)
    (x : AlgebraicFock Config) :
    algebraicToCompleted x ∈ completedDiagonalDomain w :=
  lp.memℓp (algebraicToCompleted (Finsupp.diagonalOperator w x))

/-- Algebraic Fock space regarded as a linear map into a weighted diagonal domain. -/
noncomputable def algebraicToCompletedDiagonalDomain (w : Config → ℂ) :
    AlgebraicFock Config →ₗ[ℂ] completedDiagonalDomain w :=
  algebraicToCompleted.codRestrict _ (algebraicToCompleted_mem_completedDiagonalDomain w)

/-- Canonical basis vectors lie in every weighted diagonal domain. -/
theorem completedBasisState_mem_completedDiagonalDomain (w : Config → ℂ) (c : Config) :
    completedBasisState c ∈ completedDiagonalDomain w := by
  rw [← algebraicToCompleted_basisState]
  exact algebraicToCompleted_mem_completedDiagonalDomain w (basisState c)

/-- On the finite-support core, the maximal completed diagonal operator agrees with the algebraic
configuration-diagonal operator. -/
theorem completedDiagonalOperator_comp_algebraicCore (w : Config → ℂ) :
    (completedDiagonalOperator w).toFun.comp (algebraicToCompletedDiagonalDomain w) =
      algebraicToCompleted.comp (Finsupp.diagonalOperator w) :=
  rfl

/-- A canonical basis state is an eigenvector of the maximal diagonal operator. -/
@[simp]
theorem completedDiagonalOperator_basisState (w : Config → ℂ) (c : Config) :
    completedDiagonalOperator w
        ⟨completedBasisState c, completedBasisState_mem_completedDiagonalDomain w c⟩ =
      w c • completedBasisState c := by
  refine Eq.trans ?_
    (diagonal_apply_basisState_of_core (completedDiagonalOperator_comp_algebraicCore w) c)
  exact congrArg (completedDiagonalOperator w).toFun
    (Subtype.ext (algebraicToCompleted_basisState c).symm)

section WeightedComposition

variable (w : Config → ℂ) {σ : Config → Config} {p : Config → Prop} [DecidablePred p]
    {a : Config → ℂ} (c : ℂ) (A : CompletedFock Config →L[ℂ] CompletedFock Config)
    (hA : ∀ ψ n, A ψ n = if p n then a n * ψ (σ n) else 0)
    (hshift : ∀ n, p n → w n = w (σ n) + c)

include hA hshift

private theorem weightedComposition_shift_apply (ψ : (completedDiagonalOperator w).domain)
    (n : Config) :
    w n * A ψ n = A (completedDiagonalOperator w ψ) n + c * A ψ n := by
  by_cases hn : p n
  · simp only [hA, ite_eq_left hn, completedDiagonalOperator_apply, hshift n hn]
    ring
  · simp [hA, hn]

/-- A bounded weighted composition operator preserves the maximal diagonal domain if the
diagonal weight shifts by a constant on the mask. Neither bijectivity of `σ` nor
unit modulus of the coefficients is needed: the shifted vector is already in `ℓ²`. -/
theorem mem_completedDiagonalDomain_of_weightedComposition {ψ : CompletedFock Config}
    (hψ : ψ ∈ completedDiagonalDomain w) :
    A ψ ∈ completedDiagonalDomain w := by
  rw [mem_completedDiagonalDomain_iff]
  let x : (completedDiagonalOperator w).domain := ⟨ψ, hψ⟩
  convert lp.memℓp (A (completedDiagonalOperator w x) + c • A ψ) using 1
  exact funext (weightedComposition_shift_apply w c A hA hshift x)

/-- The commutator with a weighted composition operator equals its constant weight shift
times the operator, as an identity of maps on the maximal diagonal domain. -/
theorem completedDiagonalOperator_commutator_of_weightedComposition :
    (completedDiagonalOperator w).toFun.comp
        (A.toLinearMap.restrict (p := (completedDiagonalOperator w).domain)
          (q := (completedDiagonalOperator w).domain)
          (fun _ h => mem_completedDiagonalDomain_of_weightedComposition w c A hA hshift h)) -
      A.toLinearMap.comp (completedDiagonalOperator w).toFun =
      c • (A.toLinearMap.comp ((completedDiagonalOperator w).domain).subtype) := by
  ext ψ n
  exact sub_eq_iff_eq_add'.2 (weightedComposition_shift_apply w c A hA hshift ψ n)

end WeightedComposition

end
end Common
end SecondQuantization
