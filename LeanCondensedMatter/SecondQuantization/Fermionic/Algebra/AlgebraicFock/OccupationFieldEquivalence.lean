import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian

set_option linter.style.header false

/-!
# Field operators under the occupation/exterior equivalence

The occupation/exterior equivalence intertwines the ladder operators in
`OccupationEquivalence`. The algebraic rank-one factorization first identifies a
creation–annihilation bilinear; its occupation-coordinate transports then give the
matrix-unit, finite-matrix, and diagonal forms of additive second quantization.
-/

namespace SecondQuantization.Fermionic.AlgebraicFock

noncomputable section

/-- The second quantization of a rank-one map contracts first, then creates. The dual is
algebraic: no basis, inner product, or boundedness is required. The proof uses the CAR and
creation commutator (Dereziński, arXiv:math-ph/0511030, §5.7, Theorems 17(2), 18(4));
compare the kernel bilinear in Fresta–Porta–Schlein, arXiv:2204.07222, §3.1. -/
theorem dGamma_dualRankOne (𝓗₁ : Type*) [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]
    (f : 𝓗₁) (d : Module.Dual ℂ 𝓗₁) :
    dGamma 𝓗₁ (d.smulRight f) =
      create 𝓗₁ f * annihilateDual 𝓗₁ d := by
  refine dGamma_eq_of_oneParticle_mul 𝓗₁ (fun c => by
    simp [annihilateDual]) ?_
  intro g Ψ
  change create 𝓗₁ f (annihilateDual 𝓗₁ d (create 𝓗₁ g Ψ)) =
    create 𝓗₁ (d g • f) Ψ + create 𝓗₁ g (create 𝓗₁ f (annihilateDual 𝓗₁ d Ψ))
  rw [annihilateDual_create_apply, map_sub, map_smul, map_smul, LinearMap.smul_apply]
  have h := LinearMap.congr_fun (create_comp_add_swap 𝓗₁ f g) (annihilateDual 𝓗₁ d Ψ)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.zero_apply] at h
  rw [eq_neg_of_add_eq_zero_left h, sub_neg_eq_add]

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
    conv_lhs => rw [← b.sum_repr (A (b k))]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_smul,
      one_smul, zero_smul, smul_ite, smul_zero, Fintype.sum_ite_eq]
  conv_lhs => rw [hA]
  change occupationConjugate b (dGammaLinear 𝓗₁ _) = _
  simp only [map_sum, map_smul, dGammaLinear_apply,
    occupationConjugate_dGamma_dualRankOne]

/-- Additive second quantization in the canonical coordinates of a finite one-particle matrix. -/
noncomputable def occupationDgamma [Fintype Mode] (kernel : Mode → Mode → ℂ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  occupationConjugate Finsupp.basisSingleOne
    (dGamma (Mode →₀ ℂ) (LinearMap.ofFiniteMatrix (Matrix.of kernel)))

theorem occupationDgamma_eq_sum [Fintype Mode] (kernel : Mode → Mode → ℂ) :
    occupationDgamma kernel =
      ∑ i : Mode, ∑ j : Mode, kernel i j •
        (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  rw [occupationDgamma, occupationConjugate_dGamma_eq_sum]
  have h (i j : Mode) :
      (Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ)).repr
        (LinearMap.ofFiniteMatrix (Matrix.of kernel) (Finsupp.basisSingleOne j)) i = kernel i j := by
    change (LinearMap.ofFiniteMatrix (Matrix.of kernel)).toFinsuppMatrix i j = kernel i j
    exact LinearMap.ofFiniteMatrix_apply (Matrix.of kernel) i j
  simp only [h]

theorem occupationConjugate_dGamma_eq_occupationDgamma [Fintype Mode]
    (b : Module.Basis Mode ℂ 𝓗₁) (A : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    occupationConjugate b (dGamma 𝓗₁ A) =
      occupationDgamma (fun i j => b.repr (A (b j)) i) := by
  rw [occupationDgamma_eq_sum, occupationConjugate_dGamma_eq_sum]

/-- A diagonal one-particle operator lifts to the sum of its eigenvalues over the occupied modes.
Only the occupied set is finite; the one-particle basis can be infinite. -/
theorem occupationConjugate_dGamma_eq_diagonalOperator
    (b : Module.Basis Mode ℂ 𝓗₁) (A : 𝓗₁ →ₗ[ℂ] 𝓗₁)
    (a : Mode → ℂ) (ha : ∀ i, A (b i) = a i • b i) :
    occupationConjugate b (dGamma 𝓗₁ A) =
      Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i) := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  simp only [Finsupp.coe_basisSingleOne]
  apply (occupationEquiv b).injective
  rw [occupationEquiv_occupationConjugate_apply, Finsupp.diagonalOperator_single, map_smul,
    occupationEquiv_basisState]
  induction n using Finset.induction_on_min with
  | empty =>
      rw [exteriorBasis_empty]
      simpa [vacuum] using dGamma_vacuum 𝓗₁ A
  | insert i s hmin ih =>
      have hi : i ∉ s := fun h => (lt_irrefl i) (hmin i h)
      rw [Finset.sum_insert hi, ← create_exteriorBasis_of_lt b i s hmin]
      simp only [create_apply]
      rw [dGamma_oneParticle_mul, ha, map_smul, ih, smul_mul_assoc, mul_smul_comm, add_smul]

/-- The exterior number operator is exactly the occupation particle-number operator,
including for an infinite ordered mode basis. See Dereziński (2006), Sect. 5.2,
where the number operator is defined as `dΓ(1)`. -/
theorem occupationConjugate_totalNumberOperator
    (b : Module.Basis Mode ℂ 𝓗₁) :
    occupationConjugate b (totalNumberOperator 𝓗₁) =
      SecondQuantization.Fermionic.totalNumberOperator (Mode := Mode) := by
  simpa [totalNumberOperator, SecondQuantization.Fermionic.totalNumberOperator,
    particleNumber_eq_card] using
    occupationConjugate_dGamma_eq_diagonalOperator b LinearMap.id (fun _ => 1) (by simp)

end
end SecondQuantization.Fermionic.AlgebraicFock
