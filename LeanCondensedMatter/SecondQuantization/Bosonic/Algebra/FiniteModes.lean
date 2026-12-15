import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.NumberOperator
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option linter.style.header false

/-!
# Finite-mode bosonic fields and number-conserving quadratic operators

Creation is linear and annihilation conjugate-linear in the one-particle vector.
All operators act on algebraic occupation Fock space. An orthonormal change of
one-particle basis preserves CCR; no completed Fock-space unitary is constructed.
-/

namespace SecondQuantization.Bosonic

open scoped BigOperators InnerProductSpace
noncomputable section
variable {Mode : Type*} [Fintype Mode]

/-- File-local classical decidable equality, kept out of public theorem signatures. -/
local instance instDecidableEqFiniteModes : DecidableEq Mode := Classical.decEq Mode

/-- Creation in a one-particle vector, as a finite linear combination of site creations. -/
def createVector : EuclideanSpace ℂ Mode →ₗ[ℂ] Module.End ℂ (FockSpace Mode) where
  toFun v := ∑ i, v i • create i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

/-- Annihilation in a one-particle vector, conjugate-linear in that vector. -/
def annihilateVector : EuclideanSpace ℂ Mode →ₗ⋆[ℂ] Module.End ℂ (FockSpace Mode) where
  toFun v := ∑ i, star (v i) • annihilate i
  map_add' v w := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum, smul_smul]

theorem comm_annihilateVector_createVector (v w : EuclideanSpace ℂ Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (annihilateVector v) (createVector w) =
      inner ℂ v w • LinearMap.id := by
  simp [annihilateVector, createVector, smul_smul, comm_annihilate_create,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_smul]

theorem comm_createVector_createVector (v w : EuclideanSpace ℂ Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (createVector v) (createVector w) = 0 := by
  simp [createVector, comm_create_create]

theorem comm_annihilateVector_annihilateVector (v w : EuclideanSpace ℂ Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (annihilateVector v) (annihilateVector w) = 0 := by
  simp [annihilateVector, comm_annihilate_annihilate]

/-- Additive second quantization `dΓ(T) = ∑ᵢⱼ Tᵢⱼ aᵢ† aⱼ` on algebraic Fock space.
This is not the multiplicative lift `Γ(T)` acting by tensor powers. -/
def dGamma : Module.End ℂ (EuclideanSpace ℂ Mode) →ₗ[ℂ]
    Module.End ℂ (FockSpace Mode) where
  toFun T := ∑ i, ∑ j, (T (EuclideanSpace.single j 1) i) • (create i * annihilate j)
  map_add' T S := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c T := by simp [Finset.smul_sum, smul_smul]

/-- Creation in a coordinate basis vector is the corresponding site creation. -/
@[simp]
theorem createVector_single [DecidableEq Mode] (i : Mode) :
    createVector (EuclideanSpace.single i 1) = create i := by
  simp [createVector, PiLp.single_apply, ite_smul]

/-- Annihilation in a coordinate basis vector is the corresponding site annihilation. -/
@[simp]
theorem annihilateVector_single [DecidableEq Mode] (i : Mode) :
    annihilateVector (EuclideanSpace.single i 1) = annihilate i := by
  simp [annihilateVector, PiLp.single_apply, ite_smul]

/-- A rank-one one-particle operator lifts to its normal-ordered field product. -/
@[simp]
theorem dGamma_rankOne (v w : EuclideanSpace ℂ Mode) :
    dGamma (InnerProductSpace.rankOne ℂ v w).toLinearMap =
      createVector v * annihilateVector w := by
  have hc (i j : Mode) :
      (InnerProductSpace.rankOne ℂ v w).toLinearMap (EuclideanSpace.single j 1) i =
        v i * star (w j) := by
    change inner ℂ w (EuclideanSpace.single j 1) * v i = _
    simp [EuclideanSpace.inner_single_right, mul_comm]
  change (∑ i, ∑ j,
    ((InnerProductSpace.rankOne ℂ v w).toLinearMap (EuclideanSpace.single j 1) i) •
      (create i * annihilate j)) =
    (∑ i, v i • create i) * (∑ j, star (w j) • annihilate j)
  simp_rw [hc, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Every finite orthonormal basis gives the same number-conserving quadratic operator. -/
theorem dGamma_eq_sum_of_basis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ Mode))
    (T : Module.End ℂ (EuclideanSpace ℂ Mode)) :
    dGamma T =
      ∑ q, createVector (T (b q)) * annihilateVector (b q) := by
  have hT : T = ∑ q, (InnerProductSpace.rankOne ℂ (T (b q)) (b q)).toLinearMap := by
    apply LinearMap.ext
    intro v
    have h := congrArg T (b.sum_repr' v)
    simpa [map_sum, map_smul, LinearMap.sum_apply] using h.symm
  conv_lhs => rw [hT, map_sum]
  simp_rw [dGamma_rankOne]

/-- On algebraic Fock space the commutator with an additive lift acts on the
created vector (Dereziński, arXiv:math-ph/0511030, §5.7, Theorem 18(4)). -/
theorem comm_dGamma_createVector (T : Module.End ℂ (EuclideanSpace ℂ Mode))
    (v : EuclideanSpace ℂ Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (dGamma T) (createVector v) = createVector (T v) := by
  let b := EuclideanSpace.basisFun Mode ℂ
  have h := congrArg (fun x => createVector (T x)) (b.sum_repr' v)
  simp only [map_sum, map_smul] at h
  rw [dGamma_eq_sum_of_basis b, ScalarExchange.qCommutator_eq, one_smul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hmix := comm_annihilateVector_createVector (b i) v
  have hcre := comm_createVector_createVector (T (b i)) v
  simp only [ScalarExchange.qCommutator_eq, one_smul, sub_eq_zero] at hmix hcre
  rw [mul_assoc, sub_eq_iff_eq_add.mp hmix, mul_add, ← mul_assoc, hcre, mul_assoc,
    add_sub_cancel_right, mul_smul_comm, Module.End.mul_eq_comp, LinearMap.comp_id]

/-- The additive lift of the identity counts particles on every occupation basis state. -/
theorem dGamma_one_basisState (n : Occupation Mode) :
    dGamma (1 : Module.End ℂ (EuclideanSpace ℂ Mode)) (basisState n) =
      (particleNumber n : ℂ) • basisState n := by
  rw [dGamma_eq_sum_of_basis (EuclideanSpace.basisFun Mode ℂ)]
  simp only [one_apply_eq_self, EuclideanSpace.basisFun_apply, createVector_single,
    annihilateVector_single, LinearMap.sum_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, create_annihilate_basisState_same, particleNumber_eq_sum_univ,
    Nat.cast_sum, Finset.sum_smul]

/-- A complete orthonormal eigenbasis diagonalizes the algebraic quadratic operator. -/
theorem dGamma_eq_sum_of_eigenbasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ Mode))
    (T : Module.End ℂ (EuclideanSpace ℂ Mode)) (ε : ι → ℂ)
    (hT : ∀ q, T (b q) = ε q • b q) :
    dGamma T = ∑ q, ε q • (createVector (b q) * annihilateVector (b q)) := by
  rw [dGamma_eq_sum_of_basis b]
  simp_rw [hT, map_smul, smul_mul_assoc]

end
end SecondQuantization.Bosonic
