import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Nat.Factorial.Basic

set_option linter.style.header false

/-!
# Symmetric algebra and bosonic occupations

In polynomial coordinates the occupation vector `n` is the monomial divided by
the square root of the product of its factorials. This normalization matches the
ladder coefficients in `CreationAnnihilation`. Modes need not form a finite type.
-/

namespace SecondQuantization.Bosonic

open MvPolynomial

noncomputable section

variable {Mode : Type*}

/-- Product of the single-mode factors `√(nᵢ!)`. -/
def occupationWeight (n : Occupation Mode) : ℂ :=
  n.prod fun _ k => (Real.sqrt (k.factorial : ℝ) : ℂ)

private theorem weight_ne_zero (n : Occupation Mode) : occupationWeight n ≠ 0 := by
  unfold occupationWeight Finsupp.prod
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by exact_mod_cast Nat.factorial_pos (n i))))

private theorem weight_create (i : Mode) (n : Occupation Mode) :
    occupationWeight (createOccupation i n) =
      occupationWeight n * (Real.sqrt ((n i : ℝ) + 1) : ℂ) := by
  classical
  let s := insert i n.support
  have hs : (createOccupation i n).support ⊆ s := by
    intro j hj
    by_cases e : j = i
    · simp [s, e]
    · exact Finset.mem_insert_of_mem (by simpa [Finsupp.mem_support_iff, createOccupation_apply_ne e] using hj)
  unfold occupationWeight
  rw [Finsupp.prod_of_support_subset _ hs _ (by simp),
    Finsupp.prod_of_support_subset n (show n.support ⊆ s from Finset.subset_insert _ _) _ (by simp)]
  conv_rhs =>
    rhs
    rw [← Finset.prod_ite_eq_of_mem s i (fun j => (Real.sqrt ((n j : ℝ) + 1) : ℂ)) (by simp [s])]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases e : j = i
  · subst j
    simp [Nat.factorial_succ, Real.sqrt_mul (by positivity : 0 ≤ (n i : ℝ) + 1), mul_comm]
  · simp [Ne.symm e, createOccupation_apply_ne e]

/-- Normalized polynomial coordinates on the algebraic bosonic Fock space. -/
def polynomialEquiv : FockSpace Mode ≃ₗ[ℂ] MvPolynomial Mode ℂ :=
  ((basisMonomials Mode ℂ).unitsSMul
    (fun n => (Units.mk0 (occupationWeight n) (weight_ne_zero n))⁻¹)).repr.symm

theorem polynomialEquiv_basisState (n : Occupation Mode) :
    polynomialEquiv (basisState n) = (occupationWeight n)⁻¹ • monomial n (1 : ℂ) := by
  simp [polynomialEquiv, basisState, Module.Basis.unitsSMul_apply, Units.smul_def]

private theorem weight_step (i : Mode) (n : Occupation Mode) :
    (Real.sqrt ((n i : ℝ) + 1) : ℂ) * (occupationWeight (createOccupation i n))⁻¹ =
      (occupationWeight n)⁻¹ := by
  have h : (Real.sqrt ((n i : ℝ) + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [weight_create, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

/-- Creation is multiplication by the variable of the chosen mode. -/
theorem polynomialEquiv_create (i : Mode) (ψ : FockSpace Mode) :
    polynomialEquiv (create i ψ) = X i * polynomialEquiv ψ := by
  refine LinearMap.congr_fun (Finsupp.basisSingleOne.ext
    (f₁ := polynomialEquiv.toLinearMap.comp (create i))
    (f₂ := (LinearMap.mul ℂ (MvPolynomial Mode ℂ) (X i)).comp polynomialEquiv.toLinearMap) ?_) ψ
  intro n
  change polynomialEquiv (create i (basisState n)) = X i * polynomialEquiv (basisState n)
  rw [create_basisState_eq, map_smul, polynomialEquiv_basisState, polynomialEquiv_basisState,
    smul_smul, weight_step]
  rw [mul_smul_comm, X, monomial_mul_monomial, one_mul, add_comm]
  rfl

/-- Annihilation is the partial derivative in the chosen mode. -/
theorem polynomialEquiv_annihilate (i : Mode) (ψ : FockSpace Mode) :
    polynomialEquiv (annihilate i ψ) = pderiv i (polynomialEquiv ψ) := by
  refine LinearMap.congr_fun (Finsupp.basisSingleOne.ext
    (f₁ := polynomialEquiv.toLinearMap.comp (annihilate i))
    (f₂ := (pderiv i).toLinearMap.comp polynomialEquiv.toLinearMap) ?_) ψ
  intro n
  change polynomialEquiv (annihilate i (basisState n)) = pderiv i (polynomialEquiv (basisState n))
  rw [annihilate_basisState_eq, map_smul, polynomialEquiv_basisState,
    polynomialEquiv_basisState, Derivation.map_smul, pderiv_monomial, one_mul]
  by_cases h : n i = 0
  · simp [h]
  have hs := weight_step i (removeOccupation i n)
  rw [createOccupation_removeOccupation_of_pos h, removeOccupation_apply_same,
    loweredOccupation_of_ne_zero h,
    ← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h)] at hs
  rw [smul_smul, ← hs, ← mul_assoc,
    sqrt_natCast_mul_self, mul_comm, ← smul_smul, smul_monomial, smul_eq_mul, mul_one]
  rfl

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The finite-particle bosonic space over a complex vector space. -/
abbrev AlgebraicFock (V : Type*) [AddCommGroup V] [Module ℂ V] := SymmetricAlgebra ℂ V

namespace AlgebraicFock

/-- A basis of the one-particle space identifies normalized occupation states with symmetric tensors. -/
def occupationEquiv (b : Module.Basis Mode ℂ V) : FockSpace Mode ≃ₗ[ℂ] AlgebraicFock V :=
  polynomialEquiv.trans (SymmetricAlgebra.equivMvPolynomial b).symm.toLinearEquiv

/-- A normalized occupation vector is a rescaled symmetric monomial. -/
theorem occupationEquiv_basisState (b : Module.Basis Mode ℂ V) (n : Occupation Mode) :
    occupationEquiv b (basisState n) = (occupationWeight n)⁻¹ • b.symmetricAlgebra n := by
  simp [occupationEquiv, polynomialEquiv_basisState, Module.Basis.symmetricAlgebra]

@[simp]
theorem occupationEquiv_vacuum (b : Module.Basis Mode ℂ V) :
    occupationEquiv b (basisState vacuum) = 1 := by
  simp [occupationEquiv, polynomialEquiv_basisState, occupationWeight, vacuum]

/-- Creation multiplies by the corresponding degree-one generator. -/
theorem occupationEquiv_create (b : Module.Basis Mode ℂ V) (i : Mode) (ψ : FockSpace Mode) :
    occupationEquiv b (create i ψ) = SymmetricAlgebra.ι ℂ V (b i) * occupationEquiv b ψ := by
  simp [occupationEquiv, polynomialEquiv_create]

/-- In the coordinates given by `b`, annihilation differentiates in the dual coordinate. -/
theorem occupationEquiv_annihilate (b : Module.Basis Mode ℂ V) (i : Mode) (ψ : FockSpace Mode) :
    occupationEquiv b (annihilate i ψ) =
      (SymmetricAlgebra.equivMvPolynomial b).symm
        (pderiv i (SymmetricAlgebra.equivMvPolynomial b (occupationEquiv b ψ))) := by
  simp [occupationEquiv, polynomialEquiv_annihilate]

end AlgebraicFock
end
end SecondQuantization.Bosonic
