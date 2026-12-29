import LeanCondensedMatter.Math.Algebra.QCommutator
import LeanCondensedMatter.Math.Analysis.ODE.Linear
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option linter.style.header false

/-!
# Heisenberg evolution on an invariant domain

Conjugation uses the propagator on the domain. The scalar evolution law only
requires the weak equation tested against the chosen linear functional.
-/

namespace SecondQuantization.Common

/-- Heisenberg and interaction pictures on any invariant complex vector space.
Take the propagator of the full or free generator respectively. -/
noncomputable def heisenbergEvolve {E : Type*} [AddCommGroup E] [Module ℂ E]
    (U : ℝ → E ≃ₗ[ℂ] E) (τ : ℝ) : Module.End ℂ E ≃ₐ[ℂ] Module.End ℂ E :=
  (U τ).conjAlgEquiv ℂ

/-- Pointwise exponential rescaling of an ordered operator product.
The enumeration fixes the order of operators. Only the scalar exponent is summed
over the unordered index type. -/
theorem orderedProduct_eq_exp_sum_smul {ι A : Type*} [Fintype ι] [Semiring A] [Algebra ℂ A]
    {n : ℕ} (order : Fin n ≃ ι) (X Y : ι → A) (z : ι → ℂ)
    (h : ∀ i, X i = Complex.exp (z i) • Y i) :
    ((List.ofFn order).map X).prod =
      Complex.exp (∑ i, z i) • ((List.ofFn order).map Y).prod := by
  simp only [List.map_ofFn, Function.comp_def, h]
  rw [ScalarExchange.prod_ofFn_smul, ← Complex.exp_sum, Equiv.sum_comp order z]

/-- A finite ordered product of eigenoperators evolves with the sum of their energy shifts.
The operators need not commute, and the number of factors is arbitrary. -/
theorem heisenbergEvolve_prod_ofFn_eq_smul
    {B : Type*} [Ring B] [Algebra ℂ B] (α : B ≃ₐ[ℂ] B) (τ : ℝ) {n : ℕ}
    (A : Fin n → B)
    (δ : Fin n → ℝ)
    (h : ∀ i, α (A i) =
      Complex.exp ((τ : ℂ) * (δ i : ℂ)) • A i) :
    α (List.ofFn A).prod =
      Complex.exp ((τ : ℂ) * ((∑ i, δ i : ℝ) : ℂ)) • (List.ofFn A).prod := by
  have hp := orderedProduct_eq_exp_sum_smul (Equiv.refl (Fin n))
    (fun i => α (A i)) A (fun i => (τ : ℂ) * (δ i : ℂ)) h
  simp only [List.map_ofFn, Function.comp_def, Equiv.refl_apply, ← Finset.mul_sum] at hp
  rw [map_list_prod, List.map_ofFn]
  push_cast
  exact hp

/-- On an invariant algebraic domain it suffices to differentiate scalar matrix
elements. Neither the generator nor the observable needs an operator norm. -/
theorem eval_evolve_of_lie {B : Type*} [Ring B] [Algebra ℂ B]
    (α : ℝ → B ≃ₐ[ℂ] B) (K A : B) (φ : B →ₗ[ℂ] ℂ) (q : ℂ)
    (h0 : α 0 A = A) (hA : ⁅K, A⁆ = q • A)
    (hd : ∀ t, HasDerivAt (fun s => φ (α s A)) (φ (α t ⁅K, A⁆)) t) (τ : ℝ) :
    φ (α τ A) = Complex.exp ((τ : ℂ) * q) * φ A := by
  have h (t : ℝ) : HasDerivAt (fun s => φ (α s A)) (q • φ (α t A)) t := by
    simpa only [hA, map_smul] using hd t
  simpa only [h0, Complex.real_smul, Complex.exp_eq_exp_ℂ, smul_eq_mul] using
    NormedSpace.eq_exp_smul_initial_of_hasDerivAt q (fun s => φ (α s A)) h τ

end SecondQuantization.Common
