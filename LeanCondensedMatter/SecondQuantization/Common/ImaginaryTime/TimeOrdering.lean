import LeanCondensedMatter.Math.Algebra.QCommutator

set_option linter.style.header false

/-!
# Signed two-operator imaginary-time ordering

The later operator stands on the left; the operators are already evolved if needed.
The exchange factor `ζ` is `(-1)^(p(A) p(B))` for homogeneous fermion parities:
`-1` for two odd fields and `+1` if either operator is even, regardless of particle
statistics. Parity is not part of the type. At a tie, stable ordering keeps the
original product `AB`; symmetric ordering uses `(AB + ζ BA)/2`.
-/

namespace SecondQuantization.Common

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Stable ordering of two slots, keeping the input order at a tie. -/
noncomputable def stableTimeOrderedProduct (ζ : ℂ) (τA τB : ℝ) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  if τA < τB then ζ • (LinearMap.mul ℂ A).flip else LinearMap.mul ℂ A

/-- Signed time ordering with the symmetric prescription `θ(0) = 1/2`. -/
noncomputable def symmetricTimeOrderedProduct (ζ : ℂ) (τA τB : ℝ) : A →ₗ[ℂ] A →ₗ[ℂ] A :=
  if τA = τB then (2⁻¹ : ℂ) • (LinearMap.mul ℂ A + ζ • (LinearMap.mul ℂ A).flip)
  else stableTimeOrderedProduct ζ τA τB

theorem symmetricTimeOrderedProduct_of_gt (ζ : ℂ) (a b : A) {τA τB : ℝ} (h : τB < τA) :
    symmetricTimeOrderedProduct ζ τA τB a b = a * b := by
  simp [symmetricTimeOrderedProduct, stableTimeOrderedProduct, h.not_gt, h.ne']

theorem symmetricTimeOrderedProduct_of_lt (ζ : ℂ) (a b : A) {τA τB : ℝ} (h : τA < τB) :
    symmetricTimeOrderedProduct ζ τA τB a b = ζ • (b * a) := by
  simp [symmetricTimeOrderedProduct, stableTimeOrderedProduct, h, h.ne]

@[simp]
theorem symmetricTimeOrderedProduct_self_time (ζ : ℂ) (a b : A) (τ : ℝ) :
    symmetricTimeOrderedProduct ζ τ τ a b = (2⁻¹ : ℂ) • (a * b + ζ • (b * a)) := by
  simp [symmetricTimeOrderedProduct]

/-- The conventions differ only at a tie, by half the signed exchange bracket. -/
theorem stableTimeOrderedProduct_eq_symmetric_add (ζ : ℂ) (τA τB : ℝ) (a b : A) :
    stableTimeOrderedProduct ζ τA τB a b =
      symmetricTimeOrderedProduct ζ τA τB a b +
        if τA = τB then (2⁻¹ : ℂ) • ScalarExchange.qCommutator ζ a b else 0 := by
  by_cases h : τA = τB
  · subst τB
    simp [stableTimeOrderedProduct, ScalarExchange.qCommutator_eq]
    module
  · simp [symmetricTimeOrderedProduct, h]

/-- Swapping both slots in the symmetric prescription multiplies the value by the sign. -/
theorem symmetricTimeOrderedProduct_swap (ζ : ℂ) (hζ : ζ * ζ = 1) (a b : A) (τA τB : ℝ) :
    symmetricTimeOrderedProduct ζ τB τA b a = ζ • symmetricTimeOrderedProduct ζ τA τB a b := by
  rcases lt_trichotomy τA τB with h | rfl | h
  · rw [symmetricTimeOrderedProduct_of_gt _ _ _ h, symmetricTimeOrderedProduct_of_lt _ _ _ h,
      smul_smul, hζ, one_smul]
  · simp only [symmetricTimeOrderedProduct_self_time, smul_add, smul_smul,
      mul_left_comm ζ, hζ, mul_one]
    rw [add_comm, mul_comm ζ (2⁻¹ : ℂ)]
  · rw [symmetricTimeOrderedProduct_of_lt _ _ _ h, symmetricTimeOrderedProduct_of_gt _ _ _ h]

end SecondQuantization.Common
