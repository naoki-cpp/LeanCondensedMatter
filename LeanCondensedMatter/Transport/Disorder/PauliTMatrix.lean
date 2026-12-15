import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Transport.Disorder.TMatrix
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Scalar impurities in an axial two-band medium

For a supplied local Green matrix in the span of I and σ_z, the impurity shift has
two scalar eigenvalues. Their product, not a modulus square, controls invertibility.
-/

namespace QuantumTheory.Transport

open InternalSpace

/-- The guarded matrix equation Σ = n T in scalar and axial Pauli coordinates.
This is the algebra of Onoda, Sugimoto and Nagaosa, arXiv:0712.0210, (B1a–c);
both loop coefficients can be complex and no small-strength expansion is used. -/
theorem scalarImpuritySelfEnergy_pauliZ_iff
    (n u : ℝ) (g₀ gz s₀ sz : ℂ) :
    let G := g₀ • (1 : PauliMatrix) + gz • pauliZ
    let a := 1 - (u : ℂ) * g₀
    let b := (u : ℂ) * gz
    let D := a ^ 2 - b ^ 2
    (∃ h : IsUnit (1 - (u : ℂ) • G),
      s₀ • (1 : PauliMatrix) + sz • pauliZ = scalarImpuritySelfEnergy n u G h) ↔
      D ≠ 0 ∧ s₀ = n * (u : ℂ) * a / D ∧ sz = n * (u : ℂ) * b / D := by
  intro G a b D
  have hshift : 1 - (u : ℂ) • G = a • (1 : PauliMatrix) - b • pauliZ := by
    unfold G a b
    module
  have hunit : IsUnit (1 - (u : ℂ) • G) ↔ D ≠ 0 := by
    have hd : (a • (1 : PauliMatrix) - b • pauliZ).det = D := by
      simp [Matrix.det_fin_two, pauliZ, D]
      ring
    rw [hshift, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hd]
  have hchannels (h : IsUnit (1 - (u : ℂ) • G)) :
      scalarImpuritySelfEnergy n u G h =
        (n * (u : ℂ) * a / D) • (1 : PauliMatrix) +
          (n * (u : ℂ) * b / D) • pauliZ := by
    have hinv : (↑(h.unit⁻¹) : PauliMatrix) =
        D⁻¹ • (a • (1 : PauliMatrix) + b • pauliZ) := by
      apply left_inv_eq_right_inv h.val_inv_mul
      rw [hshift]
      simpa [D] using pauliShiftMatrix_mul_closedInverse a 0 0 b
        (by simpa [D] using hunit.mp h)
    rw [scalarImpuritySelfEnergy, scalarImpurityTMatrix, hinv, div_eq_mul_inv, div_eq_mul_inv]
    module
  constructor
  · rintro ⟨h, heq⟩
    rw [hchannels h] at heq
    have h₀ := congrArg (fun M : PauliMatrix => M 0 0) heq
    have h₁ := congrArg (fun M : PauliMatrix => M 1 1) heq
    simp [pauliZ] at h₀ h₁
    refine ⟨hunit.mp h, ?_, ?_⟩
    · linear_combination (h₀ + h₁) / 2
    · linear_combination (h₀ - h₁) / 2
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨hunit.mpr h, (hchannels (hunit.mpr h)).symm⟩

end QuantumTheory.Transport
