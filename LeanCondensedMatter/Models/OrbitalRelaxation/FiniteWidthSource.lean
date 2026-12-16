import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import LeanCondensedMatter.Models.OrbitalRelaxation.Resolvent
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Finite-width orbital source

For a scalar retarded/advanced pair at one momentum, the source
`X Gᴬ - Gᴿ X` separates into a longitudinal spectral weight and two
transverse-projector corrections. No on-shell limit or relaxation closure
is assumed.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open CartesianProjectors
open scoped Matrix

/-- The finite-width source in the spherical orbital model. The scalar
term has the longitudinal energy; transverse corrections vanish on the
complement of the transverse projector. -/
theorem mul_advanced_sub_retarded_mul_t2gHamiltonian
    (t r ε Γ : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (hΓ : Γ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    let q := k ⬝ᵥ k
    let P := (↑q : ℂ)⁻¹ • (transverse k).map Complex.ofReal
    let H := (t2gHamiltonian t r k).map Complex.ofReal
    let zR : ℂ := ε + (Γ : ℂ) * Complex.I
    let zA : ℂ := ε - (Γ : ℂ) * Complex.I
    X * resolvent H zA - resolvent H zR * X =
      (2 * Complex.I * (Lorentzian.spectralKernel (ε - t * q) Γ : ℂ)) • X +
        ((zA - ↑((t + r) * q))⁻¹ - (zA - ↑(t * q))⁻¹) • (X * P) -
        ((zR - ↑((t + r) * q))⁻¹ - (zR - ↑(t * q))⁻¹) • (P * X) := by
  let q := k ⬝ᵥ k
  let P := (↑q : ℂ)⁻¹ • (transverse k).map Complex.ofReal
  let Q := (↑q : ℂ)⁻¹ • (Matrix.vecMulVec k k).map Complex.ofReal
  let zR : ℂ := ε + (Γ : ℂ) * Complex.I
  let zA : ℂ := ε - (Γ : ℂ) * Complex.I
  have hR (e : ℝ) : zR - ↑e ≠ 0 := by
    intro h
    apply hΓ
    simpa [zR, Complex.mul_im] using congrArg Complex.im h
  have hA (e : ℝ) : zA - ↑e ≠ 0 := by
    intro h
    apply hΓ
    simpa [zA, Complex.mul_im] using congrArg Complex.im h
  have hQP : Q + P = 1 := by
    let M : OrbitalMatrix →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
    change (↑q : ℂ)⁻¹ • M (Matrix.vecMulVec k k) +
      (↑q : ℂ)⁻¹ • M (transverse k) = 1
    rw [← smul_add, ← map_add, outer_add_transverse, map_smul, map_one, ← Complex.coe_smul]
    exact inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr (mt dotProduct_self_eq_zero.mp hk)) _
  have hs := Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel (ε - t * q) Γ
  have he : (zA - ↑(t * q))⁻¹ - (zR - ↑(t * q))⁻¹ =
      2 * Complex.I * (Lorentzian.spectralKernel (ε - t * q) Γ : ℂ) := by
    have ha : zA - ↑(t * q) = (↑(ε - t * q) : ℂ) - (Γ : ℂ) * Complex.I := by
      dsimp [zA]; push_cast; ring
    have hr : zR - ↑(t * q) = (↑(ε - t * q) : ℂ) + (Γ : ℂ) * Complex.I := by
      dsimp [zR]; push_cast; ring
    rw [ha, hr, ← neg_sub, hs]
    ring
  have hG (z : ℂ) (ht : z - ↑(t * q) ≠ 0) (hr : z - ↑((t + r) * q) ≠ 0) :
      resolvent ((t2gHamiltonian t r k).map Complex.ofReal) z =
        (z - ↑(t * q))⁻¹ • Q + (z - ↑((t + r) * q))⁻¹ • P := by
    rw [resolvent_t2gHamiltonian_eq_projectors t r hk z ht hr, smul_add,
      smul_comm (↑q : ℂ)⁻¹ ((z - ↑(t * q))⁻¹),
      smul_comm (↑q : ℂ)⁻¹ ((z - ↑((t + r) * q))⁻¹)]
  change X * resolvent _ zA - resolvent _ zR * X = _ + _ • (X * P) - _ • (P * X)
  rw [hG zA (hA _) (hA _), hG zR (hR _) (hR _), eq_sub_of_add_eq hQP, ← he]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul]
  module

end QuantumTheory.Models.OrbitalRelaxation
