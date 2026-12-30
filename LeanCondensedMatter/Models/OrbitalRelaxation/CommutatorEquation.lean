import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import LeanCondensedMatter.Math.RingTheory.Idempotents.Commutator
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Finite-width orbital commutator equation

At nonzero momentum, the commutator in the spherical model acts on the
four longitudinal/transverse blocks. Finite nonzero width keeps all
three denominators away from zero, even if the bands coincide.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open CartesianProjectors
open scoped Matrix

/-- The explicit unique fixed-momentum solution of the commutator
equation at nonzero scalar width. The source is independent input;
this is not a momentum-integrated relaxation law. -/
theorem t2g_commutator_equation_solution
    (t r ω Γ : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (hΓ : Γ ≠ 0)
    (X : Matrix (Fin 3) (Fin 3) ℂ) :
    let q := k ⬝ᵥ k
    let δ : ℂ := ↑(r * q)
    let Ω : ℂ := ω + (2 * Γ : ℂ) * Complex.I
    have _hq : (↑q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt dotProduct_self_eq_zero.mp hk)
    let P := (↑q : ℂ)⁻¹ • (transverse k).map Complex.ofReal
    let Q := 1 - P
    let H := (t2gHamiltonian t r k).map Complex.ofReal
    have _hw : Ω ≠ 0 := by
      intro h
      apply hΓ
      simpa [Ω, Complex.mul_im] using congrArg Complex.im h
    have _hm : Ω - δ ≠ 0 := by
      intro h
      apply hΓ
      simpa [Ω, δ, Complex.mul_im] using congrArg Complex.im h
    have _hp : Ω + δ ≠ 0 := by
      intro h
      apply hΓ
      simpa [Ω, δ, Complex.mul_im] using congrArg Complex.im h
    let Y := Ω⁻¹ • (P * X * P + Q * X * Q) +
      (Ω - δ)⁻¹ • (P * X * Q) + (Ω + δ)⁻¹ • (Q * X * P)
    Ω • Y - (H * Y - Y * H) = X ∧
      ∀ Z : Matrix (Fin 3) (Fin 3) ℂ, Ω • Z - (H * Z - Z * H) = X → Z = Y := by
  intro q δ Ω hq P Q H hw hm hp Y
  let M : OrbitalMatrix →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
  have hP : P * P = P := by
    change ((q : ℂ)⁻¹ • M (transverse k)) * ((q : ℂ)⁻¹ • M (transverse k)) =
      (q : ℂ)⁻¹ • M (transverse k)
    rw [smul_mul_assoc, mul_smul_comm, ← map_mul, transverse_mul_self,
      map_smul, ← Complex.coe_smul, inv_smul_smul₀ hq]
  have hH : M (t2gHamiltonian t r k) =
      (↑(t * q) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + δ • P := by
    rw [t2gHamiltonian, map_add, map_smul, map_smul, map_one, Complex.coe_smul,
      Complex.coe_smul]
    have hd : δ = (r : ℂ) * (q : ℂ) := Complex.ofReal_mul r q
    change (↑(t * q) : ℂ) • _ + (r : ℂ) • M (transverse k) =
      (↑(t * q) : ℂ) • _ + δ • ((↑q : ℂ)⁻¹ • M (transverse k))
    rw [hd, mul_smul, smul_inv_smul₀ hq]
  have ad (Z : Matrix (Fin 3) (Fin 3) ℂ) :
      M (t2gHamiltonian t r k) * Z - Z * M (t2gHamiltonian t r k) =
        δ • (P * Z - Z * P) := by
    rw [hH]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    module
  unfold Y H
  change Ω • _ - (M (t2gHamiltonian t r k) * _ - _ * M (t2gHamiltonian t r k)) = X ∧
    ∀ Z : Matrix (Fin 3) (Fin 3) ℂ,
      Ω • Z - (M (t2gHamiltonian t r k) * Z - Z * M (t2gHamiltonian t r k)) = X → _
  simp only [ad]
  exact Algebra.solve_smul_sub_commutator_of_idempotent P X hP Ω δ hw hm hp

end QuantumTheory.Models.OrbitalRelaxation
