import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import LeanCondensedMatter.Math.RingTheory.Idempotents.WeightedSum
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Spherical orbital Green function

The inverse in Manchon et al., arXiv:2512.06355v1, Eq. (4), is algebraic at
each fixed momentum. Its trace counts one longitudinal and two transverse
states. At zero momentum or zero splitting the matrix is scalar and only a
single pole remains. No self-energy, momentum integration or boundary limit
is assumed.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open scoped Matrix
open CartesianProjectors

/-- The spherical `t₂g` resolvent off the two band energies, without dividing
by the squared momentum. This form also holds at the origin and at zero
splitting. It is a finite algebraic identity, not a boundary-value limit. -/
theorem resolvent_t2gHamiltonian (t r : ℝ) (k : Fin 3 → ℝ) (z : ℂ)
    (ht : z - ↑(t * (k ⬝ᵥ k)) ≠ 0) (hr : z - ↑((t + r) * (k ⬝ᵥ k)) ≠ 0) :
    let H := (t2gHamiltonian t r k).map Complex.ofReal
    z ∈ resolventSet ℂ H ∧ resolvent H z =
      (z - ↑(t * (k ⬝ᵥ k)))⁻¹ • (1 + (z - ↑((t + r) * (k ⬝ᵥ k)))⁻¹ •
        (r • transverse k).map Complex.ofReal) := by
  let M : OrbitalMatrix →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
  have h : M (r • transverse k) * M (r • transverse k) =
      ((r * (k ⬝ᵥ k) : ℝ) : ℂ) • M (r • transverse k) := by
    rw [← map_mul, Complex.coe_smul, ← map_smul, smul_mul_assoc,
      mul_smul_comm, transverse_mul_self, smul_smul, smul_smul, smul_smul, mul_right_comm]
  have he : z - ↑((t + r) * (k ⬝ᵥ k)) = z - ↑(t * (k ⬝ᵥ k)) - ↑(r * (k ⬝ᵥ k)) := by
    rw [add_mul, Complex.ofReal_add, sub_add_eq_sub_sub]
  rw [he] at hr
  have hH : (t2gHamiltonian t r k).map Complex.ofReal =
      ((t * (k ⬝ᵥ k) : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) + M (r • transverse k) := by
    change M (t2gHamiltonian t r k) = _
    rw [t2gHamiltonian, map_add, map_smul, map_one, Complex.coe_smul]
  simp only [hH, he]
  exact Algebra.resolvent_smul_one_add_of_mul_self_eq_smul h _ z ht hr

/-- For nonzero momentum, the longitudinal and transverse contributions
carry the two denominators of Manchon et al., arXiv:2512.06355v1, Eq. (4).
The complex parameter may be on either side of the real axis. -/
theorem resolvent_t2gHamiltonian_eq_projectors (t r : ℝ) {k : Fin 3 → ℝ} (hk : k ≠ 0) (z : ℂ)
    (ht : z - ↑(t * (k ⬝ᵥ k)) ≠ 0) (hr : z - ↑((t + r) * (k ⬝ᵥ k)) ≠ 0) :
    resolvent ((t2gHamiltonian t r k).map Complex.ofReal) z =
      ((k ⬝ᵥ k : ℝ) : ℂ)⁻¹ •
        ((z - ↑(t * (k ⬝ᵥ k)))⁻¹ • (Matrix.vecMulVec k k).map Complex.ofReal +
         (z - ↑((t + r) * (k ⬝ᵥ k)))⁻¹ • (transverse k).map Complex.ofReal) := by
  let M : OrbitalMatrix →ₐ[ℝ] Matrix (Fin 3) (Fin 3) ℂ := (Algebra.ofId ℝ ℂ).mapMatrix
  let q : ℂ := ↑(k ⬝ᵥ k)
  let u : ℂ := z - ↑(t * (k ⬝ᵥ k))
  let v : ℂ := z - ↑((t + r) * (k ⬝ᵥ k))
  have hsum : M (Matrix.vecMulVec k k) + M (transverse k) = q • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [← map_add, outer_add_transverse, map_smul, map_one]
    exact (Complex.coe_smul _ _).symm
  have hdiff : q * (u⁻¹ * (v⁻¹ * ↑r)) = v⁻¹ - u⁻¹ := by
    have he : u - v = ↑r * q := by dsimp [u, v, q]; push_cast; ring
    rw [inv_sub_inv' hr ht, he]
    ring
  rw [(resolvent_t2gHamiltonian t r k z ht hr).2]
  apply (eq_inv_smul_iff₀ (Complex.ofReal_ne_zero.mpr (mt dotProduct_self_eq_zero.mp hk))).mpr
  change q • (u⁻¹ • (1 + v⁻¹ • M (r • transverse k))) =
    u⁻¹ • M (Matrix.vecMulVec k k) + v⁻¹ • M (transverse k)
  rw [map_smul, ← Complex.coe_smul, smul_add, smul_add, smul_comm q u⁻¹, ← hsum, smul_add,
    smul_smul v⁻¹, smul_smul u⁻¹, smul_smul q, hdiff, sub_smul]
  abel

/-- The longitudinal and transverse weights in the trace are one and two.
The formula includes coincident energies, even at zero momentum. -/
theorem trace_resolvent_t2gHamiltonian (t r : ℝ) (k : Fin 3 → ℝ) (z : ℂ)
    (ht : z - ↑(t * (k ⬝ᵥ k)) ≠ 0) (hr : z - ↑((t + r) * (k ⬝ᵥ k)) ≠ 0) :
    Matrix.trace (resolvent ((t2gHamiltonian t r k).map Complex.ofReal) z) =
      (z - ↑(t * (k ⬝ᵥ k)))⁻¹ + 2 * (z - ↑((t + r) * (k ⬝ᵥ k)))⁻¹ := by
  have htr : Matrix.trace ((r • transverse k).map Complex.ofReal) =
      (2 : ℂ) * ↑r * ↑(k ⬝ᵥ k) := by
    change Matrix.trace ((r • transverse k).map Complex.ofRealHom) = _
    rw [← AddMonoidHom.map_trace, Matrix.trace_smul, transverse, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_one, Matrix.trace_vecMulVec]
    simp [smul_eq_mul]
    ring
  have he : z - ↑(t * (k ⬝ᵥ k)) - (z - ↑((t + r) * (k ⬝ᵥ k))) =
      (r : ℂ) * ↑(k ⬝ᵥ k) := by push_cast; ring
  have hdiff := inv_sub_inv' hr ht
  rw [he] at hdiff
  rw [(resolvent_t2gHamiltonian t r k z ht hr).2, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_one, Matrix.trace_smul, htr]
  simp only [smul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]
  linear_combination -2 * hdiff

end QuantumTheory.Models.OrbitalRelaxation
