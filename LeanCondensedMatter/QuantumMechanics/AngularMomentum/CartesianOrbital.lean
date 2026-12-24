import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.QuantumTheory.Dynamics.OrbitDerivative
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Angular momentum from rotation generators

With the convention `U(t) = exp(-i t J / ℏ)`, angular momentum is
`i ℏ` times the infinitesimal rotation action. The same definition applies
to wavefunction evaluations, matrix entries, and differentiable vector
orbits. Differentiability is an explicit hypothesis; the totalized derivative
does not itself establish the existence of a physical generator.

The scaled derivative identities are imported from `OrbitDerivative`;
the commutator follows directly from bilinearity of matrix multiplication.
-/

namespace QuantumTheory

section Cartesian

open scoped Matrix
open Matrix

/-- Dimensionful angular momentum on the Cartesian vector representation. -/
noncomputable def cartesianAngularMomentum (ℏ : ℝ) (axis : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * (ℏ : ℂ)) • cartesianRotationGenerator axis

open scoped Matrix.Norms.L2Operator in
/-- The physical generator of the Cartesian exponential action. -/
theorem cartesianAngularMomentum_eq_rotationGenerator (ℏ : ℝ) (axis i j : Fin 3) :
    cartesianAngularMomentum ℏ axis i j =
      (Complex.I * (ℏ : ℂ)) • deriv (fun t => cartesianRotation axis t i j) 0 := by
  simp only [cartesianRotation_eq_exponential]
  exact (smul_deriv_exp ℏ (cartesianRotationGenerator (R := ℂ) axis)
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap).symm

/-- A radial envelope times a linear coordinate function, in any finite dimension. -/
def cartesianOrbitalFunction {n : Type*} [Fintype n]
    (radial : (n → ℂ) → ℂ) (c x : n → ℂ) : ℂ :=
  radial x * (c ⬝ᵥ x)

/-- Pullback of a radial-envelope linear function along a matrix induces the
transpose on its coefficients, in any finite dimension. -/
theorem cartesianOrbitalFunction_pullback {n : Type*} [Fintype n]
    (radial : (n → ℂ) → ℂ) (A : Matrix n n ℂ) (c x : n → ℂ)
    (hradial : radial (A.mulVec x) = radial x) :
    cartesianOrbitalFunction radial c (A.mulVec x) =
      cartesianOrbitalFunction radial (A.transpose.mulVec c) x := by
  unfold cartesianOrbitalFunction
  rw [hradial, dotProduct_comm (A.transpose.mulVec c) x, Matrix.dotProduct_transpose_mulVec]

/-- The vector rotation acts on the coefficients of the p-orbital subspace. -/
theorem cartesianOrbitalFunction_rotation (radial : (Fin 3 → ℂ) → ℂ)
    (axis : Fin 3) (t : ℝ) (c x : Fin 3 → ℂ)
    (hradial : radial ((cartesianRotation axis (-t)).mulVec x) = radial x) :
    cartesianOrbitalFunction radial c ((cartesianRotation axis (-t)).mulVec x) =
      cartesianOrbitalFunction radial ((cartesianRotation axis t).mulVec c) x := by
  simpa [cartesianRotation_transpose] using
    cartesianOrbitalFunction_pullback radial (cartesianRotation axis (-t)) c x hradial

/-- The physical Cartesian components inherit the cyclic rotation bracket. -/
theorem cartesianAngularMomentum_commutator (ℏ : ℝ) (axis : Fin 3) :
    cartesianAngularMomentum ℏ axis * cartesianAngularMomentum ℏ (axis + 1) -
      cartesianAngularMomentum ℏ (axis + 1) * cartesianAngularMomentum ℏ axis =
        (Complex.I * (ℏ : ℂ)) • cartesianAngularMomentum ℏ (axis + 2) := by
  unfold cartesianAngularMomentum
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    ← smul_sub, ← smul_sub, cartesianRotationGenerator_commutator]

/-- The dipole measures the imaginary part of the transverse coherence.
In particular, every real orbital density matrix has zero OAM. -/
theorem trace_mul_cartesianAngularMomentum {ρ : Matrix (Fin 3) (Fin 3) ℂ}
    (hρ : ρ.IsHermitian) (ℏ : ℝ) (axis : Fin 3) :
    (ρ * cartesianAngularMomentum ℏ axis).trace =
      ↑(2 * ℏ * (ρ (axis + 2) (axis + 1)).im) := by
  have hc := hρ.apply (axis + 1) (axis + 2)
  rw [Complex.star_def] at hc
  have hs := Complex.sub_conj (ρ (axis + 2) (axis + 1))
  rw [hc] at hs
  have hG : cartesianRotationGenerator (R := ℂ) axis =
      single (axis + 2) (axis + 1) 1 - single (axis + 1) (axis + 2) 1 := by
    ext i j
    fin_cases axis <;> fin_cases i <;> fin_cases j <;>
      simp [cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply]
  rw [trace_mul_comm, cartesianAngularMomentum, hG, Matrix.smul_mul, sub_mul, trace_smul,
    trace_sub, trace_single_mul, trace_single_mul, one_smul, one_smul, ← neg_sub, hs]
  apply Complex.ext <;> simp
  ring

/-- The dimensionless orbital observable on the real p_x,p_y plane is
the restriction of the full-angle vector rotation, not the spinor generator
of a half-angle rotation. -/
def planarOrbitalMatrix : InternalSpace.PauliMatrix :=
  fun i j => Complex.I * cartesianRotationGenerator (R := ℂ) 2 i.castSucc j.castSucc

/-- The full-angle restriction has the familiar Pauli-y matrix entries. -/
theorem planarOrbitalMatrix_eq_pauliY :
    planarOrbitalMatrix = InternalSpace.pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planarOrbitalMatrix, InternalSpace.pauliY, cartesianRotationGenerator,
      LinearMap.toMatrix'_apply, cross_apply]

theorem planarOrbitalMatrix_eq_rotationGenerator (i j : Fin 2) :
    planarOrbitalMatrix i j =
      (Complex.I * ((1 : ℝ) : ℂ)) • deriv (fun t => cartesianRotation 2 t i.castSucc j.castSucc) 0 := by
  rw [← cartesianAngularMomentum_eq_rotationGenerator]
  simp [planarOrbitalMatrix, cartesianAngularMomentum]

end Cartesian

end QuantumTheory
