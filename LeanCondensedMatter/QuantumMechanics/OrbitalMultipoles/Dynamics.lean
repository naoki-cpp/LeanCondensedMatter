import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumMechanics.OrbitalMultipoles.Decomposition
import LeanCondensedMatter.QuantumMechanics.OrbitalMultipoles.Quadrupole
import LeanCondensedMatter.QuantumTheory.Dynamics.HeisenbergDerivation
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.SkewAdjoint
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Coherent dynamics of orbital multipoles

For the spinless p-shell model and its coupled dipole and quadrupole
equations see Han, Lee and Kim, Phys. Rev. Lett. 128, 176601 (2022),
Eqs. (1)–(2).
-/

namespace QuantumTheory

open Matrix ConservationLaw
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Cartan bracket in Hermitian conventions. Transposing both inputs
fixes the dipole output and reverses the quadrupole output. Thus inputs
of like parity produce a dipole, and mixed parity produces a quadrupole. -/
theorem heisenbergDerivation_cartesianOrbitalMultipoles (ℏ : ℝ) [_hbar_ne : NeZero ℏ]
    {H A : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.IsHermitian) (hA : A.IsHermitian) :
    ∃! x, heisenbergDerivation ℏ H A = cartesianOrbitalMultipoles x ∧
      heisenbergDerivation ℏ Hᵀ Aᵀ = cartesianOrbitalMultipoles (x.1, -x.2) := by
  have h : (heisenbergDerivation ℏ H A).IsHermitian ∧
      (heisenbergDerivation ℏ H A).trace = 0 := by
    rw [heisenbergDerivation_apply, Ring.lie_def]
    constructor
    · rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_mul, hH.eq, hA.eq]
      simp [heisenbergScale, neg_div, neg_smul, ← smul_neg]
    · rw [trace_smul, trace_sub, trace_mul_comm, sub_self, smul_zero]
  obtain ⟨⟨l, q⟩, hx, hu⟩ := (isHermitian_trace_zero_iff_existsUnique_cartesianOrbitalMultipoles _).mp h
  refine ⟨(l, q), ⟨hx.symm, ?_⟩, fun y hy => hu y hy.1.symm⟩
  have ht : heisenbergDerivation ℏ Hᵀ Aᵀ = -(heisenbergDerivation ℏ H A)ᵀ := by
    rw [heisenbergDerivation_apply, heisenbergDerivation_apply, transpose_smul,
      Matrix.lie_transpose, ← smul_neg, lie_skew]
  rw [ht, ← hx, transpose_cartesianOrbitalMultipoles, ← map_neg]
  simp

/-- In a principal-axis basis, the dipole and the transverse OAP obey
the two coupled Heisenberg equations of Han et al. The frequency is the
signed energy splitting divided by ℏ (physically ℏ > 0). The factor of two
comes from the half-anticommutator in the definition of the quadrupole. -/
theorem heisenbergDerivation_diagonal_cartesianOrbital (ℏ : ℝ) [_hbar_ne : NeZero ℏ] (E : Fin 3 → ℝ)
    (axis : Fin 3) :
    let D := heisenbergDerivation ℏ (diagonal fun i => (E i : ℂ))
    let ω := (E (axis + 1) - E (axis + 2)) / ℏ
    let L := cartesianAngularMomentum 1 axis
    let Q := cartesianOrbitalQuadrupole (axis + 1) (axis + 2)
    D L = (-2 * ω) • Q ∧ D Q = (ω / 2) • L := by
  dsimp only
  constructor <;> ext i j <;> fin_cases axis <;> fin_cases i <;> fin_cases j <;>
    simp [heisenbergScale, Ring.lie_def, diagonal_mul, mul_diagonal,
      cartesianOrbitalQuadrupole, cartesianQuadrupoleDirection, cartesianAngularMomentum_eq,
      cartesianRotationGenerator, LinearMap.toMatrix'_apply, cross_apply, Complex.real_smul,
      div_eq_mul_inv, ← mul_assoc] <;> ring

end QuantumTheory
