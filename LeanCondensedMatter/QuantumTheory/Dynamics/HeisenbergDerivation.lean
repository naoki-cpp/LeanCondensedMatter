import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Algebraic Heisenberg derivation

The Hamiltonian commutator defines an inner derivation independently of the
representation, bounded time evolution, or any transport law.
-/

namespace QuantumTheory.ConservationLaw

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Scalar converting a commutator with the Hamiltonian into the Heisenberg derivative at nonzero ℏ. -/
noncomputable def heisenbergScale (ℏ : ℝ) [_hbar_ne : NeZero ℏ] : ℂ :=
  Complex.I / (ℏ : ℂ)

/-- The Heisenberg derivation as a linear endomorphism of a complex associative algebra. -/
noncomputable def heisenbergDerivation
    (ℏ : ℝ) [_hbar_ne : NeZero ℏ] (h : 𝒜) :
    𝒜 →ₗ[ℂ] 𝒜 :=
  heisenbergScale ℏ • LieAlgebra.ad ℂ 𝒜 h

@[simp]
theorem heisenbergDerivation_apply
    (ℏ : ℝ) [_hbar_ne : NeZero ℏ] (h A : 𝒜) :
    heisenbergDerivation ℏ h A =
      heisenbergScale ℏ • ⁅h, A⁆ :=
  rfl

/-- The ordinary noncommutative Leibniz rule: the Heisenberg map is an inner derivation. -/
theorem heisenbergDerivation_mul (ℏ : ℝ) [_hbar_ne : NeZero ℏ] (h A B : 𝒜) :
    heisenbergDerivation ℏ h (A * B) =
      heisenbergDerivation ℏ h A * B + A * heisenbergDerivation ℏ h B := by
  simp only [heisenbergDerivation_apply, LieRing.of_associative_ring_bracket,
    smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- The mixed second Heisenberg commutators agree when the two displacements commute.
This is a Jacobi identity and requires no stationarity or response-limit assumption. -/
theorem heisenbergDerivation_swap_of_commute (ℏ : ℝ) [_hbar_ne : NeZero ℏ] (H X Y : 𝒜) (hXY : Commute X Y) :
    heisenbergDerivation ℏ (heisenbergDerivation ℏ H X) Y =
      heisenbergDerivation ℏ (heisenbergDerivation ℏ H Y) X := by
  have h : ⁅⁅H, X⁆, Y⁆ = ⁅⁅H, Y⁆, X⁆ := by
    rw [lie_lie H X Y, commute_iff_lie_eq.mp hXY, lie_zero, zero_sub, lie_skew]
  simp only [heisenbergDerivation_apply, smul_lie, h]

end QuantumTheory.ConservationLaw
