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

/-- Scalar converting a commutator with the Hamiltonian into the Heisenberg derivative. -/
noncomputable def heisenbergScale (ℏ : ℝ) : ℂ :=
  Complex.I / (ℏ : ℂ)

/-- The Heisenberg derivation as a linear endomorphism of a complex associative algebra. -/
noncomputable def heisenbergDerivation
    (ℏ : ℝ) (h : 𝒜) :
    𝒜 →ₗ[ℂ] 𝒜 :=
  heisenbergScale ℏ • LieAlgebra.ad ℂ 𝒜 h

@[simp]
theorem heisenbergDerivation_apply
    (ℏ : ℝ) (h A : 𝒜) :
    heisenbergDerivation ℏ h A =
      heisenbergScale ℏ • ⁅h, A⁆ :=
  rfl

/-- The ordinary noncommutative Leibniz rule: the Heisenberg map is an inner derivation. -/
theorem heisenbergDerivation_mul (ℏ : ℝ) (h A B : 𝒜) :
    heisenbergDerivation ℏ h (A * B) =
      heisenbergDerivation ℏ h A * B + A * heisenbergDerivation ℏ h B := by
  simp only [heisenbergDerivation_apply, LieRing.of_associative_ring_bracket,
    smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- A conjugate-linear ring map reverses the sign of the Heisenberg derivation.
Multiplication order is unchanged; the sign comes only from conjugating `i / ℏ`. -/
theorem map_heisenbergDerivation_conj
    {B : Type*} [Ring B] [Algebra ℂ B] (f : 𝒜 →+* B)
    (hf : ∀ (c : ℂ) (A : 𝒜), f (c • A) = star c • f A) (ℏ : ℝ) (H A : 𝒜) :
    f (heisenbergDerivation ℏ H A) = -heisenbergDerivation ℏ (f H) (f A) := by
  have hscale : star (heisenbergScale ℏ) = -heisenbergScale ℏ := by
    change starRingEnd ℂ (Complex.I / (ℏ : ℂ)) = -(Complex.I / (ℏ : ℂ))
    rw [map_div₀, Complex.conj_I, Complex.conj_ofReal, neg_div]
  simp only [heisenbergDerivation_apply, LieRing.of_associative_ring_bracket, hf,
    hscale, map_sub, map_mul, neg_smul]

/-- The mixed second Heisenberg commutators agree when the two displacements commute.
This is a Jacobi identity and requires no stationarity or response-limit assumption. -/
theorem heisenbergDerivation_swap_of_commute (ℏ : ℝ) (H X Y : 𝒜) (hXY : Commute X Y) :
    heisenbergDerivation ℏ (heisenbergDerivation ℏ H X) Y =
      heisenbergDerivation ℏ (heisenbergDerivation ℏ H Y) X := by
  have h : ⁅⁅H, X⁆, Y⁆ = ⁅⁅H, Y⁆, X⁆ := by
    rw [lie_lie H X Y, commute_iff_lie_eq.mp hXY, lie_zero, zero_sub, lie_skew]
  simp only [heisenbergDerivation_apply, smul_lie, h]

end QuantumTheory.ConservationLaw
