module

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Algebra.Basic

public section

set_option linter.style.header false

/-!
# Quadratic normalization and signed projectors in algebras over fields

An element whose square is a nonzero scalar square times the identity
becomes an involution when normalized by that scalar. Its signed half-sums are
idempotents when two is invertible, and diagonalize scalar shifts of the original element.
-/

namespace Algebra

/-- A signed normalization of a quadratic element is an involution. -/
theorem signed_normalization_mul_self
    {K A : Type*} [Field K] [Semiring A] [Algebra K A]
    (H : A) (E s : K) (hE : E ≠ 0)
    (hquad : H * H = E ^ 2 • (1 : A)) (hs : s ^ 2 = 1) :
    ((s / E) • H) * ((s / E) • H) = 1 := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hquad, smul_smul]
  have hc : (s / E) * (s / E) * E ^ 2 = 1 := by
    calc
      _ = s ^ 2 := by field_simp [hE]
      _ = 1 := hs
  rw [hc, one_smul]

section Projectors

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

private theorem involution_mul_half_sum (Q : A) (hQ : Q * Q = 1) :
    Q * ((1 / 2 : K) • ((1 : A) + Q)) = (1 / 2 : K) • ((1 : A) + Q) := by
  rw [mul_smul_comm, mul_add, mul_one, hQ, add_comm Q 1]

/-- A scalar shift acts on the signed half-sum by `ε + s E`.
In characteristic two the half-sum is zero by total division; its interpretation
as part of a resolution of the identity requires `2 ≠ 0`. -/
theorem quadratic_shift_mul_signed_half_sum
    (H : A) (E ε s : K) (hE : E ≠ 0)
    (hquad : H * H = E ^ 2 • (1 : A))
    (hs : s ^ 2 = 1) :
    (ε • (1 : A) + H) *
        ((1 / 2 : K) • ((1 : A) + (s / E) • H)) =
      (ε + s * E) •
        ((1 / 2 : K) • ((1 : A) + (s / E) • H)) := by
  let Q := (s / E) • H
  have hQ : Q * Q = 1 := signed_normalization_mul_self H E s hE hquad hs
  have hH : H = (s * E) • Q := by
    unfold Q
    rw [smul_smul, mul_assoc, mul_div_cancel₀ _ hE, ← sq, hs, one_smul]
  change (ε • (1 : A) + H) * ((1 / 2 : K) • ((1 : A) + Q)) =
    (ε + s * E) • ((1 / 2 : K) • ((1 : A) + Q))
  rw [add_mul, smul_mul_assoc, one_mul, hH, smul_mul_assoc,
    involution_mul_half_sum Q hQ, ← add_smul]

variable [NeZero (2 : K)]

private theorem half_add_half_eq_one : (1 / 2 : K) + 1 / 2 = 1 := by
  rw [← add_div, one_add_one_eq_two, div_self (NeZero.ne (2 : K))]

/-- The half-sum of an involution and the identity is idempotent. -/
theorem involution_half_sum_isIdempotent (Q : A) (hQ : Q * Q = 1) :
    IsIdempotentElem ((1 / 2 : K) • ((1 : A) + Q)) := by
  rw [IsIdempotentElem, smul_mul_assoc, add_mul, one_mul,
    involution_mul_half_sum Q hQ, smul_add, ← add_smul, half_add_half_eq_one, one_smul]

/-- The complementary half-sums resolve the identity for any algebra element. -/
theorem half_sum_add_neg (Q : A) :
    (1 / 2 : K) • ((1 : A) + Q) + (1 / 2 : K) • ((1 : A) + -Q) = 1 := by
  rw [← smul_add, show (1 + Q) + (1 + -Q) = (1 : A) + 1 by abel,
    smul_add, ← add_smul, half_add_half_eq_one, one_smul]

/-- Half-sums of pairwise opposite involutions form a complete orthogonal family
whenever they resolve the identity. -/
theorem involution_half_sums_completeOrthogonalIdempotents
    {ι : Type*} [Fintype ι] (Q : ι → A)
    (hQ : ∀ i, Q i * Q i = 1)
    (hopp : ∀ i j, i ≠ j → Q j = -Q i)
    (hcomplete : ∑ i, (1 / 2 : K) • ((1 : A) + Q i) = 1) :
    CompleteOrthogonalIdempotents (fun i => (1 / 2 : K) • ((1 : A) + Q i)) := by
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr ⟨?_, hcomplete⟩
  intro i j hij
  have hi := involution_half_sum_isIdempotent (K := K) (Q i) (hQ i)
  have hj : (1 / 2 : K) • ((1 : A) + Q j) =
      1 - (1 / 2 : K) • ((1 : A) + Q i) :=
    eq_sub_of_add_eq' (by rw [hopp i j hij]; exact half_sum_add_neg (K := K) (Q i))
  change ((1 / 2 : K) • ((1 : A) + Q i)) * ((1 / 2 : K) • ((1 : A) + Q j)) = 0
  rw [hj]
  exact hi.mul_one_sub_self

end Projectors

end Algebra
