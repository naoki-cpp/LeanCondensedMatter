module

public import Mathlib.RingTheory.Idempotents
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option linter.style.header false

/-!
# Weighted sums of eigenoperators and orthogonal idempotents

Finite algebraic diagonal-action and orthogonality identities, independent of operator topology.
-/

namespace Algebra

/-- A finite family of diagonal action identities gives a right inverse when the
corresponding projectors resolve the identity and all eigenvalues are nonzero. -/
theorem mul_sum_inv_smul_eq_one_of_diagonal_action
    {K A ι : Type*} [Field K] [Semiring A] [Algebra K A] [Fintype ι]
    (S : A) (P : ι → A) (d : ι → K)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, S * P i = d i • P i)
    (hne : ∀ i, d i ≠ 0) :
    S * (∑ i, (d i)⁻¹ • P i) = 1 := by
  simpa only [Finset.mul_sum, mul_smul_comm, haction, inv_smul_smul₀ (hne _)] using hcomplete

/-- Squaring a finite linear combination of orthogonal idempotents squares its coefficients. -/
theorem sum_smul_sq_of_orthogonalIdempotents
    {K A ι : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Fintype ι]
    (P : ι → A) (hP : OrthogonalIdempotents P) (c : ι → K) :
    (∑ i, c i • P i) ^ 2 = ∑ i, c i ^ 2 • P i := by
  classical
  simp [pow_two, Finset.sum_mul, Finset.mul_sum, smul_smul, hP.mul_eq]

/-- A finite identity resolution with diagonal action determines the algebraic resolvent.
No orthogonality, topology or inner product is required. -/
theorem resolvent_eq_sum_inv_smul_of_diagonal_action
    {K A ι : Type*} [Field K] [Ring A] [Algebra K A] [Fintype ι]
    (a : A) (P : ι → A) (d : ι → K)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, a * P i = d i • P i)
    (z : K) (hz : z ∉ spectrum K a) (hne : ∀ i, z - d i ≠ 0) :
    resolvent a z = ∑ i, (z - d i)⁻¹ • P i := by
  have hres : z ∈ resolventSet K a := spectrum.notMem_iff.mp hz
  rw [spectrum.resolvent_eq hres]
  apply left_inv_eq_right_inv hres.val_inv_mul
  apply mul_sum_inv_smul_eq_one_of_diagonal_action
    (algebraMap K A z - a) P (fun i => z - d i) hcomplete
  · intro i
    rw [sub_mul, haction i]
    simp [Algebra.algebraMap_eq_smul_one, sub_smul]
  · exact hne

/-- A weighted sum of orthogonal idempotents acts diagonally on each idempotent. -/
theorem sum_smul_mul_of_orthogonalIdempotents
    {K A ι : Type*} [CommSemiring K] [Semiring A] [Algebra K A] [Fintype ι]
    (P : ι → A) (hP : OrthogonalIdempotents P) (c : ι → K) (j : ι) :
    (∑ i, c i • P i) * P j = c j • P j := by
  classical
  simp [Finset.sum_mul, hP.mul_eq]

/-- Resolvent of a scalar shift of a scaled idempotent. Dividing by the
scale is unnecessary. If `s = 0` and `X ≠ 0`, the square-zero correction
contains a second inverse power of `z - a`. -/
theorem resolvent_smul_one_add_of_mul_self_eq_smul
    {K A : Type*} [Field K] [Ring A] [Algebra K A] {X : A} {s : K}
    (hX : X * X = s • X) (a z : K) (h₀ : z - a ≠ 0) (h₁ : z - a - s ≠ 0) :
    z ∈ resolventSet K (a • (1 : A) + X) ∧
      resolvent (a • (1 : A) + X) z =
        (z - a)⁻¹ • ((1 : A) + (z - a - s)⁻¹ • X) := by
  let G := (z - a)⁻¹ • ((1 : A) + (z - a - s)⁻¹ • X)
  let D := algebraMap K A z - (a • (1 : A) + X)
  have hD : D = (z - a) • (1 : A) - X := by
    rw [sub_smul, sub_sub]; exact congrArg (· - _) (algebraMap_eq_smul_one z)
  have hr : D * G = 1 := by
    have h : D * X = (z - a - s) • X := by
      rw [hD, sub_mul, smul_mul_assoc, one_mul, hX, sub_smul (z - a)]
    unfold G
    rw [mul_smul_comm, mul_add, mul_one, mul_smul_comm, h, inv_smul_smul₀ h₁,
      hD, sub_add_cancel, inv_smul_smul₀ h₀]
  have hc : Commute D G := by
    rw [hD]
    apply Commute.sub_left ((Commute.one_left G).smul_left _)
    exact ((Commute.one_right X).add_right ((Commute.refl X).smul_right _)).smul_right _
  have hz := spectrum.mem_resolventSet_of_left_right_inverse
    (a := a • (1 : A) + X) (r := z) hr (hc.eq.symm.trans hr)
  exact ⟨hz, (spectrum.resolvent_eq hz).trans (left_inv_eq_right_inv hz.val_inv_mul hr)⟩

end Algebra
