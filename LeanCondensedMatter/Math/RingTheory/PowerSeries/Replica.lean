import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Moment
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Replica
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment
import Mathlib.RingTheory.PowerSeries.Derivative

set_option linter.style.header false

/-!
# Replica-count polynomials and finite-set connected expansions

At fixed perturbation order, the coefficient of a normalized power series raised to an integer
replica number is polynomial in that replica number.  The falling-factorial basis makes this
polynomial finite without introducing an analytic continuation in the replica count.
-/

open scoped BigOperators

namespace PowerSeries

variable {R : Type*} [Field R]

/-- At fixed perturbation order `m`, the polynomial dependence of the factorial-normalized
coefficient of `Z^n` on the replica number `n`.

The falling-factorial basis records the binomial expansion of `Z^n = (1 + (Z - 1))^n`. -/
noncomputable def replicaCoeffPolynomial (Z : PowerSeries R) (m : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C
        (((m.factorial : R) / (k.factorial : R)) * coeff m ((Z - 1) ^ k)) *
      descPochhammer R k

private theorem coeff_sub_one_pow_eq_zero_of_lt
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1) {m k : ℕ} (h : m < k) :
    coeff m ((Z - 1) ^ k) = 0 := by
  apply coeff_of_lt_order
  exact (ENat.natCast_lt_natCast.mpr h).trans_le
    (le_order_pow_of_constantCoeff_eq_zero k (by simp [hZ]))

/-- Evaluating the fixed-order replica polynomial at a natural replica number gives the
factorial-normalized coefficient of the corresponding power of the series. -/
theorem replicaCoeffPolynomial_eval_nat [CharZero R]
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1) (m n : ℕ) :
    (replicaCoeffPolynomial Z m).eval (n : R) =
      (m.factorial : R) * coeff m (Z ^ n) := by
  let U : PowerSeries R := Z - 1
  have hEval :
      (replicaCoeffPolynomial Z m).eval (n : R) =
        (m.factorial : R) *
          ∑ k ∈ Finset.range (m + 1),
            (n.choose k : R) * coeff m (U ^ k) := by
    rw [replicaCoeffPolynomial, Polynomial.eval_finsetSum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    change
      (((m.factorial : R) / (k.factorial : R)) * coeff m (U ^ k)) *
          ((k.factorial : R) * (n.choose k : R)) =
        (m.factorial : R) * ((n.choose k : R) * coeff m (U ^ k))
    have hkfac : (k.factorial : R) ≠ 0 :=
      Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hkfac]
  have hPow :
      coeff m (Z ^ n) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * coeff m (U ^ k) := by
    have hZU : Z = U + 1 := by
      simp [U]
    rw [hZU, add_pow]
    simp only [map_sum, one_pow, mul_one]
    apply Finset.sum_congr rfl
    intro k hk
    change coeff m (U ^ k * C (n.choose k : R)) =
      (n.choose k : R) * coeff m (U ^ k)
    rw [coeff_mul_C]
    ring
  have hTruncate :
      (∑ k ∈ Finset.range (m + 1),
          (n.choose k : R) * coeff m (U ^ k)) =
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * coeff m (U ^ k) := by
    rcases le_total n m with hnm | hmn
    · symm
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnm))
      intro k hkm hkn
      have hnk : n < k := by
        simp only [Finset.mem_range] at hkm hkn
        exact Nat.lt_of_not_ge fun hk =>
          hkn (Nat.lt_succ_of_le hk)
      rw [Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero, zero_mul]
    · apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn))
      intro k hkn hkm
      have hmk : m < k := by
        simp only [Finset.mem_range] at hkn hkm
        exact Nat.lt_of_not_ge fun hk =>
          hkm (Nat.lt_succ_of_le hk)
      rw [coeff_sub_one_pow_eq_zero_of_lt hZ hmk, mul_zero]
  rw [hEval, hTruncate, ← hPow]


private theorem coeff_one_descPochhammer_succ (k : ℕ) :
    (descPochhammer R (k + 1)).coeff 1 = (-1 : R) ^ k * (k.factorial : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [descPochhammer_succ_right]
      rw [← Polynomial.C_eq_natCast (R := R) (k + 1)]
      rw [show 1 = 0 + 1 by rfl, Polynomial.coeff_mul_X_sub_C]
      rw [Polynomial.coeff_zero_eq_eval_zero,
        descPochhammer_ne_zero_eval_zero (R := R) (Nat.succ_ne_zero k), ih]
      simp [Nat.factorial_succ, pow_succ]
      ring

private theorem inv_factorial_mul_coeff_one_descPochhammer [CharZero R] (k : ℕ) :
    (k.factorial : R)⁻¹ * (descPochhammer R k).coeff 1 =
      coeff k (log R) := by
  cases k with
  | zero => simp [Polynomial.coeff_one]
  | succ k =>
      rw [coeff_one_descPochhammer_succ, coeff_log]
      simp only [Nat.succ_ne_zero, ite_false]
      simp [Nat.factorial_succ, pow_succ, div_eq_mul_inv]
      have hkfac : (k.factorial : R) ≠ 0 :=
        Nat.cast_ne_zero.mpr k.factorial_ne_zero
      field_simp [hkfac]
      change (-1 : R) ^ k = algebraMap ℚ R ((-1 : ℚ) ^ k)
      rw [map_pow]
      simp

/-- The coefficient linear in the formal replica count is the factorial-normalized coefficient
of the formal logarithm. This is the algebraic replica identity, with no analytic continuation in
the replica number. -/
theorem replicaCoeffPolynomial_coeff_one [CharZero R]
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1) (m : ℕ) :
    (replicaCoeffPolynomial Z m).coeff 1 =
      (m.factorial : R) * coeff m (logOf Z) := by
  let U : PowerSeries R := Z - 1
  have hU : HasSubst U :=
    HasSubst.of_constantCoeff_zero' (by simp [U, hZ])
  have hLog :
      coeff m (logOf Z) =
        ∑ k ∈ Finset.range (m + 1), coeff k (log R) * coeff m (U ^ k) := by
    rw [logOf_eq, coeff_subst' hU]
    rw [finsum_eq_sum_of_support_subset (s := Finset.range (m + 1))]
    · simp only [smul_eq_mul]
    · intro k hk
      change coeff k (log R) • coeff m (U ^ k) ≠ 0 at hk
      apply Finset.mem_range.mpr
      by_contra hkm
      have hmk : m < k := Nat.succ_le_iff.mp (Nat.le_of_not_gt hkm)
      have hzero : coeff m (U ^ k) = 0 := by
        simpa [U] using coeff_sub_one_pow_eq_zero_of_lt hZ hmk
      exact hk (by simp [hzero])
  rw [replicaCoeffPolynomial, Polynomial.finsetSum_coeff, hLog, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Polynomial.coeff_C_mul]
  rw [← inv_factorial_mul_coeff_one_descPochhammer (R := R) k]
  have hkfac : (k.factorial : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hkfac]
  ring

end PowerSeries

/-!
## Replica bridge between formal power series and finite-set connected expansions

This file identifies the fixed-order power-series replica polynomial with the finite-set replica
polynomial under the forward moment relation.  The proof uses only distinguished-block recursion,
moment expansion, and Stirling multiplicities; it does not use cumulant inversion.
-/

open scoped BigOperators

namespace Combinatorics

open PowerSeries

variable {α R : Type*} [DecidableEq α] [Field R] [CharZero R]

private noncomputable def egfBlockCoeff (Z : PowerSeries R) (n k : ℕ) : R :=
  ((n.factorial : R) / (k.factorial : R)) * coeff n ((Z - 1) ^ k)

private theorem egfBlockCoeff_succ_succ
    (Z : PowerSeries R) (n k : ℕ) :
    egfBlockCoeff Z (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) *
          (((j + 1).factorial : R) * coeff (j + 1) Z) *
          egfBlockCoeff Z (n - j) k := by
  let U : PowerSeries R := Z - 1
  have hblock (m j : ℕ) :
      egfBlockCoeff Z m j = egfCoeff (U ^ j) m / (j.factorial : R) := by
    simp only [egfBlockCoeff, egfCoeff, U, div_eq_mul_inv]
    ring
  have hderiv := congrArg (fun f : PowerSeries R => egfCoeff f n)
    (PowerSeries.derivative_pow U (k + 1))
  change egfCoeff (PowerSeries.derivative (U ^ (k + 1))) n =
    egfCoeff (((k + 1 : ℕ) : PowerSeries R) * U ^ (k + 1 - 1) *
      PowerSeries.derivative U) n at hderiv
  rw [egfCoeff_derivative, Nat.add_sub_cancel] at hderiv
  rw [← map_natCast (PowerSeries.C : R →+* PowerSeries R) (k + 1),
    mul_assoc, egfCoeff_C_mul, mul_comm (U ^ k) (PowerSeries.derivative U),
    egfCoeff_mul] at hderiv
  have hdu : PowerSeries.derivative U = PowerSeries.derivative Z := by simp [U]
  rw [hdu] at hderiv
  simp_rw [egfCoeff_derivative] at hderiv
  have hk : ((k + 1 : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hfac : (k.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hcancel (x : R) :
      ((k + 1 : ℕ) : R) * x / ((k + 1).factorial : R) =
        x / (k.factorial : R) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hk, hfac]
  rw [hblock, hderiv, hcancel, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hblock]
  simp only [egfCoeff, div_eq_mul_inv]
  ring

/-- The falling-factorial coefficient in the power-series replica polynomial is the sum of
products of factorial-normalized moments over set partitions with the corresponding number of
blocks. -/
private theorem replicaCoeffPolynomial_descPochhammerCoeff_eq_fixedBlockMomentSum
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1)
    (s : Finset α) (k : ℕ) :
    (((s.card.factorial : R) / (k.factorial : R)) *
        coeff s.card ((Z - 1) ^ k)) =
      ∑ π : {π : Finpartition s // π.parts.card = k},
        Finpartition.partitionProduct
          (fun T : Finset α => (T.card.factorial : R) * coeff T.card Z) π.1 := by
  apply Finpartition.sum_partitionProduct_partsCard_eq_of_recurrence
    (fun n => (n.factorial : R) * coeff n Z) (egfBlockCoeff Z)
  · simp [egfBlockCoeff]
  · intro j
    simp [egfBlockCoeff, coeff_zero_eq_constantCoeff, hZ]
  · intro n
    simp [egfBlockCoeff]
  · exact egfBlockCoeff_succ_succ Z


/-- Under the forward finite-set moment relation, the fixed-order power-series replica polynomial
is exactly the finite-set replica polynomial.  This is the algebraic bridge between the two replica
constructions and uses no moment-cumulant inversion. -/
theorem replicaCoeffPolynomial_eq_replicaPolynomial
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1)
    (κ : Finset α → R) (s : Finset α)
    (hMoment : ∀ T : Finset α,
      (T.card.factorial : R) * coeff T.card Z =
        Finpartition.momentFromCumulant κ T) :
    PowerSeries.replicaCoeffPolynomial Z s.card =
      Finpartition.replicaPolynomial κ s := by
  classical
  rw [PowerSeries.replicaCoeffPolynomial,
    Finpartition.replicaPolynomial_eq_sum_descPochhammer_stirling]
  apply Finset.sum_congr rfl
  intro k hk
  have hmfun :
      (fun T : Finset α => (T.card.factorial : R) * coeff T.card Z) =
        Finpartition.momentFromCumulant κ := by
    funext T
    exact hMoment T
  have hcoeff :
      (((s.card.factorial : R) / (k.factorial : R)) *
          coeff s.card ((Z - 1) ^ k)) =
        ∑ ρ : Finpartition s,
          (Nat.stirlingSecond ρ.parts.card k : R) *
            Finpartition.partitionProduct κ ρ := by
    calc
      (((s.card.factorial : R) / (k.factorial : R)) *
          coeff s.card ((Z - 1) ^ k)) =
          ∑ π : {π : Finpartition s // π.parts.card = k},
            Finpartition.partitionProduct
              (fun T : Finset α => (T.card.factorial : R) * coeff T.card Z) π.1 :=
        replicaCoeffPolynomial_descPochhammerCoeff_eq_fixedBlockMomentSum hZ s k
      _ = ∑ π : {π : Finpartition s // π.parts.card = k},
            Finpartition.partitionProduct (Finpartition.momentFromCumulant κ) π.1 := by
              rw [hmfun]
      _ = ∑ ρ : Finpartition s,
            (Nat.stirlingSecond ρ.parts.card k : R) *
              Finpartition.partitionProduct κ ρ :=
        Finpartition.sum_partitionProduct_momentFromCumulant_partsCard_eq κ s k
  rw [hcoeff]


/-- Replica-method form of the generic formal linked-cluster theorem.  If the
factorial-normalized coefficients of a unit-constant formal power series are the object moments of
a multiplicative connected decomposition, then the factorial-normalized formal-log coefficient is
the connected contribution.  The proof factors through the equality of the two replica
polynomials, not through cumulant inversion. -/
theorem factorial_mul_coeff_logOf_eq_connectedContribution_replica
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1)
    {D : ConnectedDecomposition α} (W : MultiplicativeWeight D R)
    (hMoment :
      powerSeriesMomentSetFunction (α := α) Z hZ = W.normalizedObjectMoment)
    {s : Finset α} (hs : s ≠ ∅) :
    (s.card.factorial : R) * coeff s.card (logOf Z) =
      W.connectedContribution s := by
  have hMomentCoeff :
      ∀ T : Finset α, egfCoeff Z T.card = W.normalizedObjectMoment.val T :=
    fun T => congrArg (fun M : {f : Finset α → R // f ∅ = 1} => M.val T) hMoment
  have hpoly := congrArg (fun p : Polynomial R => p.coeff 1)
    (replicaCoeffPolynomial_eq_replicaPolynomial hZ W.connectedContribution s (fun T => by
      calc
        (T.card.factorial : R) * coeff T.card Z = W.objectMoment T := by
          simpa only [egfCoeff,
            MultiplicativeWeight.normalizedObjectMoment_apply] using hMomentCoeff T
        _ = Finpartition.momentFromCumulant W.connectedContribution T :=
          W.objectMoment_eq_momentFromCumulant T))
  rw [PowerSeries.replicaCoeffPolynomial_coeff_one hZ s.card,
    Finpartition.replicaPolynomial_coeff_one W.connectedContribution hs] at hpoly
  exact hpoly

end Combinatorics
