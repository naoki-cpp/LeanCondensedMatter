import LeanCondensedMatter.Math.RingTheory.PowerSeries.Moment
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Normalized
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment

set_option linter.style.header false

/-!
# Formal-log coefficients and finite-set cumulants

This file identifies the factorial-normalized coefficients of the formal logarithm of a normalized
power series with finite-set cumulants. The set-partition recursion used by the proof lives in the
pure combinatorics layer, while generic formal-log algebra lives in `RingTheory.PowerSeries`.
-/

open scoped BigOperators

namespace Combinatorics

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem momentFromCumulant_egfCoeff_logOf
    {α : Type*} [DecidableEq α] {Z : PowerSeries R}
    (hZ : PowerSeries.constantCoeff Z = 1) (s : Finset α) :
    Finpartition.momentFromCumulant
        (fun T : Finset α => egfCoeff (PowerSeries.logOf Z) T.card) s =
      egfCoeff Z s.card := by
  apply Finpartition.momentFromCumulant_eq_of_card_recurrence
  · simp [egfCoeff, PowerSeries.coeff_zero_eq_constantCoeff, hZ]
  · exact powerSeriesMomentCoeff_succ_recurrence hZ

/-- Factorial-normalized coefficients of `logOf Z` are the finite-set cumulants of the
factorial-normalized coefficients of `Z`. -/
theorem factorial_mul_coeff_logOf_eq_cumulantFromMoment
    {Z : PowerSeries R} (hZ : PowerSeries.constantCoeff Z = 1)
    {α : Type*} [DecidableEq α] {s : Finset α} (hs : s ≠ ∅) :
    (s.card.factorial : R) * PowerSeries.coeff s.card (PowerSeries.logOf Z) =
      Finpartition.cumulantFromMoment
        (fun T : Finset α =>
          (T.card.factorial : R) * PowerSeries.coeff T.card Z) s := by
  let κ : Finset α → R := fun T => egfCoeff (PowerSeries.logOf Z) T.card
  have hm :
      (fun T : Finset α => egfCoeff Z T.card) =
        Finpartition.momentFromCumulant κ := by
    funext T
    exact (momentFromCumulant_egfCoeff_logOf hZ T).symm
  change egfCoeff (PowerSeries.logOf Z) s.card = _
  change _ = Finpartition.cumulantFromMoment
    (fun T : Finset α => egfCoeff Z T.card) s
  rw [hm]
  exact (Finpartition.cumulantFromMoment_momentFromCumulant κ hs).symm

/-- If the factorial-normalized moments of a unit-constant formal power series are the normalized
object moments of a multiplicative connected decomposition, its formal-log coefficients are exactly
the connected-object contributions. -/
theorem factorial_mul_coeff_logOf_eq_connectedContribution
    {Z : PowerSeries R} (hZ : PowerSeries.constantCoeff Z = 1)
    {α : Type*} [DecidableEq α]
    {D : ConnectedDecomposition α} (W : MultiplicativeWeight D R)
    (hMoment :
      powerSeriesMomentSetFunction (α := α) Z hZ = W.normalizedObjectMoment)
    {s : Finset α} (hs : s ≠ ∅) :
    (s.card.factorial : R) * PowerSeries.coeff s.card (PowerSeries.logOf Z) =
      W.connectedContribution s := by
  calc
    (s.card.factorial : R) * PowerSeries.coeff s.card (PowerSeries.logOf Z) =
        (powerSeriesMomentSetFunction (α := α) Z hZ).cumulant s := by
      change (s.card.factorial : R) * PowerSeries.coeff s.card (PowerSeries.logOf Z) =
        Finpartition.cumulantFromMoment
          (fun T : Finset α => egfCoeff Z T.card) s
      exact factorial_mul_coeff_logOf_eq_cumulantFromMoment hZ hs
    _ = W.normalizedObjectMoment.cumulant s := by rw [hMoment]
    _ = W.connectedContribution s :=
      W.normalizedObjectMoment_cumulant_eq_connectedContribution hs

end Combinatorics
