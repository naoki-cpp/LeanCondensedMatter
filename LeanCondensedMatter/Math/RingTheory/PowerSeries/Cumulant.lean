import Mathlib.RingTheory.PowerSeries.Log
import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.RingTheory.PowerSeries.Normalization
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment

set_option linter.style.header false

/-!
# Classical cumulants and exponential generating functions

For `Z = ∑ mₙ Xⁿ/n!` with `m₀ = 1`, the coefficients `κₙ = n! [Xⁿ] log Z` are classical
cumulants (all set partitions). See Arizmendi–Hasebe–Lehner–Vargas, arXiv:1408.2977,
Theorem 2.5 (2.3), (2.10) and the generating-function identity after (2.12).
-/

namespace Combinatorics

open PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The factorial-normalized moment and formal-log coefficients satisfy the triangular
moment-cumulant recurrence. -/
theorem powerSeriesMomentCoeff_succ_recurrence {Z : PowerSeries R}
    (hZ : PowerSeries.constantCoeff Z = 1) (n : ℕ) :
    egfCoeff Z (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : R) * egfCoeff (PowerSeries.logOf Z) (k + 1) *
          egfCoeff Z (n - k) := by
  rw [← egfCoeff_derivative Z n, ← PowerSeries.derivative_logOf_mul hZ,
    egfCoeff_mul]
  simp only [egfCoeff_derivative]

/-- The EGF of the classical cumulants is the formal logarithm of the moment EGF. -/
theorem egfCoeff_logOf_eq_cumulantFromMoment
    {Z : PowerSeries R} (hZ : constantCoeff Z = 1)
    {α : Type*} [DecidableEq α] (s : Finset α) :
    egfCoeff (logOf Z) s.card =
      Finpartition.cumulantFromMoment (fun T : Finset α => egfCoeff Z T.card) s := by
  let κ : Finset α → R := fun T => egfCoeff (logOf Z) T.card
  have hκ : κ ∅ = 0 := by simp [κ, egfCoeff, coeff_zero_eq_constantCoeff, constantCoeff_logOf hZ]
  refine (congrFun (Finpartition.cumulantFromMoment_eq_of_moment_eq hκ ?_) s).symm
  intro T
  exact (Finpartition.momentFromCumulant_eq_of_card_recurrence (egfCoeff (logOf Z))
    (egfCoeff Z) (by simp [egfCoeff, coeff_zero_eq_constantCoeff, hZ])
    (powerSeriesMomentCoeff_succ_recurrence hZ) T).symm

/-- If the EGF coefficients are the object moments, the labelled connected contribution is
the EGF coefficient of the formal logarithm. -/
theorem factorial_mul_coeff_logOf_eq_connectedContribution
    {Z : PowerSeries R}
    {α : Type*} [DecidableEq α]
    {D : ConnectedDecomposition α} (W : MultiplicativeWeight D R)
    (hMoment : ∀ T : Finset α, egfCoeff Z T.card = W.objectMoment T)
    {s : Finset α} :
    (s.card.factorial : R) * PowerSeries.coeff s.card (PowerSeries.logOf Z) =
      W.connectedContribution s := by
  have hZ : constantCoeff Z = 1 := by
    simpa [egfCoeff, coeff_zero_eq_constantCoeff, W.objectMoment_eq_momentFromCumulant] using hMoment ∅
  refine (egfCoeff_logOf_eq_cumulantFromMoment hZ s).trans ?_
  rw [funext hMoment]
  exact W.cumulantFromMoment_objectMoment_eq_connectedContribution

end Combinatorics
