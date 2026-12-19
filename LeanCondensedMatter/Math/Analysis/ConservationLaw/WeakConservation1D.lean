import LeanCondensedMatter.Math.Analysis.Calculus.CompactSupportInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Generic one-dimensional weak conservation laws

This module derives interval weak balance identities from pointwise continuity equations
using continuous bilinear pairings, and whole-space identities from interval balances.
The compact-support integration lemmas live in
`Analysis.Calculus.CompactSupportInterval`.
-/

namespace ConservationLaw

noncomputable section

open MeasureTheory Set
open scoped Interval

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A pointwise conservation equation implies a weak balance for any continuous bilinear
pairing of test data with currents and density rates. Only the paired derivative terms need
to be interval integrable; neither the conservation equation outside the interval nor
multiplication on the spaces is required. -/
theorem weak_continuity_interval_of_pointwise
    [CompleteSpace G]
    (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    {test testDerivative : ℝ → E}
    {current currentDerivative densityTimeDerivative : ℝ → F}
    (hcontinuity : ∀ x ∈ [[a, b]], densityTimeDerivative x + currentDerivative x = 0)
    (htest : ∀ x ∈ [[a, b]], HasDerivAt test (testDerivative x) x)
    (hcurrent : ∀ x ∈ [[a, b]], HasDerivAt current (currentDerivative x) x)
    (htestPair : IntervalIntegrable (fun x => B (testDerivative x) (current x)) volume a b)
    (hcurrentPair : IntervalIntegrable (fun x => B (test x) (currentDerivative x)) volume a b) :
    (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
      (∫ x in a..b, B (testDerivative x) (current x)) -
        (B (test b) (current b) - B (test a) (current a)) := by
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => B.hasDerivAt_of_bilinear (fun _ => htest x hx) (fun _ => hcurrent x hx))
    (hcurrentPair.add htestPair)
  rw [intervalIntegral.integral_add hcurrentPair htestPair] at hsum
  have hdensity : (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
      ∫ x in a..b, -(B (test x) (currentDerivative x)) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [eq_neg_of_add_eq_zero_left (hcontinuity x hx), map_neg]
  rw [hdensity, intervalIntegral.integral_neg, ← hsum]
  abel

/-- A strict support window removes the boundary term and identifies a weak interval
balance for any continuous bilinear pairing with the corresponding full-line identity. -/
theorem weak_continuity_wholeSpace_of_interval
    (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    {test : ℝ → E} {current densityTimeDerivative : ℝ → F}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (hInterval :
      (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
        (∫ x in a..b, B (deriv test x) (current x)) -
          (B (test b) (current b) - B (test a) (current a))) :
    (∫ x, B (test x) (densityTimeDerivative x)) =
      ∫ x, B (deriv test x) (current x) := by
  have ha : test a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl a (htestSupport h).1)
  have hb : test b = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl b (htestSupport h).2)
  have hzero (y : F) : B 0 y = 0 := by simp
  rw [MeasureTheory.integral_pairing_eq_integral_of_tsupport_subset_Ioo
        (fun x y => B x y) hzero htestSupport,
      MeasureTheory.integral_pairing_eq_integral_of_tsupport_subset_Ioo
        (fun x y => B x y) hzero (tsupport_deriv_subset.trans htestSupport)] at hInterval
  simpa [ha, hb, hzero] using hInterval

/-- A strict support window lifts a time derivative of an interval-smeared density
with weak boundary flux to the full-line derivative. The density need not arise
from a wavefunction or a particular evolution equation. -/
theorem hasDerivAt_weak_continuity_wholeSpace_of_interval
    (B : E →L[ℝ] F →L[ℝ] G) (a b t : ℝ)
    {test : ℝ → E} {density : ℝ → ℝ → F} {current : ℝ → F}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (hInterval : HasDerivAt
      (fun τ => ∫ x in a..b, B (test x) (density τ x))
      ((∫ x in a..b, B (deriv test x) (current x)) -
        (B (test b) (current b) - B (test a) (current a))) t) :
    HasDerivAt (fun τ => ∫ x, B (test x) (density τ x))
      (∫ x, B (deriv test x) (current x)) t := by
  have hzero (y : F) : B 0 y = 0 := by simp
  simp_rw [MeasureTheory.integral_pairing_eq_integral_of_tsupport_subset_Ioo
      (fun x y => B x y) hzero htestSupport,
    MeasureTheory.integral_pairing_eq_integral_of_tsupport_subset_Ioo
      (fun x y => B x y) hzero (tsupport_deriv_subset.trans htestSupport)] at hInterval
  have ha : test a = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl a (htestSupport h).1)
  have hb : test b = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl b (htestSupport h).2)
  simpa [ha, hb, hzero] using hInterval

end
end ConservationLaw
