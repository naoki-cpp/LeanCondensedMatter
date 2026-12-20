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

/-- Oriented weak flux: the current paired with the test derivative, minus its
weighted boundary contribution. -/
def intervalWeakFlux (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    (test testDerivative : ℝ → E) (current : ℝ → F) : G :=
  (∫ x in a..b, B (testDerivative x) (current x)) -
    (B (test b) (current b) - B (test a) (current a))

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
      intervalWeakFlux B a b test testDerivative current := by
  have hsum := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => B.hasDerivAt_of_bilinear (fun _ => htest x hx) (fun _ => hcurrent x hx))
    (hcurrentPair.add htestPair)
  rw [intervalIntegral.integral_add hcurrentPair htestPair] at hsum
  have hdensity : (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
      ∫ x in a..b, -(B (test x) (currentDerivative x)) :=
    intervalIntegral.integral_congr fun x hx => by
      rw [eq_neg_of_add_eq_zero_left (hcontinuity x hx), map_neg]
  rw [intervalWeakFlux, hdensity, intervalIntegral.integral_neg, ← hsum]
  abel

/-- Strict support gives zero weighted boundary values and localizes the spatial
weak flux. The current itself need not vanish at either endpoint. -/
theorem intervalWeakFlux_eq_integral_of_tsupport_subset_Ioo
    (B : E →L[ℝ] F →L[ℝ] G) {a b : ℝ} {test : ℝ → E} {current : ℝ → F}
    (h : tsupport test ⊆ Ioo a b) :
    intervalWeakFlux B a b test (deriv test) current = ∫ x, B (deriv test x) (current x) := by
  have hz {x} (hx : x ∉ Ioo a b) : test x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => hx (h hx')
  simpa [intervalWeakFlux, hz left_notMem_Ioo, hz right_notMem_Ioo] using
    integral_pairing_eq_integral_of_tsupport_subset_Ioo
      (g := current) (fun x y => B x y) (by simp) (tsupport_deriv_subset.trans h)

/-- A strict support window removes the boundary term and identifies a weak interval
balance for any continuous bilinear pairing with the corresponding full-line identity. -/
theorem weak_continuity_wholeSpace_of_interval
    (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    {test : ℝ → E} {current densityTimeDerivative : ℝ → F}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (hInterval :
      (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
        intervalWeakFlux B a b test (deriv test) current) :
    (∫ x, B (test x) (densityTimeDerivative x)) =
      ∫ x, B (deriv test x) (current x) := by
  simpa only [integral_pairing_eq_integral_of_tsupport_subset_Ioo (fun x y => B x y) (by simp)
      htestSupport, intervalWeakFlux_eq_integral_of_tsupport_subset_Ioo B htestSupport]
    using hInterval

/-- A strict support window lifts a time derivative of an interval-smeared density
with weak boundary flux to the full-line derivative. The density need not arise
from a wavefunction or a particular evolution equation. -/
theorem hasDerivAt_weak_continuity_wholeSpace_of_interval
    (B : E →L[ℝ] F →L[ℝ] G) (a b t : ℝ)
    {test : ℝ → E} {density : ℝ → ℝ → F} {current : ℝ → F}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (hInterval : HasDerivAt
      (fun τ => ∫ x in a..b, B (test x) (density τ x))
      (intervalWeakFlux B a b test (deriv test) current) t) :
    HasDerivAt (fun τ => ∫ x, B (test x) (density τ x))
      (∫ x, B (deriv test x) (current x)) t := by
  simpa only [integral_pairing_eq_integral_of_tsupport_subset_Ioo (fun x y => B x y) (by simp)
      htestSupport, intervalWeakFlux_eq_integral_of_tsupport_subset_Ioo B htestSupport]
    using hInterval

end
end ConservationLaw
