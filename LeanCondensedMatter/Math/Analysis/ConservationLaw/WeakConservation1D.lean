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

/-- An interval-integrable pairing is integrable on the line when its first
factor is supported in the open interval. -/
theorem integrable_supported_pair {E F G : Type*} [Zero E] [NormedAddCommGroup G]
    {a b : ℝ} {f : ℝ → E} {g : ℝ → F}
    (B : E → F → G) (hzero : ∀ y, B 0 y = 0)
    (hf : tsupport f ⊆ Ioo a b)
    (hpair : IntervalIntegrable (fun x => B (f x) (g x)) volume a b) :
    Integrable (fun x => B (f x) (g x)) := by
  apply hpair.1.integrable_of_forall_notMem_eq_zero
  intro x hx
  have hz : f x = 0 := image_eq_zero_of_notMem_tsupport
    fun hx' => hx (Ioo_subset_Ioc_self (hf hx'))
  rw [hz, hzero]

variable {E F G : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A pointwise balance transfers interval integrability from the weighted current
derivative to the weighted density rate. -/
theorem intervalIntegrable_density_of_balance (B : E →L[ℝ] F →L[ℝ] G)
    {a b : ℝ} {test : ℝ → E} {rate divergence : ℝ → F}
    (h : ∀ x ∈ [[a, b]], rate x + divergence x = 0)
    (hi : IntervalIntegrable (fun x => B (test x) (divergence x)) volume a b) :
    IntervalIntegrable (fun x => B (test x) (rate x)) volume a b := by
  apply hi.neg.congr
  intro x hx
  change -(B (test x) (divergence x)) = B (test x) (rate x)
  rw [eq_neg_of_add_eq_zero_left (h x (uIoc_subset_uIcc hx)), map_neg]

/-- Oriented weak flux: the current paired with the test derivative, minus its
weighted boundary contribution. -/
def intervalWeakFlux [_complete : CompleteSpace G] (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    (test testDerivative : ℝ → E) (current : ℝ → F)
    (_hpair : IntervalIntegrable (fun x => B (testDerivative x) (current x)) volume a b) : G :=
  (∫ x in a..b, B (testDerivative x) (current x)) -
    (B (test b) (current b) - B (test a) (current a))

variable [CompleteSpace G]

/-- A pointwise conservation equation implies a weak balance for any continuous bilinear
pairing of test data with currents and density rates. Only the paired derivative terms need
to be interval integrable; neither the conservation equation outside the interval nor
multiplication on the spaces is required. -/
theorem weak_continuity_interval_of_pointwise
    (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    {test testDerivative : ℝ → E}
    {current currentDerivative densityTimeDerivative : ℝ → F}
    (hcontinuity : ∀ x ∈ [[a, b]], densityTimeDerivative x + currentDerivative x = 0)
    (htest : ∀ x ∈ [[a, b]], HasDerivAt test (testDerivative x) x)
    (hcurrent : ∀ x ∈ [[a, b]], HasDerivAt current (currentDerivative x) x)
    (htestPair : IntervalIntegrable (fun x => B (testDerivative x) (current x)) volume a b)
    (hcurrentPair : IntervalIntegrable (fun x => B (test x) (currentDerivative x)) volume a b) :
    (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
      intervalWeakFlux B a b test testDerivative current htestPair := by
  have _hdensity := intervalIntegrable_density_of_balance B (test := test) hcontinuity hcurrentPair
  have _hneg := hcurrentPair.neg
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
    (h : tsupport test ⊆ Ioo a b)
    (_hdiff : Differentiable ℝ test)
    (hpair : IntervalIntegrable (fun x => B (deriv test x) (current x)) volume a b) :
    intervalWeakFlux B a b test (deriv test) current hpair = ∫ x, B (deriv test x) (current x) := by
  have hz {x} (hx : x ∉ Ioo a b) : test x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hx' => hx (h hx')
  have _hi := integrable_supported_pair (g := current) (fun x y => B x y) (by simp)
    (tsupport_deriv_subset.trans h) hpair
  simpa [intervalWeakFlux, hz left_notMem_Ioo, hz right_notMem_Ioo] using
    integral_pairing_eq_integral_of_tsupport_subset_Ioo
      (g := current) (fun x y => B x y) (by simp) (tsupport_deriv_subset.trans h) hpair

/-- A strict support window removes the boundary term and identifies a weak interval
balance for any continuous bilinear pairing with the corresponding full-line identity. -/
theorem weak_continuity_wholeSpace_of_interval
    (B : E →L[ℝ] F →L[ℝ] G) (a b : ℝ)
    {test : ℝ → E} {current densityTimeDerivative : ℝ → F}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (htest : Differentiable ℝ test)
    (hdensity : IntervalIntegrable (fun x => B (test x) (densityTimeDerivative x)) volume a b)
    (hflux : IntervalIntegrable (fun x => B (deriv test x) (current x)) volume a b)
    (hInterval :
      (∫ x in a..b, B (test x) (densityTimeDerivative x)) =
        intervalWeakFlux B a b test (deriv test) current hflux) :
    (∫ x, B (test x) (densityTimeDerivative x)) =
      ∫ x, B (deriv test x) (current x) := by
  have _hρ := integrable_supported_pair (g := densityTimeDerivative) (fun x y => B x y)
    (by simp) htestSupport hdensity
  have _hj := integrable_supported_pair (g := current) (fun x y => B x y)
    (by simp) (tsupport_deriv_subset.trans htestSupport) hflux
  rw [← integral_pairing_eq_integral_of_tsupport_subset_Ioo
      (g := densityTimeDerivative) (fun x y => B x y) (by simp) htestSupport hdensity,
    ← intervalWeakFlux_eq_integral_of_tsupport_subset_Ioo B htestSupport htest hflux]
  exact hInterval

/-- A strict support window lifts a time derivative of an interval-smeared density
with weak boundary flux to the full-line derivative. -/
theorem hasDerivAt_weak_continuity_wholeSpace_of_interval
    (B : E →L[ℝ] F →L[ℝ] G) (a b t : ℝ)
    {test : ℝ → E} {density : ℝ → ℝ → F} {current : ℝ → F}
    (htestSupport : tsupport test ⊆ Ioo a b)
    (htest : Differentiable ℝ test)
    (hdensity : ∀ τ, IntervalIntegrable (fun x => B (test x) (density τ x)) volume a b)
    (hflux : IntervalIntegrable (fun x => B (deriv test x) (current x)) volume a b)
    (hInterval : HasDerivAt
      (fun τ => ∫ x in a..b, B (test x) (density τ x))
      (intervalWeakFlux B a b test (deriv test) current hflux) t) :
    HasDerivAt (fun τ => ∫ x, B (test x) (density τ x))
      (∫ x, B (deriv test x) (current x)) t := by
  have _hρ (τ : ℝ) := integrable_supported_pair (g := density τ) (fun x y => B x y)
    (by simp) htestSupport (hdensity τ)
  have _hj := integrable_supported_pair (g := current) (fun x y => B x y)
    (by simp) (tsupport_deriv_subset.trans htestSupport) hflux
  have heq : (fun τ => ∫ x in a..b, B (test x) (density τ x)) =
      (fun τ => ∫ x, B (test x) (density τ x)) := by
    funext τ
    exact integral_pairing_eq_integral_of_tsupport_subset_Ioo
      (g := density τ) (fun x y => B x y) (by simp) htestSupport (hdensity τ)
  rwa [heq, intervalWeakFlux_eq_integral_of_tsupport_subset_Ioo B htestSupport htest hflux] at hInterval

end
end ConservationLaw
