import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-! # Exponential conjugation and commutator intertwining

A continuous linear map intertwining commutators with two fixed generators also intertwines
their exponential conjugations. Multiplicativity of the map is not required.
-/

open NormedSpace MeasureTheory
open scoped Interval
open scoped Topology

noncomputable section

variable {A B : Type*}
variable [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
variable [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Exponential conjugation solves the commutator evolution equation. -/
theorem hasDerivAt_exp_conjugate (a b : A) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • a) * b * exp (-(s • a)))
      (a * (exp (t • a) * b * exp (-(t • a))) -
        (exp (t • a) * b * exp (-(t • a))) * a) t := by
  have hc : Commute a (exp (-(t • a))) :=
    (((Commute.refl a).smul_right t).neg_right).exp_right
  have h := ((hasDerivAt_exp_smul_const' a t).mul_const b).mul
    (hasDerivAt_exp_smul_const' (-a) t)
  simp only [smul_neg] at h
  convert h using 1
  rw [neg_mul, hc.eq]
  noncomm_ring

/-- In the interaction picture, a forced commutator equation loses its
homogeneous commutator term. -/
theorem hasDerivAt_exp_conjugate_of_forced_commutator
    (a : A) (X : ℝ → A) (F : A) (t : ℝ)
    (hX : HasDerivAt X (a * X t - X t * a + F) t) :
    HasDerivAt (fun s : ℝ => exp (s • (-a)) * X s * exp (s • a))
      (exp (t • (-a)) * F * exp (t • a)) t := by
  have hc : Commute a (exp (t • (-a))) :=
    ((Commute.refl a).neg_right.smul_right t).exp_right
  have h := ((hasDerivAt_exp_smul_const' (-a) t).mul hX).mul
    (hasDerivAt_exp_smul_const' a t)
  change HasDerivAt (fun s : ℝ => exp (s • (-a)) * X s * exp (s • a))
    (((-a) * exp (t • (-a)) * X t +
      exp (t • (-a)) * (a * X t - X t * a + F)) * exp (t • a) +
      (exp (t • (-a)) * X t) * (a * exp (t • a))) t at h
  convert h using 1
  rw [neg_mul, hc.eq]
  noncomm_ring

/-- Integrated interaction-picture equation for a forced commutator flow.
The integrability hypothesis concerns only the transformed source; no
invertibility or long-time limit is assumed. -/
theorem exp_conjugate_eq_initial_add_integral_of_forced_commutator
    (a : A) (X F : ℝ → A) (t₀ t : ℝ)
    (hX : ∀ s, HasDerivAt X (a * X s - X s * a + F s) s)
    (hF : IntervalIntegrable (fun s : ℝ =>
      exp (s • (-a)) * F s * exp (s • a)) MeasureTheory.volume t₀ t) :
    exp (t • (-a)) * X t * exp (t • a) =
      exp (t₀ • (-a)) * X t₀ * exp (t₀ • a) +
        ∫ s in t₀..t, exp (s • (-a)) * F s * exp (s • a) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => hasDerivAt_exp_conjugate_of_forced_commutator a X (F s) s (hX s)) hF
  rw [h]
  abel

/-- Intertwining commutators with fixed generators implies intertwining their exponential
conjugations. This applies to continuous realizations of Lie algebra homomorphisms. -/
theorem ContinuousLinearMap.map_exp_conjugate_of_commutator
    (F : A →L[ℝ] B) (a : A) (c : B)
    (hF : ∀ x, F (a * x - x * a) = c * F x - F x * c)
    (b : A) (t : ℝ) :
    F (exp (t • a) * b * exp (-(t • a))) =
      exp (t • c) * F b * exp (-(t • c)) := by
  let X (s : ℝ) := exp (s • a) * b * exp (-(s • a))
  let g (s : ℝ) := exp (s • (-c)) * F (X s) * exp (s • c)
  have hg (s : ℝ) : HasDerivAt g 0 s := by
    have hX := F.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_conjugate a b s)
    have hc : Commute c (exp (s • (-c))) :=
      ((Commute.refl c).neg_right.smul_right s).exp_right
    have h := ((hasDerivAt_exp_smul_const' (-c) s).mul hX).mul
      (hasDerivAt_exp_smul_const' c s)
    have hzero :
        (((-c) * exp (s • (-c))) * F (X s) +
            exp (s • (-c)) * (c * F (X s) - F (X s) * c)) * exp (s • c) +
          (exp (s • (-c)) * F (X s)) * (c * exp (s • c)) = 0 := by
      rw [neg_mul, hc.eq]
      noncomm_ring
    simp only [Function.comp_def, hF] at h
    exact h.congr_deriv hzero
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have heq : exp (-(t • c)) * F (X t) * exp (t • c) = F b := by
    simpa [g, X, smul_neg] using hconst
  have hunit (z : B) : exp z * exp (-z) = 1 := by
    letI : NormedAlgebra ℚ B := .restrictScalars ℚ ℝ B
    letI : Invertible (exp z) := invertibleExp z
    rw [← invOf_exp z, mul_invOf_self]
  change F (X t) = _
  calc
    F (X t) = (exp (t • c) * exp (-(t • c))) * F (X t) *
        (exp (t • c) * exp (-(t • c))) := by simp only [hunit, one_mul, mul_one]
    _ = exp (t • c) * (exp (-(t • c)) * F (X t) * exp (t • c)) *
        exp (-(t • c)) := by simp only [mul_assoc]
    _ = exp (t • c) * F b * exp (-(t • c)) := by rw [heq]

end
