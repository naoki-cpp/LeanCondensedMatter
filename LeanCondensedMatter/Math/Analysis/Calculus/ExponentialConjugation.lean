import LeanCondensedMatter.Math.Analysis.ODE.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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
  simpa only [smul_neg, mul_neg, ← mul_assoc, sub_eq_add_neg] using
    ((hasDerivAt_exp_smul_const' a t).mul_const b).fun_mul (hasDerivAt_exp_smul_const (-a) t)

/-- Homogeneous commutator dynamics is the exponential conjugation of the initial value. -/
theorem eq_exp_conjugate_of_hasDerivAt (a : A) (X : ℝ → A)
    (hX : ∀ s, HasDerivAt X (a * X s - X s * a) s) (t : ℝ) :
    X t = exp (t • a) * X 0 * exp (-(t • a)) := by
  let D := ContinuousLinearMap.mul ℝ A a - (ContinuousLinearMap.mul ℝ A).flip a
  exact congrFun (ODE_solution_unique_univ (v := fun _ : ℝ => D) (s := fun _ => Set.univ)
    (t₀ := 0) (fun _ => D.lipschitzWith.lipschitzOnWith)
    (fun s => ⟨hX s, Set.mem_univ _⟩)
    (fun s => ⟨hasDerivAt_exp_conjugate a (X 0) s, Set.mem_univ _⟩) (by simp)) t

/-- The exponential of the bounded commutator operator acts by conjugation. -/
private theorem exp_commutator_apply (a b : A) (t : ℝ) :
    exp (t • (ContinuousLinearMap.mul ℝ A a - (ContinuousLinearMap.mul ℝ A).flip a)) b =
      exp (t • a) * b * exp (-(t • a)) := by
  let D := ContinuousLinearMap.mul ℝ A a - (ContinuousLinearMap.mul ℝ A).flip a
  have h (s : ℝ) : HasDerivAt (fun r : ℝ => exp (r • D) b)
      (a * exp (s • D) b - exp (s • D) b * a) s := by
    change HasDerivAt (fun r : ℝ => exp (r • D) b) ((D * exp (s • D)) b) s
    simpa only [map_zero, add_zero] using
      (hasDerivAt_exp_smul_const' D s).clm_apply (hasDerivAt_const (x := s) b)
  simpa only [zero_smul, exp_zero, one_apply_eq_self] using
    eq_exp_conjugate_of_hasDerivAt a (fun r => exp (r • D) b) h t

/-- Integrated interaction-picture equation for a forced commutator flow.
The integrability hypothesis concerns only the transformed source; no
long-time limit is assumed. -/
theorem exp_conjugate_eq_initial_add_integral_of_forced_commutator
    (a : A) (X F : ℝ → A) (t₀ t : ℝ)
    (hX : ∀ s, HasDerivAt X (a * X s - X s * a + F s) s)
    (hF : IntervalIntegrable (fun s : ℝ =>
      exp (s • (-a)) * F s * exp (s • a)) MeasureTheory.volume t₀ t) :
    exp (t • (-a)) * X t * exp (t • a) =
      exp (t₀ • (-a)) * X t₀ * exp (t₀ • a) +
        ∫ s in t₀..t, exp (s • (-a)) * F s * exp (s • a) := by
  let D := ContinuousLinearMap.mul ℝ A a - (ContinuousLinearMap.mul ℝ A).flip a
  have he (s : ℝ) (x : A) : exp ((-s) • D) x =
      exp (s • (-a)) * x * exp (s • a) := by
    simpa only [D, neg_smul, smul_neg, neg_neg] using exp_commutator_apply a x (-s)
  have h := exp_neg_apply_eq_initial_add_integral_of_hasDerivAt D X F t₀ t
    (fun s => hX s) (by simpa only [he] using hF)
  simpa only [he] using h

/-- Intertwining commutators with fixed generators implies intertwining their exponential
conjugations. This applies to continuous realizations of Lie algebra homomorphisms. -/
theorem ContinuousLinearMap.map_exp_conjugate_of_commutator
    (F : A →L[ℝ] B) (a : A) (c : B)
    (hF : ∀ x, F (a * x - x * a) = c * F x - F x * c)
    (b : A) (t : ℝ) :
    F (exp (t • a) * b * exp (-(t • a))) =
      exp (t • c) * F b * exp (-(t • c)) := by
  simpa only [zero_smul, exp_zero, neg_zero, mul_one, one_mul] using
    eq_exp_conjugate_of_hasDerivAt c (fun s => F (exp (s • a) * b * exp (-(s • a))))
      (fun s => by simpa only [Function.comp_def, hF] using
        F.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_conjugate a b s)) t

end
