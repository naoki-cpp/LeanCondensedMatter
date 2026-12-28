import LeanCondensedMatter.Math.Analysis.Dyson.Volterra
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Algebra.Star.Unitary
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Star

set_option linter.style.header false

/-!
# Constant-generator and unitary Dyson evolution

Constant generators give the ordinary exponential at any pair of endpoints.
For a skew-adjoint generator the resulting evolution is unitary.
-/

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- For a constant generator the series gives the ordinary exponential. -/
theorem propagator_const (hOne : ‖(1 : A)‖ ≤ 1) (K : A) (lam : ℂ) (s t : ℝ) :
    propagator (fun _ => K) lam s t = NormedSpace.exp ((t - s) • (-(lam • K))) := by
  have hd (u : ℝ) : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-(lam • K))))
      (-(lam • (K * NormedSpace.exp (u • (-(lam • K)))))) u := by
    simpa only [neg_mul, smul_mul_assoc] using hasDerivAt_exp_smul_const' (-(lam • K)) u
  simpa [propagator] using (eq_propagator_mul hOne (continuous_const (y := K))
    lam hd 0 (t - s)).symm

open NormedSpace in
/-- The constant reference and perturbation specialize the two-time factorization
to the ordered product of free and interacting exponentials. -/
theorem propagator_expConj (hOne : ‖(1 : A)‖ ≤ 1) (K V : A) (s t : ℝ) (lam : ℂ) :
    propagator (fun u => expConj K V (u - s)) lam s t =
      exp ((t - s) • K) * exp ((t - s) • (-(K + lam • V))) := by
  have h := propagator_add hOne (continuous_const (y := K))
    (continuous_const (y := V)) 1 lam s t
  rw [show ((fun _ : ℝ => K) + lam • (fun _ : ℝ => V)) =
      (fun _ => K + lam • V) from rfl] at h
  simpa only [propagator_const hOne, one_mul, one_smul, expConj,
    show ∀ u : ℝ, s - u = -(u - s) from fun u => (neg_sub u s).symm,
    neg_smul, smul_neg, neg_neg] using h

end
end Dyson

/-!
## Unitarity of Dyson evolution

For a self-adjoint interaction `V(t)` and a skew-adjoint scalar coupling `c`, the bounded Dyson
evolution is unitary on every compact nonnegative interval where the continuity and boundedness
hypotheses hold.

The Volterra equation gives the left-unitary identity. Norm continuity then prevents the
idempotent right defect from leaving zero.
-/

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [CStarAlgebra A]

/-- Dyson evolution is unitary when the interaction is self-adjoint on the
time interval and the scalar coupling is skew-adjoint. The left-unitary identity
alone does not imply the right one in a general C⋆-algebra. -/
theorem evolution_mem_unitary_of_isSelfAdjoint
    {V : ℝ → A} {β t : ℝ}
    (hV : ∀ s ∈ Icc (0 : ℝ) β, IsSelfAdjoint (V s))
    (lam : ℂ) (hlam : star lam = -lam)
    (hOne : ‖(1 : A)‖ ≤ 1) (hVcont : ContinuousOn V (Icc 0 β))
    (ht : t ∈ Icc (0 : ℝ) β) :
    evolution V lam t ∈ unitary A := by
  let U := evolution V lam
  have hUcont : ContinuousOn U (Icc (0 : ℝ) β) :=
    continuousOn_evolution hOne hVcont lam
  have hUd (s : ℝ) (hs : s ∈ Ico (0 : ℝ) β) :
      HasDerivWithinAt U (-(lam • (V s * U s))) (Ici s) s :=
    hasDerivWithinAt_evolution_of_continuousOn hOne hVcont hs lam
  have hUstar (s : ℝ) (hs : s ∈ Ico (0 : ℝ) β) :
      HasDerivWithinAt (fun x => star (U x)) (lam • (star (U s) * V s)) (Ici s) s := by
    simpa [hlam, (hV s (Ico_subset_Icc_self hs)).star_eq, star_smul, star_mul]
      using (hUd s hs).star
  have hleft (s : ℝ) (hs : s ∈ Icc (0 : ℝ) β) : star (U s) * U s = 1 := by
    let q := fun s => star (U s) * U s - 1
    have hqderiv : ∀ s ∈ Ico (0 : ℝ) β, HasDerivWithinAt q 0 (Ici s) s := by
      intro s hs
      simpa [q, mul_assoc] using ((hUstar s hs).mul (hUd s hs)).sub_const (1 : A)
    have hqzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f := q) (f' := fun _ => (0 : A)) (K := 0) (a := (0 : ℝ)) (b := β)
      ((hUcont.star.mul hUcont).sub continuousOn_const) hqderiv
      (by simp [q, U, evolution_zero]) (by simp)
    simpa [q, sub_eq_zero] using hqzero s hs
  refine ⟨hleft t ht, ?_⟩
  let d := fun s => 1 - U s * star (U s)
  have hd (s : ℝ) (hs : s ∈ Icc (0 : ℝ) β) : IsIdempotentElem (d s) := by
    have hp : IsIdempotentElem (U s * star (U s)) := by
      change (U s * star (U s)) * (U s * star (U s)) = U s * star (U s)
      rw [← mul_assoc, mul_assoc (U s) (star (U s)) (U s), hleft s hs, mul_one]
    exact hp.one_sub
  have hd0 : d 0 = 0 := by simp [d, U, evolution_zero]
  have hg (s : ℝ) (hs : s ∈ Icc (0 : ℝ) β) (hne : d s ≠ 0) : 1 ≤ ‖d s‖ := by
    have hmul := norm_mul_le (d s) (d s)
    rw [show d s * d s = d s from hd s hs] at hmul
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hmul) (norm_pos_iff.mpr hne)
  have hcont : ContinuousOn (fun s => ‖d s‖) (Icc (0 : ℝ) β) :=
    (continuousOn_const.sub (hUcont.mul hUcont.star)).norm
  suffices hzero : d t = 0 by exact (sub_eq_zero.mp hzero).symm
  by_contra hne
  obtain ⟨s, hs, heq⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht hcont
    (show (1 / 2 : ℝ) ∈ Icc ‖d 0‖ ‖d t‖ from
      ⟨by simp [hd0], (by norm_num : (1 / 2 : ℝ) ≤ 1).trans (hg t ht hne)⟩)
  change ‖d s‖ = 1 / 2 at heq
  have hsne : d s ≠ 0 := fun hz => by norm_num [hz] at heq
  exact (by norm_num : ¬ (1 : ℝ) ≤ 1 / 2) (heq ▸ hg s hs hsne)

end
end Dyson
