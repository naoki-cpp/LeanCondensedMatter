import LeanCondensedMatter.Math.Analysis.ODE.Linear
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.AdjointConjugation
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.Spectrum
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
  let D := ContinuousLinearMap.commutator ℝ A a
  exact congrFun (ODE_solution_unique_univ (v := fun _ : ℝ => D) (s := fun _ => Set.univ)
    (t₀ := 0) (fun _ => D.lipschitzWith.lipschitzOnWith)
    (fun s => ⟨hX s, Set.mem_univ _⟩)
    (fun s => ⟨hasDerivAt_exp_conjugate a (X 0) s, Set.mem_univ _⟩) (by simp)) t

/-- The exponential of the bounded commutator operator acts by conjugation. -/
theorem exp_commutator_apply (𝕜 : Type*) [RCLike 𝕜] [NormedAlgebra 𝕜 A]
    [IsScalarTower ℝ 𝕜 A] (a b : A) (t : ℝ) :
    exp (t • ContinuousLinearMap.commutator 𝕜 A a) b =
      exp (t • a) * b * exp (-(t • a)) := by
  let D := ContinuousLinearMap.commutator 𝕜 A a
  let ev := (ContinuousLinearMap.apply 𝕜 A b).restrictScalars ℝ
  have h (s : ℝ) : HasDerivAt (fun r : ℝ => exp (r • D) b)
      (a * exp (s • D) b - exp (s • D) b * a) s := by
    change HasDerivAt (fun r : ℝ => exp (r • D) b) ((D * exp (s • D)) b) s
    let : NormedAlgebra ℝ (A →L[𝕜] A) :=
      { (inferInstance : NormedSpace ℝ (A →L[𝕜] A)),
        Algebra.ofModule (fun _ _ _ => rfl) (fun r f g => by
          ext x
          exact (f.restrictScalars ℝ).map_smul r (g x)) with }
    exact ev.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' D s)
  simpa only [zero_smul, exp_zero, one_apply_eq_self] using
    eq_exp_conjugate_of_hasDerivAt a (fun r => exp (r • D) b) h t

/-- Commutation with a self-adjoint element of a C⋆-algebra has real spectrum.
The exponentials in both imaginary directions act by unitary conjugation. -/
theorem IsSelfAdjoint.im_eq_zero_of_mem_spectrum_commutator
    {C : Type*} [CStarAlgebra C] {a : C} (ha : IsSelfAdjoint a) {z : ℂ}
    (hz : z ∈ spectrum ℂ (ContinuousLinearMap.commutator ℂ C a)) : z.im = 0 := by
  let +nondep : NormedAlgebra ℚ C := .restrictScalars ℚ ℂ C
  let D := ContinuousLinearMap.commutator ℂ C a
  have hle (w : ℂ) (hw : w ≠ 0) (hs : star w = -w) : (w * z).re ≤ 0 := by
    have hm : NormedSpace.exp (w * z) ∈ spectrum ℂ (NormedSpace.exp (w • D)) := by
      simpa only [Units.smul_def, Units.val_mk0, smul_eq_mul] using!
        spectrum.exp_mem_exp (Units.mk0 w hw • D) (spectrum.smul_mem_smul_iff.mpr hz)
    have hb : ‖NormedSpace.exp (w • D)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      have hu := ha.smul_mem_skewAdjoint hs
      have he := exp_commutator_apply ℂ (w • a) x 1
      rw [one_smul, one_smul, map_smul] at he
      rw [one_mul, he, CStarRing.norm_mul_mem_unitary _
        (exp_mem_unitary_of_mem_skewAdjoint ((skewAdjoint C).neg_mem hu)),
        CStarRing.norm_mem_unitary_mul _ (exp_mem_unitary_of_mem_skewAdjoint hu)]
    have h := (spectrum.norm_le_norm_mul_of_mem hm).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ContinuousLinearMap.norm_id_le)
    simpa only [← Complex.exp_eq_exp_ℂ, Complex.norm_exp, Real.exp_le_one_iff] using h
  apply le_antisymm
  · simpa [Complex.I_mul] using hle (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero) (by simp)
  · simpa [Complex.I_mul] using hle Complex.I Complex.I_ne_zero (by simp)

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
  let D := ContinuousLinearMap.commutator ℝ A a
  have he (s : ℝ) (x : A) : exp ((-s) • D) x =
      exp (s • (-a)) * x * exp (s • a) := by
    simpa only [D, neg_smul, smul_neg, neg_neg] using exp_commutator_apply ℝ a x (-s)
  have hD : IntervalIntegrable (fun s : ℝ => exp ((-s) • D) (F s)) MeasureTheory.volume t₀ t :=
    by simpa only [he] using hF
  have h := exp_neg_apply_eq_initial_add_integral_of_hasDerivAt D X F t₀ t (fun s => hX s) hD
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
