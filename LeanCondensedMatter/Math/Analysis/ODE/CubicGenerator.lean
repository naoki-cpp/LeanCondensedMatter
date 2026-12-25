import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

set_option linter.style.header false

/-! # Exponential of a cubic generator by ODE uniqueness -/

namespace NormedSpace

/-- A cubic generator with `G³ = -G` has a Rodrigues exponential in any
complex Banach algebra. The parameter is real; both the exponential and
polynomial are differentiated with the same complex scalar action. -/
theorem exp_complex_smul_of_mul_cube_eq_neg {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (G : A)
    (hG : G * (G * G) = -G) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • G) =
      1 + (Real.sin t : ℂ) • G + (1 - (Real.cos t : ℂ)) • (G * G) := by
  let U (s : ℝ) : A := 1 + (Real.sin s : ℂ) • G +
    (1 - (Real.cos s : ℂ)) • (G * G)
  have hU (s : ℝ) : HasDerivAt U (G * U s) s := by
    have hs : HasDerivAt (fun r : ℝ => (Real.sin r : ℂ)) (Real.cos s : ℂ) s :=
      (Real.hasDerivAt_sin s).ofReal_comp
    have hc : HasDerivAt (fun r : ℝ => 1 - (Real.cos r : ℂ)) (Real.sin s : ℂ) s := by
      simpa only [Complex.ofReal_neg, neg_neg] using
        HasDerivAt.const_sub (1 : ℂ) (Real.hasDerivAt_cos s).ofReal_comp
    have h := ((hs.smul_const G).const_add (1 : A)).add (hc.smul_const (G * G))
    change HasDerivAt U _ s at h
    apply h.congr_deriv
    change (Real.cos s : ℂ) • G + (Real.sin s : ℂ) • (G * G) =
      G * ((1 + (Real.sin s : ℂ) • G) + (1 - (Real.cos s : ℂ)) • (G * G))
    rw [mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, hG, smul_neg]
    module
  have heq : (fun s : ℝ => exp (s • G)) = U := by
    apply ODE_solution_unique_univ (v := fun _ x => G * x)
      (s := fun _ => Set.univ) (t₀ := 0)
      (fun _ => (ContinuousLinearMap.mul ℝ A G).lipschitzWith.lipschitzOnWith)
    · exact fun s => ⟨hasDerivAt_exp_smul_const' G s, Set.mem_univ _⟩
    · exact fun s => ⟨hU s, Set.mem_univ _⟩
    · simp [U]
  simpa [U, Complex.coe_smul] using congrFun heq t

end NormedSpace
