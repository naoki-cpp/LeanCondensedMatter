import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.DiagonalAnalytic
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.ResolventEvolution
import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option linter.style.header false

/-!
# Phase rotations and their occupation generators

An arbitrary real diagonal weight defines a phase rotation on the entire
completed configuration space. Its strongly differentiable vectors on
the maximal weighted domain recover the existing diagonal operator.
Particle number and charge are obtained by choosing the existing
`particleNumber` and `occupationEnergy` weights. Composition, unitarity
and the strong derivative follow from the existing Stone API, with the
parameter normalized as `U(t) = exp(-it Q)`.
-/

namespace SecondQuantization.Common

noncomputable section

variable {Config : Type*}

private theorem diagonalPhase_norm (w t : ℝ) :
    ‖Complex.exp (t • ((-Complex.I : ℂ) * (w : ℂ)))‖ ≤ 1 := by
  rw [Complex.norm_exp]
  simp [Complex.real_smul, Complex.mul_re]

/-- Coordinate phase rotation for real configuration weights, independently
of the generator-domain construction. -/
def completedDiagonalPhase (w : Config → ℝ) (t : ℝ) :
    CompletedFock Config →L[ℂ] CompletedFock Config :=
  completedBoundedDiagonalOperator
    (fun n => Complex.exp (t • ((-Complex.I : ℂ) * (w n : ℂ))))
    zero_le_one (fun n => diagonalPhase_norm (w n) t)

/-- The explicit phase action agrees with Stone evolution of the real
maximal diagonal operator; equality on the dense basis suffices. -/
theorem completedDiagonalPhase_eq_stoneEvolution (w : Config → ℝ) (t : ℝ) :
    completedDiagonalPhase w t =
      LinearPMap.stoneEvolution (completedDiagonalOperator (fun n => (w n : ℂ)))
        (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp)) t := by
  apply continuousLinearMap_ext_completedBasis
  intro n
  rw [completedDiagonalPhase, completedBoundedDiagonalOperator_basisState]
  exact (LinearPMap.stoneEvolution_eigenvector
    (completedDiagonalOperator (fun n => (w n : ℂ)))
    (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp))
    ⟨completedBasisState n, completedBasisState_mem_completedDiagonalDomain _ n⟩
    (w n) (completedDiagonalOperator_basisState _ n) t).symm

local instance (priority := 2000) : NormedSpace ℝ (CompletedFock Config) :=
  NormedSpace.complexToReal

/-- The strong derivative recovers the existing diagonal operator on its
maximal weighted domain, without assuming a bounded weight or finite basis. -/
theorem completedDiagonalPhase_generator (w : Config → ℝ)
    (ψ : (completedDiagonalOperator (fun n => (w n : ℂ))).domain) :
    QuantumTheory.physicalGenerator 1 (fun t : ℝ => completedDiagonalPhase w t ψ) =
      completedDiagonalOperator (fun n => (w n : ℂ)) ψ := by
  apply QuantumTheory.physicalGenerator_eq_of_schrodingerDerivative 1 one_ne_zero
  have h := LinearPMap.stoneEvolution_apply_hasDerivAt_zero
    (completedDiagonalOperator (fun n => (w n : ℂ)))
    (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun n => by simp)) ψ
  simpa only [completedDiagonalPhase_eq_stoneEvolution, Complex.ofReal_one, div_one] using h

/-- Natural-number weights give a 2π-periodic unitary phase, in particular
the total particle-number phase in either occupation representation. -/
theorem completedDiagonalPhase_periodic_nat (w : Config → ℕ) :
    Function.Periodic (completedDiagonalPhase (fun n => (w n : ℝ))) (2 * Real.pi) := by
  intro θ
  apply continuousLinearMap_ext_completedBasis
  intro n
  simp only [completedDiagonalPhase, completedBoundedDiagonalOperator_basisState,
    add_smul, Complex.exp_add]
  have h : Complex.exp ((2 * Real.pi : ℝ) •
      ((-Complex.I : ℂ) * ((w n : ℝ) : ℂ))) = 1 := by
    rw [Complex.real_smul, Complex.ofReal_natCast]
    have he : ((↑(2 * Real.pi) : ℂ) * ((-Complex.I) * (w n : ℂ))) =
        -((w n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) := by
      push_cast
      ring
    rw [he, Complex.exp_neg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, inv_one]
  rw [h, mul_one]

end

end SecondQuantization.Common
