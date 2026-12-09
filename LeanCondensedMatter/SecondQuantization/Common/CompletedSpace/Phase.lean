import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.DiagonalAnalytic
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.ResolventEvolution
import LeanCondensedMatter.QuantumTheory.InfinitesimalGenerator

set_option linter.style.header false

/-!
# Real diagonal generators

The occupation grading and mode-weighted sums define the observables.
Their unitary phases are the existing Stone evolution of the corresponding
maximal diagonal operator, with dimensionless parameter (`ℏ = 1`).
No new phase-operator definition or momentum representation is required.
-/

namespace SecondQuantization.Common

variable {Config : Type*}

/-- Stone evolution of a real diagonal operator multiplies every
configuration by its scalar phase. The number and charge cases use the
existing particle-number and occupation-weighted sums respectively. -/
theorem stoneEvolution_completedDiagonalOperator_apply (w : Config → ℝ)
    (t : ℝ) (ψ : CompletedFock Config) (n : Config) :
    LinearPMap.stoneEvolution (completedDiagonalOperator (fun c => (w c : ℂ)))
      (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun c => by simp)) t ψ n =
      Complex.exp (t • ((-Complex.I : ℂ) * (w n : ℂ))) * ψ n := by
  let B := completedBoundedDiagonalOperator
    (fun c => Complex.exp (t • ((-Complex.I : ℂ) * (w c : ℂ)))) zero_le_one
    (fun c => by
      rw [Complex.norm_exp]
      simp [Complex.real_smul, Complex.mul_re])
  have hB : B =
      LinearPMap.stoneEvolution (completedDiagonalOperator (fun c => (w c : ℂ)))
        (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun c => by simp)) t := by
    apply continuousLinearMap_ext_completedBasis
    intro c
    dsimp only [B]
    rw [completedBoundedDiagonalOperator_basisState]
    exact (LinearPMap.stoneEvolution_eigenvector
      (completedDiagonalOperator (fun c => (w c : ℂ)))
      (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun c => by simp))
      ⟨completedBasisState c, completedBasisState_mem_completedDiagonalDomain _ c⟩
      (w c) (completedDiagonalOperator_basisState _ c) t).symm
  exact congrArg (fun T : CompletedFock Config →L[ℂ] CompletedFock Config => T ψ n) hB.symm

local instance (priority := 2000) : NormedSpace ℝ (CompletedFock Config) :=
  NormedSpace.complexToReal

/-- The existing diagonal observable is its Stone phase's strong
infinitesimal generator on its domain, with no boundedness hypothesis. -/
theorem completedDiagonalOperator_eq_physicalGenerator (w : Config → ℝ)
    (ψ : (completedDiagonalOperator (fun c => (w c : ℂ))).domain) :
    completedDiagonalOperator (fun c => (w c : ℂ)) ψ =
      QuantumTheory.physicalGenerator 1 (fun t : ℝ =>
        LinearPMap.stoneEvolution (completedDiagonalOperator (fun c => (w c : ℂ)))
          (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun c => by simp)) t ψ) := by
  symm
  apply QuantumTheory.physicalGenerator_eq_of_schrodingerDerivative 1 one_ne_zero
  simpa only [Complex.ofReal_one, div_one] using
    LinearPMap.stoneEvolution_apply_hasDerivAt_zero
      (completedDiagonalOperator (fun c => (w c : ℂ)))
      (completedDiagonalOperator_isSelfAdjoint_of_star _ (fun c => by simp)) ψ

end SecondQuantization.Common
