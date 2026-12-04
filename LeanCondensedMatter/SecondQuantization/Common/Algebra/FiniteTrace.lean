import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Common.Algebra.AlgebraicFock
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Trace

set_option linter.style.header false

/-!
# Finite Fock trace coordinates

For a finite occupation-state type `Config`, this module owns the canonical linear trace on
algebraic Fock endomorphisms through Mathlib's `LinearMap.trace`, and its occupation-basis
coordinate formula.
-/

namespace SecondQuantization
namespace Common

variable {Config : Type*}

/-! ## Finite traces -/

/-- Coordinate formula for the canonical trace in the occupation basis. -/
theorem traceFock_eq_sum_matrixCoeff [Fintype Config]
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    LinearMap.trace ℂ (AlgebraicFock Config) A = ∑ n : Config, matrixCoeff A n n := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℂ
    (Finsupp.basisSingleOne : Module.Basis Config ℂ (AlgebraicFock Config))]
  simp [Matrix.trace, LinearMap.toMatrix_apply, matrixCoeff, basisState, Finsupp.basisSingleOne]

/-- On a finite configuration space, the summable diagonal trace agrees with the
canonical finite-dimensional trace. -/
theorem tsumTrace_eq_traceFock [Finite Config]
    (A : AlgebraicFock Config →ₗ[ℂ] AlgebraicFock Config) :
    Finsupp.tsumTrace A = LinearMap.trace ℂ (AlgebraicFock Config) A := by
  letI := Fintype.ofFinite Config
  change (∑' n, matrixCoeff A n n) = LinearMap.trace ℂ (AlgebraicFock Config) A
  rw [tsum_fintype, traceFock_eq_sum_matrixCoeff]

end Common
end SecondQuantization
