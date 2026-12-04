import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.Antiunitary
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

set_option linter.style.header false

/-!
# Antiunitary conjugation of bounded operators

The induced conjugation on bounded operators preserves multiplication and exponentiation,
is conjugate-linear, and conjugates the ordinary finite-dimensional trace.
-/

noncomputable section

namespace LinearIsometryEquiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (Θ : H ≃ₗᵢ⋆[ℂ] H)

/-- Conjugation of a bounded operator by a state-space antiunitary.
Boundedness does not require the space to be finite dimensional. -/
noncomputable def conjugateOperator : (H →L[ℂ] H) ≃L⋆[ℂ] (H →L[ℂ] H) :=
  Θ.toContinuousLinearEquiv.arrowCongrSL Θ.toContinuousLinearEquiv

@[simp]
theorem conjugateOperator_apply (A : H →L[ℂ] H) (x : H) :
    Θ.conjugateOperator A x = Θ (A (Θ.symm x)) := rfl

@[simp]
theorem conjugateOperator_mul (A B : H →L[ℂ] H) :
    Θ.conjugateOperator (A * B) =
      Θ.conjugateOperator A * Θ.conjugateOperator B := by
  ext x
  simp [conjugateOperator_apply]

/-- Antiunitary conjugation commutes with bounded-operator exponentiation
on any complete complex inner-product space. -/
theorem conjugateOperator_exp [CompleteSpace H]
    (A : H →L[ℂ] H) :
    Θ.conjugateOperator (NormedSpace.exp A) =
      NormedSpace.exp (Θ.conjugateOperator A) := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  let f : (H →L[ℂ] H) →+* (H →L[ℂ] H) :=
    { Θ.conjugateOperator.toLinearEquiv.toAddEquiv.toAddMonoidHom with
      map_one' := by ext x; exact Θ.apply_symm_apply x
      map_mul' := Θ.conjugateOperator_mul }
  exact NormedSpace.map_exp f Θ.conjugateOperator.continuous A

open ContinuousLinearMap

variable [FiniteDimensional ℂ H]

/-- The ordinary finite-dimensional trace is conjugated by the induced
operator action of any antiunitary on the Hilbert space. -/
theorem conjugateOperator_trace (A : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (Θ.conjugateOperator A) =
      star (finiteDimensionalOperatorTrace A) := by
  classical
  let b := stdOrthonormalBasis ℂ H
  have horth : Orthonormal ℂ (fun i => Θ (b i)) := by
    apply (orthonormal_iff_ite).2
    intro i j
    rw [Θ.inner_map_star, (orthonormal_iff_ite).1 b.orthonormal i j]
    split_ifs <;> simp
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range (fun i => Θ (b i))) := by
    rw [horth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)]
  let b' := OrthonormalBasis.mk horth hsp
  rw [finiteDimensionalOperatorTrace_apply, finiteDimensionalOperatorTrace_apply,
    LinearMap.trace_eq_sum_inner _ b', LinearMap.trace_eq_sum_inner _ b, star_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show b' i = Θ (b i) from congrFun (OrthonormalBasis.coe_mk horth hsp) i]
  change inner ℂ (Θ (b i))
      (Θ (A (Θ.symm (Θ (b i))))) =
    (starRingEnd ℂ) (inner ℂ (b i) (A (b i)))
  rw [Θ.symm_apply_apply]
  exact Θ.inner_map_star (b i) (A (b i))

end LinearIsometryEquiv

end
