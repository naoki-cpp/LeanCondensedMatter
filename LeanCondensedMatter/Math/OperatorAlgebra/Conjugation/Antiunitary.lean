import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Trace
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.Antiunitary
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

set_option linter.style.header false

/-!
# Antiunitary conjugation of bounded operators

The induced conjugation on bounded operators preserves multiplication and exponentiation,
is conjugate-linear, and conjugates traces of trace-class pairs.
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
theorem conjugateOperator_mul (A B : H →L[ℂ] H) :
    Θ.conjugateOperator (A * B) =
      Θ.conjugateOperator A * Θ.conjugateOperator B := by
  ext x
  change Θ (A (B (Θ.symm x))) = Θ (A (Θ.symm (Θ (B (Θ.symm x)))))
  rw [Θ.symm_apply_apply]

/-- The multiplicative structure of antiunitary conjugation, for transporting inverses. -/
def conjugateOperatorRingHom : (H →L[ℂ] H) →+* (H →L[ℂ] H) :=
  { Θ.conjugateOperator.toLinearEquiv.toAddEquiv.toAddMonoidHom with
    map_one' := by ext x; exact Θ.apply_symm_apply x
    map_mul' := Θ.conjugateOperator_mul }

/-- Real-linear form of operator conjugation, for differentiation in real parameters. -/
def conjugateOperatorReal : (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) where
  toFun := Θ.conjugateOperator
  map_add' := Θ.conjugateOperator.map_add
  map_smul' r A := by
    simp only [RingHom.id_apply, ← Complex.coe_smul, Θ.conjugateOperator.map_smulₛₗ, Complex.conj_ofReal]
  cont := Θ.conjugateOperator.continuous

/-- The conjugated operator intertwines the antiunitary actions on the two states. -/
theorem conjugateOperator_apply (A : H →L[ℂ] H) (x : H) :
    Θ.conjugateOperator A (Θ x) = Θ (A x) :=
  congrArg (Θ ∘ A) (Θ.symm_apply_apply x)

/-- Antiunitary conjugation preserves self-adjointness. -/
theorem conjugateOperator_isSelfAdjoint [CompleteSpace H]
    {A : H →L[ℂ] H} (h : IsSelfAdjoint A) : IsSelfAdjoint (Θ.conjugateOperator A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at h ⊢
  intro x y
  obtain ⟨x, rfl⟩ := Θ.surjective x
  obtain ⟨y, rfl⟩ := Θ.surjective y
  change inner ℂ (Θ.conjugateOperator A (Θ x)) (Θ y) =
    inner ℂ (Θ x) (Θ.conjugateOperator A (Θ y))
  rw [Θ.conjugateOperator_apply, Θ.conjugateOperator_apply,
    SemilinearIsometryClass.inner_map_map_eq_star, SemilinearIsometryClass.inner_map_map_eq_star]
  exact congrArg star (h x y)

/-- Antiunitary conjugation commutes with bounded-operator exponentiation
on any complete complex inner-product space. -/
theorem conjugateOperator_exp [CompleteSpace H]
    (A : H →L[ℂ] H) :
    Θ.conjugateOperator (NormedSpace.exp A) =
      NormedSpace.exp (Θ.conjugateOperator A) := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) :=
    NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp Θ.conjugateOperatorRingHom Θ.conjugateOperator.continuous A

open ContinuousLinearMap

/-- Antiunitary conjugation complex-conjugates the trace whenever both operators are
trace class. The basis of the second diagonal sum is the image of the first. -/
theorem conjugateOperator_trace [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA : IsTraceClass A) (hB : IsTraceClass B) (h : Θ.conjugateOperator A = B) :
    hB.trace = star hA.trace := by
  classical
  subst B
  obtain ⟨w, b, -⟩ := exists_hilbertBasis (𝕜 := ℂ) (E := H)
  have horth : Orthonormal ℂ (fun i => Θ (b i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [SemilinearIsometryClass.inner_map_map_eq_star Θ, (orthonormal_iff_ite).1 b.orthonormal i j]
    split_ifs <;> simp
  have hsp : (Submodule.span ℂ (Set.range (fun i => Θ (b i)))).orthogonal = ⊥ := by
    refine eq_bot_iff.mpr ?_
    intro x hx
    obtain ⟨y, rfl⟩ := Θ.surjective x
    have hy : y = 0 := by
      apply b.repr.injective
      refine lp.ext (funext fun i => ?_)
      have hi := hx (Θ (b i)) (Submodule.subset_span ⟨i, rfl⟩)
      rw [SemilinearIsometryClass.inner_map_map_eq_star Θ] at hi
      simpa [HilbertBasis.repr_apply_apply] using (star_eq_zero.mp hi)
    simp [hy]
  refine (hB.hasSum_trace (HilbertBasis.mkOfOrthogonalEqBot horth hsp)).unique ?_
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot, Θ.conjugateOperator_apply,
    SemilinearIsometryClass.inner_map_map_eq_star Θ] using (hA.hasSum_trace b).star

end LinearIsometryEquiv

end
