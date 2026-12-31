import LeanCondensedMatter.Math.OperatorTheory.DiagonalExpectation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Spectrum

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-!
# Continuous functional calculus and diagonal expectations

For a self-adjoint bounded operator `T` on a Hilbert space, the continuous
functional calculus acts on an eigenvector by evaluating the scalar function
at its eigenvalue.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Filter Topology

/-- On an eigenvector, the continuous functional calculus on the spectrum evaluates
the function at the corresponding spectral point. -/
theorem cfcHom_apply_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : H}
    (z : spectrum ℝ T) (hv : (T : H →ₗ[ℂ] H) v = ((z : ℝ) : ℂ) • v)
    (g : C(spectrum ℝ T, ℝ)) : cfcHom hT g v = (g z : ℂ) • v := by
  induction g using ContinuousMap.induction_on_of_compact with
  | const r =>
    have hr : ContinuousMap.const (spectrum ℝ T) r =
        algebraMap ℝ C(spectrum ℝ T, ℝ) r := rfl
    rw [hr, AlgHomClass.commutes]
    rfl
  | id =>
    rw [cfcHom_id hT]
    exact hv
  | star_id =>
    rw [map_star, cfcHom_id hT, hT.star_eq]
    exact hv
  | add g k hg hk =>
    rw [map_add, add_apply, hg, hk]
    simp [add_smul]
  | mul g k hg hk =>
    rw [map_mul]
    change cfcHom hT g (cfcHom hT k v) = _
    rw [hk, map_smul, hg, smul_smul]
    simp [mul_comm]
  | frequently g hg =>
    have hleft : Continuous (fun k : C(spectrum ℝ T, ℝ) => cfcHom hT k v) :=
      (ContinuousLinearMap.apply ℂ H v).continuous.comp (cfcHom_continuous hT)
    have heval : Continuous (fun k : C(spectrum ℝ T, ℝ) => (k z : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_eval_const z)
    have hright : Continuous (fun k : C(spectrum ℝ T, ℝ) => (k z : ℂ) • v) :=
      heval.smul continuous_const
    have hclosed := isClosed_eq hleft hright
    change g ∈ {k : C(spectrum ℝ T, ℝ) | cfcHom hT k v = (k z : ℂ) • v}
    rw [← hclosed.closure_eq]
    exact mem_closure_iff_frequently.mpr hg

/-- The continuous functional calculus acts on an eigenvector by evaluating the function
at its eigenvalue. This follows from Mathlib's continuous-map induction principle on the
spectrum, since the eigenvector identity is closed under addition, multiplication and limits. -/
theorem cfc_apply_eigenvector_of_continuousOn {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : H} {c : ℝ}
    (hv : (T : H →ₗ[ℂ] H) v = (c : ℂ) • v) {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) :
    cfc f T v = ((f c : ℝ) : ℂ) • v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hc : c ∈ spectrum ℝ T := by
    apply spectrum.of_algebraMap_mem ℂ
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩).mem_spectrum
  let z : spectrum ℝ T := ⟨c, hc⟩
  rw [cfc_apply f T hT hf]
  exact cfcHom_apply_eigenvector hT z hv _

/-- Globally continuous specialization of spectral eigenvector evaluation. -/
theorem cfc_apply_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : H} {c : ℝ}
    (hv : (T : H →ₗ[ℂ] H) v = (c : ℂ) • v) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f T v = ((f c : ℝ) : ℂ) • v :=
  cfc_apply_eigenvector_of_continuousOn hT hv hf.continuousOn

namespace ContinuousLinearMap

omit [CompleteSpace H] in
/-- The sharp multiplier below a cut is continuous on the spectrum when the cut lies in a gap.
It need not be continuous on the entire real line. -/
theorem continuousOn_belowGap {T : H →L[ℂ] H} {μ : ℝ} (hgap : μ ∉ spectrum ℝ T) :
    ContinuousOn (fun E : ℝ => if E < μ then (1 : ℝ) else 0) (spectrum ℝ T) := by
  intro E hE
  apply ContinuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (ne_of_mem_of_not_mem hE hgap) with h | h
  · apply (continuousAt_const (y := (1 : ℝ))).congr
    filter_upwards [gt_mem_nhds h] with t ht using (ite_eq_left ht).symm
  · apply (continuousAt_const (y := (0 : ℝ))).congr
    filter_upwards [lt_mem_nhds h] with t ht using (ite_eq_right ht.not_gt).symm

/-- The sharp Fermi multiplier in a spectral gap is an orthogonal projection. -/
theorem isStarProjection_cfc_belowGap {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {μ : ℝ} (hgap : μ ∉ spectrum ℝ T) :
    IsStarProjection (cfc (fun E : ℝ => if E < μ then (1 : ℝ) else 0) T) := by
  let f := fun E : ℝ => if E < μ then (1 : ℝ) else 0
  have hf : ContinuousOn f (spectrum ℝ T) := continuousOn_belowGap hgap
  constructor
  · change cfc f T * cfc f T = cfc f T
    rw [← cfc_mul f f T hf hf]
    exact cfc_congr fun E _ => by by_cases h : E < μ <;> simp [f, h]
  · rw [cfc_apply f T hT hf]
    exact cfcHom_predicate hT _

end ContinuousLinearMap

namespace HilbertBasis

variable {ι : Type*}

/-- The diagonal expectation of the operator absolute value of a diagonal operator
is the norm of its corresponding complex weight. No summability is needed. -/
theorem diagonalExpectationValue_abs_of_diagonal (b : HilbertBasis ι ℂ H)
    {T : H →L[ℂ] H} (w : ι → ℂ) (hdiag : ∀ i, T (b i) = w i • b i) (i : ι) :
    ContinuousLinearMap.diagonalExpectationValue (CFC.abs T)
      (CFC.abs_nonneg T).isSelfAdjoint (b i) = ‖w i‖ := by
  have hadj : T.adjoint (b i) = (starRingEnd ℂ (w i)) • b i := by
    apply b.repr.injective
    ext j
    rw [b.repr_apply_apply, b.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      hdiag j, inner_smul_left, inner_smul_right]
    by_cases h : j = i
    · subst j
      rfl
    · rw [b.orthonormal.2 h, mul_zero, mul_zero]
  have hsq : ((star T * T : H →L[ℂ] H) : H →ₗ[ℂ] H) (b i) =
      ((‖w i‖ ^ 2 : ℝ) : ℂ) • b i := by
    change (star T) (T (b i)) = _
    rw [hdiag i, ContinuousLinearMap.star_eq_adjoint, map_smul, hadj, smul_smul,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hnonneg : 0 ≤ star T * T := star_mul_self_nonneg T
  have habs : CFC.abs T (b i) = (‖w i‖ : ℂ) • b i := by
    -- Use a continuous extension of the square root from the nonnegative spectrum.
    let f (x : ℝ) := Real.sqrt |x|
    have hf : Continuous f := continuous_id.abs.sqrt
    have hroot : CFC.abs T = cfc f (star T * T) := by
      apply CFC.sqrt_unique _ (cfc_nonneg fun x _ => Real.sqrt_nonneg |x|)
      rw [← cfc_mul f f _ hf.continuousOn hf.continuousOn]
      refine (cfc_congr ?_).trans (cfc_id ℝ _ hnonneg.isSelfAdjoint)
      intro x hx
      exact (Real.mul_self_sqrt (abs_nonneg x)).trans
        (abs_of_nonneg (spectrum_nonneg_of_nonneg hnonneg hx))
    rw [hroot]
    simpa only [f, abs_of_nonneg (sq_nonneg ‖w i‖), Real.sqrt_sq (norm_nonneg (w i))] using
      (cfc_apply_eigenvector hnonneg.isSelfAdjoint hsq hf)
  exact ContinuousLinearMap.diagonalExpectationValue_of_apply_eq_smul
    (CFC.abs_nonneg T).isSelfAdjoint habs (b.orthonormal.1 i)

end HilbertBasis

namespace ContinuousLinearMap

/-- The lossless diagonal expectation of the operator absolute value scales by the norm
of a complex scalar. -/
theorem diagonalExpectationValue_abs_smul
    (c : ℂ) (T : H →L[ℂ] H) (x : H) :
    diagonalExpectationValue (CFC.abs (c • T)) (CFC.abs_nonneg (c • T)).isSelfAdjoint x =
      ‖c‖ * diagonalExpectationValue (CFC.abs T) (CFC.abs_nonneg T).isSelfAdjoint x := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue_right, Complex.ofReal_mul,
    coe_diagonalExpectationValue_right, CFC.abs_smul]
  rw [smul_apply]
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) ‖c‖ ((CFC.abs T) x)]
  rw [inner_smul_right]
  rfl

/-- The diagonal expectation of a positive operator is the squared norm of its square root
applied to the same vector. -/
theorem diagonalExpectationValue_eq_norm_sq_sqrt
    (T : H →L[ℂ] H) (hT : 0 ≤ T) (x : H) :
    diagonalExpectationValue T hT.isSelfAdjoint x = ‖CFC.sqrt T x‖ ^ 2 := by
  let S : H →L[ℂ] H := CFC.sqrt T
  have hsq : (ContinuousLinearMap.adjoint S).comp S = T := by
    change ContinuousLinearMap.adjoint S * S = T
    rw [(CFC.sqrt_nonneg T).isSelfAdjoint.adjoint_eq]
    exact CFC.sqrt_mul_sqrt_self T hT
  have h := apply_norm_sq_eq_inner_adjoint_right S x
  rw [hsq, ← coe_diagonalExpectationValue_right T hT.isSelfAdjoint x] at h
  exact h.symm

end ContinuousLinearMap
