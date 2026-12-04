import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.InnerProductSpace.Spectrum

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-!
# Continuous functional calculus on eigenvectors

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
theorem cfc_apply_eigenvector {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) {v : H} {c : ℝ}
    (hv : (T : H →ₗ[ℂ] H) v = (c : ℂ) • v) {f : ℝ → ℝ} (hf : Continuous f) :
    cfc f T v = ((f c : ℝ) : ℂ) • v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hc : c ∈ spectrum ℝ T := by
    apply spectrum.of_algebraMap_mem ℂ
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector
      (x := v) ⟨Module.End.mem_eigenspace_iff.mpr hv, hv0⟩).mem_spectrum
  let z : spectrum ℝ T := ⟨c, hc⟩
  rw [cfc_apply f T hT hf.continuousOn]
  exact cfcHom_apply_eigenvector hT z hv _
