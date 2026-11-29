import LeanCondensedMatter.QuantumTheory.POVM.ScalarSpectral
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cyclic spectral integration

For each vector, the continuous functional calculus preserves the scalar spectral
L² inner product. Density of continuous functions extends it uniquely to all of L².
Change of measure lets the same measurable function be evaluated in several cyclic
spaces, yielding linearity in the underlying Hilbert-space vector.
-/

noncomputable section

namespace QuantumTheory

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace Observable

private def spectralEval (A : Observable H) (x : H) :
    C(spectrum ℝ A.1, ℝ) →ₗ[ℝ] H where
  toFun f := cfcHom A.2 f x
  map_add' f g := by
    change cfcHom A.2 (f + g) x = _
    rw [map_add]
    rfl
  map_smul' r f := by
    change cfcHom A.2 (r • f) x = _
    rw [map_smul]
    rfl

private theorem spectralEval_inner (A : Observable H) (x : H)
    (f g : C(spectrum ℝ A.1, ℝ)) :
    inner ℂ (A.spectralEval x f) (A.spectralEval x g) =
      Complex.ofReal (inner ℝ (f.toLp ℝ 2 (A.vectorSpectralMeasure x))
        (g.toLp ℝ 2 (A.vectorSpectralMeasure x))) := by
  let μ := A.vectorSpectralMeasure x
  have h := A.integral_vectorSpectralMeasure x
    (⟨f * g, HasCompactSupport.of_compactSpace _⟩ : C_c(spectrum ℝ A.1, ℝ))
  change Complex.ofReal (∫ t, f t * g t ∂μ) = inner ℂ x (cfcHom A.2 (f * g) x) at h
  calc
    _ = inner ℂ x (cfcHom A.2 (f * g) x) := by
      rw [map_mul]
      exact (cfcHom_predicate A.2 f).isSymmetric x (cfcHom A.2 g x)
    _ = Complex.ofReal (∫ t, f t * g t ∂μ) := h.symm
    _ = _ := by
      rw [L2.inner_def]
      apply congrArg Complex.ofReal
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp 2 μ ℝ f,
        ContinuousMap.coeFn_toLp 2 μ ℝ g] with t hf hg
      simp [Real.inner_apply, hf, hg]

private theorem spectralEval_norm (A : Observable H) (x : H)
    (f : C(spectrum ℝ A.1, ℝ)) :
    ‖A.spectralEval x f‖ = ‖f.toLp ℝ 2 (A.vectorSpectralMeasure x)‖ := by
  have h := congrArg Complex.re (A.spectralEval_inner x f f)
  rw [inner_self_eq_norm_sq, Complex.ofReal_re, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (A.spectralEval x f),
    norm_nonneg (f.toLp ℝ 2 (A.vectorSpectralMeasure x))]

/-- Continuous spectral functions are dense in the cyclic scalar L² space. -/
private theorem spectralDense (A : Observable H) (x : H) :
    DenseRange (ContinuousMap.toLp (E := ℝ) ℝ 2 (A.vectorSpectralMeasure x)) :=
  ContinuousMap.toLp_denseRange ℝ _ ℝ (by simp)

/-- The cyclic L² isometry extending evaluation of continuous spectral functions. -/
def spectralL2 (A : Observable H) (x : H) :
    Lp ℝ 2 (A.vectorSpectralMeasure x) →ₗᵢ[ℝ] H :=
  (A.spectralEval x).extendOfIsometry (A.spectralDense x) (A.spectralEval_norm x)

@[simp]
theorem spectralL2_toLp (A : Observable H) (x : H) (f : C(spectrum ℝ A.1, ℝ)) :
    A.spectralL2 x (f.toLp ℝ 2 (A.vectorSpectralMeasure x)) = cfcHom A.2 f x :=
  LinearMap.extendOfIsometry_eq (A.spectralEval x) (A.spectralDense x)
    (A.spectralEval_norm x) f

/-- The complex inner product of two real cyclic spectral vectors is their real L² pairing. -/
theorem spectralL2_inner (A : Observable H) (x : H)
    (u v : Lp ℝ 2 (A.vectorSpectralMeasure x)) :
    inner ℂ (A.spectralL2 x u) (A.spectralL2 x v) = Complex.ofReal (inner ℝ u v) := by
  refine (A.spectralDense x).induction_on₂
    (p := fun a b => inner ℂ (A.spectralL2 x a) (A.spectralL2 x b) =
      Complex.ofReal (inner ℝ a b)) ?_ ?_ u v
  · apply isClosed_eq
    · exact ((A.spectralL2 x).continuous.comp continuous_fst).inner
        ((A.spectralL2 x).continuous.comp continuous_snd)
    · exact Complex.continuous_ofReal.comp (continuous_fst.inner continuous_snd)
  · intro f g
    simpa only [spectralL2_toLp] using A.spectralEval_inner x f g

end Observable

end QuantumTheory
