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
    simp only [map_add, ContinuousLinearMap.add_apply]
  map_smul' r f := by
    change cfcHom A.2 (r • f) x = _
    rw [map_smul]
    rfl

private theorem spectralEval_inner (A : Observable H) (x : H)
    (f g : C(spectrum ℝ A.1, ℝ)) :
    inner ℂ (A.spectralEval x f) (A.spectralEval x g) =
      Complex.ofReal (inner ℝ (f.toLp 2 (A.vectorSpectralMeasure x) ℝ)
        (g.toLp 2 (A.vectorSpectralMeasure x) ℝ)) := by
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
      filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with t hf hg
      simp [Real.inner_apply, hf, hg]

private theorem spectralEval_norm (A : Observable H) (x : H)
    (f : C(spectrum ℝ A.1, ℝ)) :
    ‖A.spectralEval x f‖ = ‖f.toLp 2 (A.vectorSpectralMeasure x) ℝ‖ := by
  have h := congrArg Complex.re (A.spectralEval_inner x f f)
  rw [inner_self_eq_norm_sq, Complex.ofReal_re, real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (A.spectralEval x f),
    norm_nonneg (f.toLp 2 (A.vectorSpectralMeasure x) ℝ)]

/-- Continuous spectral functions are dense in the cyclic scalar L² space. -/
private theorem spectralDense (A : Observable H) (x : H) :
    DenseRange (ContinuousMap.toLp (E := ℝ) 2 (A.vectorSpectralMeasure x) ℝ) :=
  ContinuousMap.toLp_denseRange ℝ _ ℝ (by simp)

/-- The cyclic L² isometry extending evaluation of continuous spectral functions. -/
def spectralL2 (A : Observable H) (x : H) :
    Lp ℝ 2 (A.vectorSpectralMeasure x) →ₗᵢ[ℝ] H :=
  (A.spectralEval x).extendOfIsometry (A.spectralDense x) (A.spectralEval_norm x)

@[simp]
theorem spectralL2_toLp (A : Observable H) (x : H) (f : C(spectrum ℝ A.1, ℝ)) :
    A.spectralL2 x (f.toLp 2 (A.vectorSpectralMeasure x) ℝ) = cfcHom A.2 f x :=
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

/-- The same scalar function can be restricted from a dominating measure. -/
private def restrictL2 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (h : μ ≤ ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using h)

private theorem restrictL2_toLp {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ ≤ ν) {f : X → ℝ} (hν : MemLp f 2 ν) (hμ : MemLp f 2 μ) :
    restrictL2 h (hν.toLp f) = hμ.toLp f := by
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using h) (hν.toLp f)).trans
    ((h.absolutelyContinuous.ae_eq hν.coeFn_toLp).trans hμ.coeFn_toLp.symm)

private theorem restrictL2_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) (f : C(X, ℝ)) :
    restrictL2 h (f.toLp 2 ν ℝ) = f.toLp 2 μ ℝ := by
  apply Lp.ext
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using h) (f.toLp 2 ν ℝ)).trans
    ((h.absolutelyContinuous.ae_eq (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν f)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f).symm)

/-- Evaluate a measurable spectral function on a vector, assuming square integrability. -/
def spectralFunctionVector (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x : H) : H :=
  A.spectralL2 x ((hf x).toLp f)

private theorem spectralFunctionVector_add (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x y : H) :
    A.spectralFunctionVector f hf (x + y) =
      A.spectralFunctionVector f hf x + A.spectralFunctionVector f hf y := by
  let μ := A.vectorSpectralMeasure x + A.vectorSpectralMeasure y +
    A.vectorSpectralMeasure (x + y)
  have hx : A.vectorSpectralMeasure x ≤ μ :=
    (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have hy : A.vectorSpectralMeasure y ≤ μ :=
    (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hz : A.vectorSpectralMeasure (x + y) ≤ μ := Measure.le_add_left le_rfl
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have h (u : Lp ℝ 2 μ) :
      A.spectralL2 (x + y) (restrictL2 hz u) =
        A.spectralL2 x (restrictL2 hx u) + A.spectralL2 y (restrictL2 hy u) := by
    refine (ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (2 : ℝ≥0∞) ≠ ∞)).induction_on
      u ?_ ?_
    · exact isClosed_eq ((A.spectralL2 (x + y)).continuous.comp (restrictL2 hz).continuous)
        (((A.spectralL2 x).continuous.comp (restrictL2 hx).continuous).add
          ((A.spectralL2 y).continuous.comp (restrictL2 hy).continuous))
    · intro g
      simp only [restrictL2_continuous, spectralL2_toLp, map_add]
  have hμ : MemLp f 2 μ := ((hf x).add_measure (hf y)).add_measure (hf (x + y))
  simpa only [spectralFunctionVector, restrictL2_toLp hx hμ (hf x),
    restrictL2_toLp hy hμ (hf y), restrictL2_toLp hz hμ (hf (x + y))] using h (hμ.toLp f)

private theorem spectralFunctionVector_smul (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (c : ℂ) (x : H) :
    A.spectralFunctionVector f hf (c • x) = c • A.spectralFunctionVector f hf x := by
  let μ := A.vectorSpectralMeasure x + A.vectorSpectralMeasure (c • x)
  have hx : A.vectorSpectralMeasure x ≤ μ := Measure.le_add_right le_rfl
  have hz : A.vectorSpectralMeasure (c • x) ≤ μ := Measure.le_add_left le_rfl
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have h (u : Lp ℝ 2 μ) :
      A.spectralL2 (c • x) (restrictL2 hz u) = c • A.spectralL2 x (restrictL2 hx u) := by
    refine (ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (2 : ℝ≥0∞) ≠ ∞)).induction_on
      u ?_ ?_
    · exact isClosed_eq ((A.spectralL2 (c • x)).continuous.comp (restrictL2 hz).continuous)
        (((A.spectralL2 x).continuous.comp (restrictL2 hx).continuous).const_smul c)
    · intro g
      simp only [restrictL2_continuous, spectralL2_toLp, map_smul]
  have hμ : MemLp f 2 μ := (hf x).add_measure (hf (c • x))
  simpa only [spectralFunctionVector, restrictL2_toLp hx hμ (hf x),
    restrictL2_toLp hz hμ (hf (c • x))] using h (hμ.toLp f)

private theorem spectralL2_one (A : Observable H) (x : H) :
    A.spectralL2 x ((memLp_const (p := (2 : ℝ≥0∞)) (μ := A.vectorSpectralMeasure x)
      (1 : ℝ)).toLp (fun _ => 1)) = x := by
  have h : (memLp_const (p := (2 : ℝ≥0∞)) (μ := A.vectorSpectralMeasure x)
      (1 : ℝ)).toLp (fun _ => 1) =
      (1 : C(spectrum ℝ A.1, ℝ)).toLp 2 (A.vectorSpectralMeasure x) ℝ := by
    apply Lp.ext
    exact (MemLp.coeFn_toLp _).trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ 1).symm
  rw [h, spectralL2_toLp, map_one]
  rfl

/-- The diagonal pairing of the spectral integral is its scalar integral. -/
theorem spectralFunctionVector_inner (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x : H) :
    inner ℂ (A.spectralFunctionVector f hf x) x =
      Complex.ofReal (∫ t, f t ∂A.vectorSpectralMeasure x) := by
  calc
    _ = inner ℂ (A.spectralL2 x ((hf x).toLp f))
        (A.spectralL2 x ((memLp_const (p := (2 : ℝ≥0∞)) (μ := A.vectorSpectralMeasure x)
          (1 : ℝ)).toLp (fun _ => 1))) := by simp only [spectralL2_one, spectralFunctionVector]
    _ = _ := by
      rw [spectralL2_inner, L2.inner_def]
      apply congrArg Complex.ofReal
      apply integral_congr_ae
      filter_upwards [(hf x).coeFn_toLp,
        (memLp_const (p := (2 : ℝ≥0∞)) (μ := A.vectorSpectralMeasure x) (1 : ℝ)).coeFn_toLp]
        with t ht h1
      simp [Real.inner_apply, ht, h1]
 
private def spectralFunctionLinear (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) : H →ₗ[ℂ] H where
  toFun := A.spectralFunctionVector f hf
  map_add' := A.spectralFunctionVector_add f hf
  map_smul' := A.spectralFunctionVector_smul f hf

private theorem spectralFunctionLinear_symmetric (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) :
    (A.spectralFunctionLinear f hf).IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro x
  change star (inner ℂ (A.spectralFunctionVector f hf x) x) = _
  rw [A.spectralFunctionVector_inner f hf x]
  simp

/-- The everywhere-defined real spectral integral is self-adjoint and bounded by
Hellinger–Toeplitz. No finite-dimensional or pure-point assumption is used. -/
def spectralOperatorIntegral (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) : Observable H :=
  ⟨⟨A.spectralFunctionLinear f hf, (A.spectralFunctionLinear_symmetric f hf).continuous⟩,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (A.spectralFunctionLinear_symmetric f hf)⟩

theorem spectralOperatorIntegral_diagonal (A : Observable H) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x : H) :
    diagonalExpectationValue (A.spectralOperatorIntegral f hf).1
      (A.spectralOperatorIntegral f hf).2 x = ∫ t, f t ∂A.vectorSpectralMeasure x := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue]
  exact A.spectralFunctionVector_inner f hf x

/-- Continuous functions recover the original continuous functional calculus. -/
theorem spectralOperatorIntegral_continuous (A : Observable H) (f : C(spectrum ℝ A.1, ℝ))
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) :
    (A.spectralOperatorIntegral f hf).1 = cfcHom A.2 f := by
  ext x
  change A.spectralL2 x ((hf x).toLp f) = _
  rw [show (hf x).toLp f = f.toLp 2 (A.vectorSpectralMeasure x) ℝ from
    Lp.ext ((hf x).coeFn_toLp.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ f).symm)]
  exact A.spectralL2_toLp x f

end Observable

end QuantumTheory
