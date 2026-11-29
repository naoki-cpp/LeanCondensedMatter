import LeanCondensedMatter.Analysis.Operator.Spectral.ScalarSpectral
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

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace selfAdjoint

private def spectralEval (A : selfAdjoint (H →L[ℂ] H)) (x : H) :
    C(spectrum ℝ A.1, ℝ) →ₗ[ℝ] H where
  toFun f := cfcHom A.2 f x
  map_add' f g := by
    change cfcHom A.2 (f + g) x = _
    simp only [map_add, add_apply]
  map_smul' r f := by
    change cfcHom A.2 (r • f) x = _
    rw [map_smul]
    rfl

private theorem spectralEval_inner (A : selfAdjoint (H →L[ℂ] H)) (x : H)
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
      rw [MeasureTheory.ContinuousMap.inner_toLp]
      simp [mul_comm]

private theorem spectralEval_norm (A : selfAdjoint (H →L[ℂ] H)) (x : H)
    (f : C(spectrum ℝ A.1, ℝ)) :
    ‖A.spectralEval x f‖ = ‖f.toLp 2 (A.vectorSpectralMeasure x) ℝ‖ := by
  have h := congrArg Complex.re (A.spectralEval_inner x f f)
  rw [Complex.ofReal_re, real_inner_self_eq_norm_sq] at h
  have h' := (inner_self_eq_norm_sq (𝕜 := ℂ) (A.spectralEval x f)).symm.trans h
  nlinarith [norm_nonneg (A.spectralEval x f),
    norm_nonneg (f.toLp 2 (A.vectorSpectralMeasure x) ℝ)]

/-- Continuous spectral functions are dense in the cyclic scalar L² space. -/
private theorem spectralDense (A : selfAdjoint (H →L[ℂ] H)) (x : H) :
    DenseRange (ContinuousMap.toLp (E := ℝ) 2 (A.vectorSpectralMeasure x) ℝ) :=
  ContinuousMap.toLp_denseRange ℝ _ ℝ (by simp)

/-- The cyclic L² isometry extending evaluation of continuous spectral functions. -/
def spectralL2 (A : selfAdjoint (H →L[ℂ] H)) (x : H) :
    Lp ℝ 2 (A.vectorSpectralMeasure x) →ₗᵢ[ℝ] H :=
  (A.spectralEval x).extendOfIsometry (A.spectralDense x) (A.spectralEval_norm x)

@[simp]
theorem spectralL2_toLp (A : selfAdjoint (H →L[ℂ] H)) (x : H) (f : C(spectrum ℝ A.1, ℝ)) :
    A.spectralL2 x (f.toLp 2 (A.vectorSpectralMeasure x) ℝ) = cfcHom A.2 f x :=
  LinearMap.extendOfIsometry_eq (A.spectralEval x) (A.spectralDense x)
    (A.spectralEval_norm x) f

/-- The complex inner product of two real cyclic spectral vectors is their real L² pairing. -/
theorem spectralL2_inner (A : selfAdjoint (H →L[ℂ] H)) (x : H)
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
    rw [spectralL2_toLp, spectralL2_toLp]
    change inner ℂ (A.spectralEval x f) (A.spectralEval x g) = _
    exact A.spectralEval_inner x f g

/-- The same scalar function can be restricted from a dominating measure. -/
private def restrictL2 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (h : μ ≤ ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using h)

private theorem restrictL2_eq {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ ≤ ν) {u : Lp ℝ 2 ν} {v : Lp ℝ 2 μ} (huv : (u : X → ℝ) =ᵐ[μ] v) :
    restrictL2 h u = v :=
  Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using h) u).trans huv)

private theorem restrictL2_toLp {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ ≤ ν) {f : X → ℝ} (hν : MemLp f 2 ν) (hμ : MemLp f 2 μ) :
    restrictL2 h (hν.toLp f) = hμ.toLp f :=
  restrictL2_eq h ((h.absolutelyContinuous.ae_eq hν.coeFn_toLp).trans hμ.coeFn_toLp.symm)

private theorem restrictL2_continuous {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ ≤ ν) (f : C(X, ℝ)) :
    restrictL2 h (f.toLp 2 ν ℝ) = f.toLp 2 μ ℝ := by
  let hν : MemLp f 2 ν := f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let hμ : MemLp f 2 μ := f.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact restrictL2_toLp h hν hμ

/-- Evaluate a measurable spectral function on a vector, assuming square integrability. -/
private def spectralFunctionVector (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x : H) : H :=
  A.spectralL2 x ((hf x).toLp f)

/-- Linearity extends from continuous functions using one measure dominating
the three cyclic vector measures. -/
private theorem spectralFunctionVector_smul_add (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (c : ℂ) (x y : H) :
    A.spectralFunctionVector f hf (c • x + y) =
      c • A.spectralFunctionVector f hf x + A.spectralFunctionVector f hf y := by
  let μ := A.vectorSpectralMeasure x + A.vectorSpectralMeasure y +
    A.vectorSpectralMeasure (c • x + y)
  have hx : A.vectorSpectralMeasure x ≤ μ :=
    (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have hy : A.vectorSpectralMeasure y ≤ μ :=
    (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hz : A.vectorSpectralMeasure (c • x + y) ≤ μ := Measure.le_add_left le_rfl
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have h (u : Lp ℝ 2 μ) :
      A.spectralL2 (c • x + y) (restrictL2 hz u) =
        c • A.spectralL2 x (restrictL2 hx u) + A.spectralL2 y (restrictL2 hy u) := by
    refine (ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (2 : ℝ≥0∞) ≠ ∞)).induction_on
      u ?_ ?_
    · exact isClosed_eq ((A.spectralL2 (c • x + y)).continuous.comp (restrictL2 hz).continuous)
        ((((A.spectralL2 x).continuous.comp (restrictL2 hx).continuous).const_smul c).add
          ((A.spectralL2 y).continuous.comp (restrictL2 hy).continuous))
    · intro g
      simp only [restrictL2_continuous, spectralL2_toLp, map_add, map_smul]
  have hμ : MemLp f 2 μ := ((hf x).add_measure (hf y)).add_measure (hf (c • x + y))
  simpa only [spectralFunctionVector, restrictL2_toLp hx hμ (hf x),
    restrictL2_toLp hy hμ (hf y), restrictL2_toLp hz hμ (hf (c • x + y))] using h (hμ.toLp f)

/-- The diagonal pairing of the spectral integral is its scalar integral. -/
private theorem spectralFunctionVector_inner (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x : H) :
    inner ℂ (A.spectralFunctionVector f hf x) x =
      Complex.ofReal (∫ t, f t ∂A.vectorSpectralMeasure x) := by
  let μ := A.vectorSpectralMeasure x
  let one := (1 : C(spectrum ℝ A.1, ℝ)).toLp 2 μ ℝ
  have h1 : A.spectralL2 x one = x := by
    dsimp only [one, μ]
    rw [spectralL2_toLp, map_one]
    rfl
  calc
    _ = inner ℂ (A.spectralL2 x ((hf x).toLp f)) (A.spectralL2 x one) := by
      rw [h1]
      rfl
    _ = _ := by
      rw [spectralL2_inner, L2.inner_def]
      apply congrArg Complex.ofReal
      apply integral_congr_ae
      filter_upwards [(hf x).coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (1 : C(spectrum ℝ A.1, ℝ))]
        with t ht h₁
      change inner ℝ (((hf x).toLp f) t) (one t) = f t
      rw [ht, show one t = 1 from h₁, Real.inner_apply, mul_one]

private def spectralFunctionLinear (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) : H →ₗ[ℂ] H where
  toFun := A.spectralFunctionVector f hf
  map_add' x y := by
    simpa only [one_smul] using A.spectralFunctionVector_smul_add f hf (1 : ℂ) x y
  map_smul' c x := by
    have h := A.spectralFunctionVector_smul_add f hf (1 : ℂ) 0 0
    simp only [one_smul, zero_add] at h
    have hzero : A.spectralFunctionVector f hf 0 = 0 :=
      add_left_cancel (h.symm.trans (add_zero _).symm)
    simpa only [add_zero, hzero, RingHom.id_apply] using
      A.spectralFunctionVector_smul_add f hf c x 0

private theorem spectralFunctionLinear_symmetric (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) :
    (A.spectralFunctionLinear f hf).IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro x
  change star (inner ℂ (A.spectralFunctionVector f hf x) x) =
    inner ℂ (A.spectralFunctionVector f hf x) x
  rw [A.spectralFunctionVector_inner f hf x]
  simp

/-- The everywhere-defined real spectral integral is self-adjoint and bounded by
Hellinger–Toeplitz. No finite-dimensional or pure-point assumption is used. -/
def spectralOperatorIntegral (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) : selfAdjoint (H →L[ℂ] H) :=
  ⟨⟨A.spectralFunctionLinear f hf, (A.spectralFunctionLinear_symmetric f hf).continuous⟩,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (A.spectralFunctionLinear_symmetric f hf)⟩

theorem spectralOperatorIntegral_diagonal (A : selfAdjoint (H →L[ℂ] H)) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (A.vectorSpectralMeasure x)) (x : H) :
    diagonalExpectationValue (A.spectralOperatorIntegral f hf).1
      (A.spectralOperatorIntegral f hf).2 x = ∫ t, f t ∂A.vectorSpectralMeasure x := by
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue]
  exact A.spectralFunctionVector_inner f hf x

private theorem spectralIndicator_memLp (A : selfAdjoint (H →L[ℂ] H)) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    MemLp (s.indicator (1 : spectrum ℝ A.1 → ℝ)) 2 (A.vectorSpectralMeasure x) :=
  memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))

/-- The spectral projection associated with a measurable set. -/
def spectralEvent (A : selfAdjoint (H →L[ℂ] H)) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : selfAdjoint (H →L[ℂ] H) :=
  A.spectralOperatorIntegral (s.indicator 1) (A.spectralIndicator_memLp s hs)

/-- Its diagonal matrix elements are scalar spectral masses. -/
theorem spectralEvent_diagonal (A : selfAdjoint (H →L[ℂ] H)) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    diagonalExpectationValue (A.spectralEvent s hs).1 (A.spectralEvent s hs).2 x =
      (A.vectorSpectralMeasure x).real s := by
  rw [spectralEvent, spectralOperatorIntegral_diagonal, integral_indicator_one hs]

private theorem spectralEvent_apply (A : selfAdjoint (H →L[ℂ] H)) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    (A.spectralEvent s hs).1 x =
      A.spectralL2 x (indicatorConstLp 2 hs (measure_ne_top (A.vectorSpectralMeasure x) s)
        (1 : ℝ)) := rfl

/-- Spectral projections multiply by intersection of measurable events. -/
theorem spectralEvent_mul (A : selfAdjoint (H →L[ℂ] H))
    (s t : Set (spectrum ℝ A.1)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (A.spectralEvent s hs).1 * (A.spectralEvent t ht).1 =
      (A.spectralEvent (s ∩ t) (hs.inter ht)).1 := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change inner ℂ ((A.spectralEvent s hs).1 ((A.spectralEvent t ht).1 x)) x =
    inner ℂ ((A.spectralEvent (s ∩ t) (hs.inter ht)).1 x) x
  rw [(A.spectralEvent s hs).2.isSymmetric, A.spectralEvent_apply t ht,
    A.spectralEvent_apply s hs, A.spectralL2_inner,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    Set.inter_comm t s, ← A.spectralEvent_diagonal (s ∩ t) (hs.inter ht) x,
    coe_diagonalExpectationValue]

end selfAdjoint
