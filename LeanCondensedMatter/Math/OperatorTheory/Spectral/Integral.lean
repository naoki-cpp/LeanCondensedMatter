import LeanCondensedMatter.Math.OperatorTheory.Spectral.ScalarMeasure
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Spectral integrals of real functions and spectral projections

For each vector, the continuous functional calculus preserves the scalar spectral
L² inner product. Density of continuous functions extends it uniquely to all of L².
Change of measure lets the same measurable function be evaluated in several cyclic
spaces, yielding linearity in the underlying Hilbert-space vector.
The resulting spectral operator integral is defined for real functions satisfying
an L² condition for every vector. Measurable-set indicators give spectral projections;
the normalized projection-valued measure is assembled in `POVM.SpectralResolution`.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped CompactlySupported ENNReal

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

namespace ContinuousLinearMap

private def spectralEval (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) :
    C(spectrum ℝ A.1, ℝ) →ₗ[ℝ] H where
  toFun f := cfcHom A.2 f x
  map_add' f g := by
    change cfcHom A.2 (f + g) x = _
    simp only [map_add, add_apply]
  map_smul' r f := by
    change cfcHom A.2 (r • f) x = _
    rw [map_smul]
    rfl

private theorem spectralEval_inner (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H)
    (f g : C(spectrum ℝ A.1, ℝ)) :
    inner ℂ (spectralEval A x f) (spectralEval A x g) =
      Complex.ofReal (inner ℝ (f.toLp 2 (vectorSpectralMeasure A x) ℝ)
        (g.toLp 2 (vectorSpectralMeasure A x) ℝ)) := by
  let μ := vectorSpectralMeasure A x
  have _hfg : Integrable (fun t => f t * g t) μ :=
    (f.continuous.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have _hgf : Integrable (fun t => g t * (starRingEnd ℝ) (f t)) (vectorSpectralMeasure A x) := by
    simpa [μ, mul_comm] using _hfg
  have h := integral_vectorSpectralMeasure A x
    (⟨f * g, HasCompactSupport.of_compactSpace _⟩ : C_c(spectrum ℝ A.1, ℝ))
  change Complex.ofReal (∫ t, f t * g t ∂μ) = inner ℂ x (cfcHom A.2 (f * g) x) at h
  calc
    _ = inner ℂ x (cfcHom A.2 (f * g) x) := by
      rw [map_mul]
      exact (cfcHom_predicate A.2 f).isSymmetric x (cfcHom A.2 g x)
    _ = Complex.ofReal (∫ t, f t * g t ∂μ) := h.symm
    _ = _ := by
      rw [MeasureTheory.ContinuousMap.inner_toLp]
      simp [μ, mul_comm]

private theorem spectralEval_norm (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H)
    (f : C(spectrum ℝ A.1, ℝ)) :
    ‖spectralEval A x f‖ = ‖f.toLp 2 (vectorSpectralMeasure A x) ℝ‖ := by
  have h := congrArg Complex.re (spectralEval_inner A x f f)
  rw [Complex.ofReal_re, real_inner_self_eq_norm_sq] at h
  have h' := (inner_self_eq_norm_sq (𝕜 := ℂ) (spectralEval A x f)).symm.trans h
  nlinarith [norm_nonneg (spectralEval A x f),
    norm_nonneg (f.toLp 2 (vectorSpectralMeasure A x) ℝ)]

/-- Continuous spectral functions are dense in the cyclic scalar L² space. -/
private theorem spectralDense (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) :
    DenseRange (ContinuousMap.toLp (E := ℝ) 2 (vectorSpectralMeasure A x) ℝ) :=
  ContinuousMap.toLp_denseRange ℝ _ ℝ (by simp)

/-- The cyclic L² isometry extending evaluation of continuous spectral functions. -/
def spectralL2 (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) :
    Lp ℝ 2 (vectorSpectralMeasure A x) →ₗᵢ[ℝ] H :=
  (spectralEval A x).extendOfIsometry (spectralDense A x) (spectralEval_norm A x)

@[simp]
theorem spectralL2_toLp (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H) (f : C(spectrum ℝ A.1, ℝ)) :
    spectralL2 A x (f.toLp 2 (vectorSpectralMeasure A x) ℝ) = cfcHom A.2 f x :=
  LinearMap.extendOfIsometry_eq (spectralEval A x) (spectralDense A x)
    (spectralEval_norm A x) f

/-- A real continuous spectral multiplier kills a vector exactly when it
vanishes almost everywhere for that vector's scalar spectral measure. -/
theorem cfc_apply_eq_zero_iff {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) (x : H)
    {f : ℝ → ℝ} (hf : ContinuousOn f (spectrum ℝ T)) :
    cfc f T x = 0 ↔ ∀ᵐ t : spectrum ℝ T ∂vectorSpectralMeasure ⟨T, hT⟩ x, f t = 0 := by
  let A : { S : H →L[ℂ] H // IsSelfAdjoint S } := ⟨T, hT⟩
  letI : IsFiniteMeasure (vectorSpectralMeasure A x) := vectorSpectralMeasure_isFiniteMeasure A x
  let g : C(spectrum ℝ A.1, ℝ) := ⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩
  rw [cfc_apply f T hT hf]
  change cfcHom A.2 g x = 0 ↔ _
  rw [← spectralL2_toLp A x g, map_eq_zero_iff _ (spectralL2 A x).injective, Lp.ext_iff]
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (vectorSpectralMeasure A x) g).congr_left.trans
    (Lp.coeFn_zero ℝ 2 (vectorSpectralMeasure A x)).congr_right

/-- The complex inner product of two real cyclic spectral vectors is their real L² pairing. -/
theorem spectralL2_inner (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (x : H)
    (u v : Lp ℝ 2 (vectorSpectralMeasure A x)) :
    inner ℂ (spectralL2 A x u) (spectralL2 A x v) = Complex.ofReal (inner ℝ u v) := by
  refine (spectralDense A x).induction_on₂
    (p := fun a b => inner ℂ (spectralL2 A x a) (spectralL2 A x b) =
      Complex.ofReal (inner ℝ a b)) ?_ ?_ u v
  · apply isClosed_eq <;> fun_prop
  · intro f g
    rw [spectralL2_toLp, spectralL2_toLp]
    exact spectralEval_inner A x f g

/-- The same scalar function can be restricted from a dominating measure. -/
private def restrictL2 {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (h : μ ≤ ν) :
    Lp ℝ 2 ν →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using h)

private theorem restrictL2_toLp {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    (h : μ ≤ ν) {f : X → ℝ} (hν : MemLp f 2 ν) (hμ : MemLp f 2 μ) :
    restrictL2 h (hν.toLp f) = hμ.toLp f :=
  Lp.ext ((Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) (by simp)
    (by simpa using h) (hν.toLp f)).trans
      ((h.absolutelyContinuous.ae_eq hν.coeFn_toLp).trans hμ.coeFn_toLp.symm))

/-- Evaluate a measurable spectral function on a vector, assuming square integrability. -/
private def spectralFunctionVector (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) (x : H) : H :=
  spectralL2 A x ((hf x).toLp f)

/-- Linearity extends from continuous functions using one measure dominating
the three cyclic vector measures. -/
private theorem spectralFunctionVector_smul_add (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) (c : ℂ) (x y : H) :
    spectralFunctionVector A f hf (c • x + y) =
      c • spectralFunctionVector A f hf x + spectralFunctionVector A f hf y := by
  let μ := vectorSpectralMeasure A x + vectorSpectralMeasure A y +
    vectorSpectralMeasure A (c • x + y)
  have hx : vectorSpectralMeasure A x ≤ μ :=
    (Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl)
  have hy : vectorSpectralMeasure A y ≤ μ :=
    (Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl)
  have hz : vectorSpectralMeasure A (c • x + y) ≤ μ := Measure.le_add_left le_rfl
  letI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have h (u : Lp ℝ 2 μ) :
      spectralL2 A (c • x + y) (restrictL2 hz u) =
        c • spectralL2 A x (restrictL2 hx u) + spectralL2 A y (restrictL2 hy u) := by
    refine (ContinuousMap.toLp_denseRange ℝ μ ℝ (by simp : (2 : ℝ≥0∞) ≠ ∞)).induction_on
      u ?_ ?_
    · exact isClosed_eq ((spectralL2 A (c • x + y)).continuous.comp (restrictL2 hz).continuous)
        ((((spectralL2 A x).continuous.comp (restrictL2 hx).continuous).const_smul c).add
          ((spectralL2 A y).continuous.comp (restrictL2 hy).continuous))
    · intro g
      have hmem : MemLp g 2 μ :=
        g.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hg {ν : Measure (spectrum ℝ A.1)} [IsFiniteMeasure ν] (hν : ν ≤ μ) :
          restrictL2 hν (g.toLp 2 μ ℝ) = g.toLp 2 ν ℝ :=
        restrictL2_toLp hν hmem (hmem.mono_measure hν)
      simp only [hg, spectralL2_toLp, map_add, map_smul]
  have hμ : MemLp f 2 μ := ((hf x).add_measure (hf y)).add_measure (hf (c • x + y))
  simpa only [spectralFunctionVector, restrictL2_toLp hx hμ (hf x),
    restrictL2_toLp hy hμ (hf y), restrictL2_toLp hz hμ (hf (c • x + y))] using h (hμ.toLp f)

/-- The diagonal pairing of the spectral integral is its scalar integral. -/
private theorem spectralFunctionVector_inner (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) (x : H) :
    inner ℂ (spectralFunctionVector A f hf x) x =
      Complex.ofReal (∫ t, f t ∂vectorSpectralMeasure A x) := by
  have _hi := (hf x).integrable (by norm_num)
  let μ := vectorSpectralMeasure A x
  let one := (1 : C(spectrum ℝ A.1, ℝ)).toLp 2 μ ℝ
  have h1 : spectralL2 A x one = x := by
    dsimp only [one, μ]
    rw [spectralL2_toLp, map_one]
    rfl
  calc
    _ = inner ℂ (spectralL2 A x ((hf x).toLp f)) (spectralL2 A x one) := by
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

private def spectralFunctionLinear (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) : H →ₗ[ℂ] H where
  toFun := spectralFunctionVector A f hf
  map_add' x y := by
    simpa only [one_smul] using spectralFunctionVector_smul_add A f hf (1 : ℂ) x y
  map_smul' c x := by
    have hzero : spectralFunctionVector A f hf 0 = 0 := by
      simpa using (spectralFunctionVector_smul_add A f hf 1 0 0).symm
    simpa only [add_zero, hzero, RingHom.id_apply] using
      spectralFunctionVector_smul_add A f hf c x 0

private theorem spectralFunctionLinear_symmetric (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) :
    (spectralFunctionLinear A f hf).IsSymmetric := by
  apply (LinearMap.isSymmetric_iff_inner_map_self_real _).mpr
  intro x
  have _hi := (hf x).integrable (by norm_num)
  change star (inner ℂ (spectralFunctionVector A f hf x) x) =
    inner ℂ (spectralFunctionVector A f hf x) x
  rw [spectralFunctionVector_inner A f hf x]
  simp

/-- The everywhere-defined real spectral integral is self-adjoint and bounded by
Hellinger–Toeplitz. No finite-dimensional or pure-point assumption is used. -/
def spectralOperatorIntegral (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) : { T : H →L[ℂ] H // IsSelfAdjoint T } :=
  ⟨⟨spectralFunctionLinear A f hf, (spectralFunctionLinear_symmetric A f hf).continuous⟩,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (spectralFunctionLinear_symmetric A f hf)⟩

theorem spectralOperatorIntegral_diagonal (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (f : spectrum ℝ A.1 → ℝ)
    (hf : ∀ x, MemLp f 2 (vectorSpectralMeasure A x)) (x : H) :
    diagonalExpectationValue (spectralOperatorIntegral A f hf).1
      (spectralOperatorIntegral A f hf).2 x = ∫ t, f t ∂vectorSpectralMeasure A x := by
  have _hi := (hf x).integrable (by norm_num)
  apply Complex.ofReal_injective
  rw [coe_diagonalExpectationValue]
  exact spectralFunctionVector_inner A f hf x

/-- The spectral projection associated with a measurable set. -/
def spectralEvent (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) : { T : H →L[ℂ] H // IsSelfAdjoint T } :=
  spectralOperatorIntegral A (s.indicator 1) fun _ =>
    memLp_indicator_const 2 hs.nullMeasurableSet 1 (Or.inr (measure_ne_top _ _))

/-- Its diagonal matrix elements are scalar spectral masses. -/
theorem spectralEvent_diagonal (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    diagonalExpectationValue (spectralEvent A s hs).1 (spectralEvent A s hs).2 x =
      (vectorSpectralMeasure A x).real s := by
  have _hi : Integrable (s.indicator (1 : spectrum ℝ A.1 → ℝ)) (vectorSpectralMeasure A x) :=
    (integrable_const (1 : ℝ)).indicator hs
  rw [spectralEvent, spectralOperatorIntegral_diagonal, integral_indicator_one hs]

private theorem spectralEvent_apply (A : { T : H →L[ℂ] H // IsSelfAdjoint T }) (s : Set (spectrum ℝ A.1))
    (hs : MeasurableSet s) (x : H) :
    (spectralEvent A s hs).1 x =
      spectralL2 A x (indicatorConstLp 2 hs (measure_ne_top (vectorSpectralMeasure A x) s)
        (1 : ℝ)) := rfl

/-- Spectral projections multiply by intersection of measurable events. -/
theorem spectralEvent_mul (A : { T : H →L[ℂ] H // IsSelfAdjoint T })
    (s t : Set (spectrum ℝ A.1)) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (spectralEvent A s hs).1 * (spectralEvent A t ht).1 =
      (spectralEvent A (s ∩ t) (hs.inter ht)).1 := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change inner ℂ ((spectralEvent A s hs).1 ((spectralEvent A t ht).1 x)) x =
    inner ℂ ((spectralEvent A (s ∩ t) (hs.inter ht)).1 x) x
  rw [(spectralEvent A s hs).2.isSymmetric.apply_clm, spectralEvent_apply A t ht,
    spectralEvent_apply A s hs, spectralL2_inner A,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one,
    Set.inter_comm t s, ← spectralEvent_diagonal A (s ∩ t) (hs.inter ht) x,
    coe_diagonalExpectationValue]

end ContinuousLinearMap
