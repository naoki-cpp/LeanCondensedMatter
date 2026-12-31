import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Algebra.Order.Antidiag.Prod
import LeanCondensedMatter.Math.RingTheory.PowerSeries.ExponentialGeneratingFunction
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.RCLike.Basic

set_option linter.style.header false

/-!
# Taylor series of complex analytic functions

The formal Taylor series at zero is formed from the factorial-normalized
iterated derivatives. On analytic germs it preserves multiplication,
subtraction and inversion at a nonzero constant term. No global
convergence of a quotient is assumed.
-/

open scoped BigOperators Topology
open MeasureTheory

/-- A continuous linear map preserves a convergent weighted sum term by term. -/
theorem HasSum.map_weighted {ι R E F : Type*} [Semiring R]
    [AddCommMonoid E] [Module R E] [TopologicalSpace E]
    [AddCommMonoid F] [Module R F] [TopologicalSpace F]
    {w : ι → R} {c : ι → E} {x : E}
    (h : HasSum (fun i => w i • c i) x) (L : E →L[R] F) :
    HasSum (fun i => w i • L (c i)) (L x) := by
  simpa only [Function.comp_def, map_smul] using h.map L L.continuous

section
variable {R A : Type*} [CommSemiring R] [NormedRing A] [Algebra R A]

/-- Inserting a fixed operator on the right preserves absolute convergence. -/
theorem hasSum_weighted_mul_right {ι : Type*} {w : ι → R} {f : ι → A} {F : A} (B : A)
    (hf : HasSum (fun n => w n • f n) F ∧ Summable (fun n => ‖w n • f n‖)) :
    HasSum (fun n => w n • (f n * B)) (F * B) ∧
      Summable (fun n => ‖w n • (f n * B)‖) := by
  simp only [← smul_mul_assoc]
  exact ⟨hf.1.mul_right B, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_mul_le _ _) (hf.2.mul_right ‖B‖)⟩

end

/-- A continuous bilinear map convolves absolutely convergent power series.
Absolute convergence of the result permits repeated ordered products. -/
theorem hasSum_pow_smul_cauchy {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
    {f : ℕ → E} {g : ℕ → F} {u : E} {v : F} (z : 𝕜) (B : E →L[𝕜] F →L[𝕜] G)
    (hf : HasSum (fun i => z ^ i • f i) u ∧ Summable (fun i => ‖z ^ i • f i‖))
    (hg : HasSum (fun j => z ^ j • g j) v ∧ Summable (fun j => ‖z ^ j • g j‖)) :
    HasSum (fun n => z ^ n • ∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k))) (B u v) ∧
      Summable (fun n => ‖z ^ n • ∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k))‖) := by
  let x (i : ℕ) := z ^ i • f i
  let y (j : ℕ) := z ^ j • g j
  have bound : Summable fun ij : ℕ × ℕ => ‖B‖ * ‖x ij.1‖ * ‖y ij.2‖ :=
    (hf.2.mul_left ‖B‖).mul_of_nonneg hg.2 (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => norm_nonneg _)
  have hs : Summable fun ij : ℕ × ℕ => B (x ij.1) (y ij.2) :=
    Summable.of_norm_bounded bound fun _ => B.le_opNorm₂ _ _
  have h := hs.hasSum.prod_fiberwise (g := fun i => B (x i) v)
    (fun i => hg.1.map (B (x i)) (B (x i)).continuous)
  have ht : HasSum (fun ij : ℕ × ℕ => B (x ij.1) (y ij.2)) (B u v) :=
    h.unique (hf.1.map (B.flip v) (B.flip v).continuous) ▸ hs.hasSum
  have hw (n : ℕ) : z ^ n • (∑ k ∈ Finset.range (n + 1), B (f k) (g (n - k))) =
      ∑ ij ∈ Finset.antidiagonal n, B (x ij.1) (y ij.2) := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => B (f i) (g j)),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun ij hij => ?_
    simp only [x, y, map_smul, smul_apply, smul_smul, ← pow_add]
    rw [add_comm ij.2 ij.1, Finset.mem_antidiagonal.mp hij]
  simp_rw [hw]
  constructor
  · refine (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr ht).sigma ?_
    intro n
    rw [← Finset.sum_finset_coe]
    exact hasSum_fintype _
  · have hb := summable_sum_mul_antidiagonal_of_summable_mul
      (f := fun i => ‖B‖ * ‖x i‖) (g := fun j => ‖y j‖) bound
    refine hb.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => B.le_opNorm₂ _ _)

/-- The Taylor coefficients of a continuous bilinear pairing are the Cauchy
product of the two local expansions, with no basis required in either space. -/
theorem HasFPowerSeriesAt.bilinear_pairing {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → E} {g : ℂ → F} {p : FormalMultilinearSeries ℂ ℂ E}
    {q : FormalMultilinearSeries ℂ ℂ F} {a : ℂ}
    (hf : HasFPowerSeriesAt f p a) (hg : HasFPowerSeriesAt g q a)
    (B : E →L[ℂ] F →L[ℂ] ℂ) :
    HasFPowerSeriesAt (fun z => B (f z) (g z)) (.ofScalars ℂ fun n =>
      ∑ ij ∈ Finset.antidiagonal n, B (p.coeff ij.1) (q.coeff ij.2)) a := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hf, hasFPowerSeriesAt_iff.mp hg,
    Metric.eball_mem_nhds 0 hf.radius_pos, Metric.eball_mem_nhds 0 hg.radius_pos]
    with z hx hy hp hq
  have sx : Summable fun i => ‖z ^ i • p.coeff i‖ := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using p.summable_norm_apply hp
  have sy : Summable fun j => ‖z ^ j • q.coeff j‖ := by
    simpa only [FormalMultilinearSeries.apply_eq_pow_smul_coeff] using q.summable_norm_apply hq
  simp only [FormalMultilinearSeries.coeff_ofScalars,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => B (p.coeff i) (q.coeff j))]
  exact (hasSum_pow_smul_cauchy (f := p.coeff) (g := q.coeff) z B ⟨hx, sx⟩ ⟨hy, sy⟩).1

/-- A real or complex scalar power series summing to `f` everywhere has infinite radius.
Summability at each nonnegative real argument gives the required norm bound. -/
theorem HasFPowerSeriesOnBall.of_hasSum_pow_mul {𝕜 : Type*} [RCLike 𝕜]
    {f : 𝕜 → 𝕜} {c : ℕ → 𝕜} (h : ∀ z, HasSum (fun n => z ^ n * c n) (f z)) :
    HasFPowerSeriesOnBall f (.ofScalars 𝕜 c) 0 ⊤ := by
  refine ⟨?_, by simp, ?_⟩
  · apply ge_of_eq
    apply FormalMultilinearSeries.radius_eq_top_of_summable_norm
    intro r
    simpa only [norm_mul, norm_pow, RCLike.norm_of_nonneg r.coe_nonneg, mul_comm,
      FormalMultilinearSeries.ofScalars_norm] using (h (r : ℝ)).summable.norm
  · intro z _
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add, mul_comm]
      using h z

namespace PowerSeries

noncomputable section

/-- The formal Taylor coefficients at zero, without a convergence assertion. -/
def taylorSeries (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun n => iteratedDeriv n f 0 / (n.factorial : ℂ))

@[simp]
theorem egfCoeff_taylorSeries (f : ℂ → ℂ) (n : ℕ) :
    egfCoeff (taylorSeries f) n = iteratedDeriv n f 0 := by
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  rw [egfCoeff, taylorSeries, coeff_mk, mul_comm, div_mul_cancel₀ _ h]

private theorem ext_of_egfCoeff {f g : PowerSeries ℂ}
    (h : ∀ n, egfCoeff f n = egfCoeff g n) : f = g := by
  ext n
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hn (h n)

theorem taylorSeries_eq_mk_of_hasFPowerSeriesAt
    {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (h : HasFPowerSeriesAt f p 0) :
    taylorSeries f = PowerSeries.mk (fun n => p.coeff n) := by
  obtain ⟨r, hr⟩ := h
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, egfCoeff, coeff_mk]
  have hfactor := hr.factorial_smul (1 : ℂ) n
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hfactor,
    FormalMultilinearSeries.apply_eq_pow_smul_coeff]
  simp only [one_pow, one_smul, nsmul_eq_mul]

/-- A scalar formal series represents an analytic germ at zero exactly when its coefficients
are the Taylor coefficients of that germ. The equality of formal series alone is not enough. -/
theorem hasFPowerSeriesAt_coeff_iff {f : ℂ → ℂ} {p : PowerSeries ℂ} :
    HasFPowerSeriesAt f (.ofScalars ℂ (fun n => coeff n p)) 0 ↔
      AnalyticAt ℂ f 0 ∧ taylorSeries f = p := by
  constructor
  · exact fun h => ⟨h.analyticAt, PowerSeries.ext fun n => by
      rw [taylorSeries_eq_mk_of_hasFPowerSeriesAt h, coeff_mk,
        FormalMultilinearSeries.coeff_ofScalars]⟩
  · rintro ⟨⟨q, hq⟩, rfl⟩
    rw [taylorSeries_eq_mk_of_hasFPowerSeriesAt hq]
    convert hq using 1
    refine FormalMultilinearSeries.ext fun n => ContinuousMultilinearMap.ext fun x => ?_
    simp only [FormalMultilinearSeries.apply_eq_prod_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, coeff_mk]

@[simp]
theorem constantCoeff_taylorSeries (f : ℂ → ℂ) :
    constantCoeff (taylorSeries f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff, taylorSeries, coeff_mk]
  simp

/-- Taking the formal Taylor series at zero commutes with differentiation. -/
theorem taylorSeries_deriv (f : ℂ → ℂ) :
    taylorSeries (deriv f) = derivative (taylorSeries f) := by
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_derivative, egfCoeff_taylorSeries, egfCoeff_taylorSeries, iteratedDeriv_succ']

theorem taylorSeries_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f * g) = taylorSeries f * taylorSeries g := by
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, egfCoeff_mul]
  simp only [egfCoeff_taylorSeries]

theorem taylorSeries_add {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f + g) = taylorSeries f + taylorSeries g := by
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, iteratedDeriv_add hf.contDiffAt hg.contDiffAt]
  rw [← egfCoeff_taylorSeries f n, ← egfCoeff_taylorSeries g n]
  simp only [egfCoeff, map_add, mul_add]

theorem taylorSeries_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeries (f - g) = taylorSeries f - taylorSeries g := by
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries, iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  rw [← egfCoeff_taylorSeries f n, ← egfCoeff_taylorSeries g n]
  simp only [egfCoeff, map_sub, mul_sub]

theorem taylorSeries_inv {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 ≠ 0) :
    taylorSeries f⁻¹ = (taylorSeries f)⁻¹ := by
  have hZ : constantCoeff (taylorSeries f) ≠ 0 := by
    simpa only [constantCoeff_taylorSeries] using h0
  apply (eq_inv_iff_mul_eq_one hZ).2
  rw [← taylorSeries_mul (hf.inv h0) hf]
  have heq : (f⁻¹ * f) =ᶠ[𝓝 (0 : ℂ)] (fun _ => (1 : ℂ)) := by
    filter_upwards [hf.continuousAt.eventually_ne h0] with z hz
    change (f z)⁻¹ * f z = 1
    exact inv_mul_cancel₀ hz
  ext n
  rw [taylorSeries, coeff_mk, heq.iteratedDeriv_eq n, iteratedDeriv_const]
  cases n with
  | zero => simp
  | succ n => simp

/-- Local scalar expansions give the formal quotient when the denominator is nonzero
at the center. No common global domain of convergence is required. -/
theorem taylorSeries_mul_inv_of_hasFPowerSeriesAt {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasFPowerSeriesAt f (.ofScalars ℂ a) 0)
    (hg : HasFPowerSeriesAt g (.ofScalars ℂ b) 0) (h0 : g 0 ≠ 0) :
    taylorSeries (f * g⁻¹) = PowerSeries.mk a * (PowerSeries.mk b)⁻¹ := by
  rw [taylorSeries_mul hf.analyticAt (hg.analyticAt.inv h0),
    taylorSeries_inv hg.analyticAt h0, taylorSeries_eq_mk_of_hasFPowerSeriesAt hf,
    taylorSeries_eq_mk_of_hasFPowerSeriesAt hg]
  simp only [FormalMultilinearSeries.coeff_ofScalars]

/-- Finite weighted sums of analytic germs commute with formation of the
formal Taylor series. The weights may be arbitrary complex scalars. -/
theorem taylorSeries_finiteWeightedSum {Ω : Type*} [Fintype Ω]
    (w : Ω → ℂ) (f : Ω → ℂ → ℂ) (hf : ∀ ω, AnalyticAt ℂ (f ω) 0) :
    taylorSeries (fun z => LinearMap.finiteWeightedSum w (fun ω => f ω z)) =
      LinearMap.finiteWeightedSum w (fun ω => taylorSeries (f ω)) := by
  classical
  apply ext_of_egfCoeff
  intro n
  rw [egfCoeff_taylorSeries]
  simp only [LinearMap.finiteWeightedSum_apply, smul_eq_mul]
  have hderiv := iteratedDeriv_fun_sum (n := n) (x := (0 : ℂ))
    (I := Finset.univ) (f := fun ω z => w ω * f ω z)
    (fun ω _ => ((analyticAt_const (v := w ω)).mul (hf ω)).contDiffAt)
  rw [hderiv]
  simp only [iteratedDeriv_const_mul_field, egfCoeff, map_sum, map_smul,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← egfCoeff_taylorSeries (f ω) n]
  unfold egfCoeff
  ring

/-- A continuous representative on the compact interval gives integrability
of the weighted integrand at every parameter value. -/
theorem intervalIntegrable_of_continuousMap {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℂ) (hw : Continuous w) (f : ℂ → ℝ → ℂ)
    (F : ℂ → C(Set.Icc a b, ℂ))
    (heq : ∀ z (t : Set.Icc a b), F z t = f z t) (z : ℂ) :
    IntervalIntegrable (fun t => w t * f z t) volume a b := by
  have hc : ContinuousOn (f z) (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (F z).continuous using 1
    exact funext fun t => (heq z t).symm
  exact (hw.continuousOn.mul hc).intervalIntegrable_of_Icc hab

/-- A Taylor coefficient of a family analytic in the supremum norm is
continuous in time. In particular it is integrable against continuous weights. -/
theorem intervalIntegrable_taylorSeries_coeff {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℂ) (hw : Continuous w) (f : ℂ → ℝ → ℂ)
    (F : ℂ → C(Set.Icc a b, ℂ)) (hF : AnalyticAt ℂ F 0)
    (heq : ∀ z (t : Set.Icc a b), F z t = f z t) (n : ℕ) :
    IntervalIntegrable (fun t => w t * coeff n (taylorSeries (fun z => f z t))) volume a b := by
  obtain ⟨p, r, hp⟩ := hF
  have hc : ContinuousOn (fun t => coeff n (taylorSeries (fun z => f z t))) (Set.Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict]
    convert (p.coeff n).continuous using 1
    funext t
    let e : C(Set.Icc a b, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
    have hEval : HasFPowerSeriesAt (fun z => f z t) (e.compFormalMultilinearSeries p) 0 := by
      rw [show (fun z => f z t) = e ∘ F from funext fun z => (heq z t).symm]
      exact ⟨r, e.comp_hasFPowerSeriesOnBall hp⟩
    change coeff n (taylorSeries (fun z => f z t)) = _
    rw [taylorSeries_eq_mk_of_hasFPowerSeriesAt hEval, coeff_mk]
    rfl
  exact (hw.continuousOn.mul hc).intervalIntegrable_of_Icc hab

/-- Integration against a continuous weight on a compact interval commutes
with Taylor coefficient extraction when the integrand is analytic in the
supremum-norm space of continuous functions on that interval. Pointwise
analyticity alone is not the hypothesis. -/
theorem analyticAt_and_coeff_taylorSeries_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    (w : ℝ → ℂ) (hw : Continuous w) (f : ℂ → ℝ → ℂ)
    (F : ℂ → C(Set.Icc a b, ℂ)) (hF : AnalyticAt ℂ F 0)
    (heq : ∀ z (t : Set.Icc a b), F z t = f z t) (n : ℕ) :
    AnalyticAt ℂ (fun z => ∫ t in a..b, w t * f z t) 0 ∧
    coeff n (taylorSeries (fun z => ∫ t in a..b, w t * f z t)) =
      ∫ t in a..b, w t * coeff n (taylorSeries (fun z => f z t)) := by
  classical
  have _hf := intervalIntegrable_of_continuousMap hab w hw f F heq
  have _hc := intervalIntegrable_taylorSeries_coeff hab w hw f F hF heq n
  have _hfoc (z : ℂ) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (_hf z)
  have _hfcc (z : ℂ) := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (_hf z)
  have _hcoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp _hc
  have _hccc := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp _hc
  let T := Set.Icc a b
  let μ : MeasureTheory.Measure T := MeasureTheory.Measure.comap Subtype.val MeasureTheory.volume
  letI : MeasureTheory.IsFiniteMeasureOnCompacts μ :=
    MeasureTheory.IsFiniteMeasureOnCompacts.comap' MeasureTheory.volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  have hint (g : C(T, ℂ)) : MeasureTheory.Integrable (fun t => g t) μ := by
    apply (MeasureTheory.integrable_const ‖g‖).mono' g.continuous.aestronglyMeasurable
    exact Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm g)
  let L : C(T, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ t, g t ∂μ
      map_add' := fun g h => MeasureTheory.integral_add (hint g) (hint h)
      map_smul' := fun c g => MeasureTheory.integral_smul c (fun t => g t) }
  let I := L.mkContinuous (μ.real Set.univ) (fun g => by
    change ‖∫ t, g t ∂μ‖ ≤ μ.real Set.univ * ‖g‖
    rw [mul_comm]
    exact MeasureTheory.norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall (ContinuousMap.norm_coe_le_norm g)))
  let W : C(T, ℂ) := ⟨fun t => w t, hw.comp continuous_subtype_val⟩
  have _hweighted (z : ℂ) : MeasureTheory.Integrable (fun t : T => w t * f z t) μ :=
    (MeasureTheory.integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp (_hfcc z)
  have _hcoeff : MeasureTheory.Integrable
      (fun t : T => w t * coeff n (taylorSeries (fun z => f z t))) μ :=
    (MeasureTheory.integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp _hccc
  have _hmap (g : C(T, ℂ)) : MeasureTheory.Integrable (fun t : T => w t * g t) μ := hint (W * g)
  let Iw := I.comp ((ContinuousLinearMap.mul ℂ C(T, ℂ)) W)
  have hInt (z : ℂ) : (∫ t in a..b, w t * f z t) = Iw (F z) := by
    rw [intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← MeasureTheory.integral_subtype_comap measurableSet_Icc]
    change (∫ t : T, w t * f z t ∂μ) = ∫ t : T, w t * F z t ∂μ
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with t
    rw [heq z t]
  obtain ⟨p, r, hp⟩ := hF
  have hI : HasFPowerSeriesAt (Iw ∘ F) (Iw.compFormalMultilinearSeries p) 0 :=
    ⟨r, Iw.comp_hasFPowerSeriesOnBall hp⟩
  refine ⟨?_, ?_⟩
  · rw [show (fun z => ∫ t in a..b, w t * f z t) = Iw ∘ F from funext hInt]
    exact hI.analyticAt
  rw [show (fun z => ∫ t in a..b, w t * f z t) = Iw ∘ F from funext hInt,
    taylorSeries_eq_mk_of_hasFPowerSeriesAt hI, coeff_mk,
    intervalIntegral.integral_of_le hab, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_subtype_comap measurableSet_Icc]
  change (∫ t : T, w t * p.coeff n t ∂μ) =
    ∫ t : T, w t * coeff n (taylorSeries (fun z => f z t)) ∂μ
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  apply congrArg (fun c : ℂ => w t * c)
  let e : C(T, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
  have hEval : HasFPowerSeriesAt (fun z => f z t) (e.compFormalMultilinearSeries p) 0 := by
    rw [show (fun z => f z t) = e ∘ F from funext fun z => (heq z t).symm]
    exact ⟨r, e.comp_hasFPowerSeriesOnBall hp⟩
  rw [taylorSeries_eq_mk_of_hasFPowerSeriesAt hEval, coeff_mk]
  rfl

end

end PowerSeries
