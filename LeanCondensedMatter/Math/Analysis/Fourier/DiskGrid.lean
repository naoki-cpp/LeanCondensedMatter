import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-! # Cartesian lattice quadrature on a Euclidean disk -/

noncomputable section

namespace DiskGrid

open MeasureTheory Filter Set PolarRadialKernels
open scoped Topology Pointwise

/-- Momentum cutoff disk in the Cartesian coordinates used by the Fourier phase. -/
def momentumDisk (R : ℝ) : Set (Fin 2 → ℝ) :=
  Complex.measurableEquivPi '' Metric.closedBall (0 : ℂ) R

/-- Cartesian momenta in a fixed disk whose two coordinates are multiples of `1/n`.
The grid is empty when there is no positive mesh index. -/
def cutoffMomentumGrid (R : ℝ) (n : ℕ) : Set (Fin 2 → ℝ) :=
  momentumDisk R ∩ (if n = 0 then ∅ else (n : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ)))

theorem cutoffMomentumGrid_eq (R : ℝ) {n : ℕ} (hn : n ≠ 0) :
    cutoffMomentumGrid R n = momentumDisk R ∩ (n : ℝ)⁻¹ •
      (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ)) := by
  rw [cutoffMomentumGrid, ite_eq_right hn]

/-- Centered Cartesian coordinates of a torus momentum label, in units of the
mesh spacing `1/n`. At the Nyquist tie the positive representative is used. -/
def centeredMomentum (n : ℕ) (_hn : 0 < n) {N : ℕ} (k : ZMod N × ZMod N) : Fin 2 → ℝ :=
  ![(k.1.valMinAbs : ℝ) / n, (k.2.valMinAbs : ℝ) / n]

private theorem mem_integer_span (p : Fin 2 → ℝ) :
    p ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ↔
      ∀ j, ∃ q : ℤ, (q : ℝ) = p j := by
  simpa only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom] using
    (Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ p

private theorem abs_coord_le_of_mem_disk {p : Fin 2 → ℝ} {R : ℝ} (hp : p ∈ momentumDisk R)
    (j : Fin 2) : |p j| ≤ R := by
  rcases hp with ⟨z, hz, rfl⟩
  have hz' : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  fin_cases j
  · exact (Complex.abs_re_le_norm z).trans hz'
  · exact (Complex.abs_im_le_norm z).trans hz'

private theorem centered_mem_grid {N : ℕ} (n : ℕ) (hn : 0 < n) (R : ℝ) (k : ZMod N × ZMod N)
    (hk : centeredMomentum n hn k ∈ momentumDisk R) : centeredMomentum n hn k ∈ cutoffMomentumGrid R n := by
  rw [cutoffMomentumGrid_eq R hn.ne']
  refine ⟨hk, ?_⟩
  have h : ![(k.1.valMinAbs : ℝ), (k.2.valMinAbs : ℝ)] ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) := by
    apply (mem_integer_span _).mpr
    intro j
    fin_cases j
    · exact ⟨k.1.valMinAbs, rfl⟩
    · exact ⟨k.2.valMinAbs, rfl⟩
  refine ⟨_, h, funext fun j => ?_⟩
  fin_cases j <;> exact (div_eq_inv_mul _ _).symm

private theorem centered_injective {N : ℕ} {n : ℕ} (hn : 0 < n) :
    Function.Injective (centeredMomentum n hn : ZMod N × ZMod N → Fin 2 → ℝ) := by
  have hcoord : Function.Injective (fun k : ZMod N => (k.valMinAbs : ℝ) / n) := by
    intro k l h
    apply ZMod.injective_valMinAbs
    exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr hn.ne')).mp h
  intro k l h
  exact Prod.ext (hcoord (congrFun h 0)) (hcoord (congrFun h 1))

private theorem exists_centered_of_mem_grid {N n : ℕ} [NeZero N] (hn : 0 < n) {R : ℝ}
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ)) {p : Fin 2 → ℝ}
    (hp : p ∈ cutoffMomentumGrid R n) : ∃ k : ZMod N × ZMod N, centeredMomentum n hn k = p := by
  rw [cutoffMomentumGrid_eq R hn.ne'] at hp
  obtain ⟨v, hv, he⟩ := hp.2
  choose q hq using (mem_integer_span v).mp hv
  have coord (j : Fin 2) : (q j : ℝ) / n = p j := by
    have hj : (n : ℝ)⁻¹ * v j = p j := congrFun he j
    rw [← hj, ← hq j, div_eq_mul_inv, mul_comm]
  have rep (j : Fin 2) : ((q j : ℤ) : ZMod N).valMinAbs = q j := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := abs_coord_le_of_mem_disk hp.1 j
    rw [← coord j, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos, abs_le] at h
    have hlo : -(N : ℝ) < (q j : ℝ) * 2 := by linarith [h.1, hNyquist]
    have hhi : (q j : ℝ) * 2 ≤ (N : ℝ) := by linarith [h.2, hNyquist]
    exact ⟨rfl, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  refine ⟨((q 0 : ℤ), (q 1 : ℤ)), ?_⟩
  funext j
  fin_cases j
  · change (((q 0 : ℤ) : ZMod N).valMinAbs : ℝ) / n = p 0
    rw [rep, coord]
  · change (((q 1 : ℤ) : ZMod N).valMinAbs : ℝ) / n = p 1
    rw [rep, coord]

/-- Exact bijection for the cutoff part of a square torus. Strict Nyquist
excludes the edge ambiguity, including for even side length. -/
def centeredCutoffEquiv (N n : ℕ) [NeZero N] (hn : 0 < n) (R : ℝ)
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ)) :
    {k : ZMod N × ZMod N // centeredMomentum n hn k ∈ momentumDisk R} ≃ cutoffMomentumGrid R n := by
  let g (k : {k : ZMod N × ZMod N // centeredMomentum n hn k ∈ momentumDisk R}) :
      cutoffMomentumGrid R n :=
    ⟨centeredMomentum n hn k.val, centered_mem_grid n hn R k.val k.property⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro k l e
    apply Subtype.ext
    exact centered_injective hn (congrArg Subtype.val e)
  · intro p
    obtain ⟨k, hk⟩ := exists_centered_of_mem_grid (N := N) hn hNyquist p.property
    exact ⟨⟨k, hk.symm ▸ p.property.1⟩, Subtype.ext hk⟩

theorem isCompact_momentumDisk (R : ℝ) : IsCompact (momentumDisk R) :=
  (isCompact_closedBall (0 : ℂ) R).image
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.continuous

private theorem volume_frontier_momentumDisk (R : ℝ) : volume (frontier (momentumDisk R)) = 0 := by
  let e := Complex.basisOneI.equivFun.toContinuousLinearEquiv.toHomeomorph
  change volume (frontier (e '' Metric.closedBall (0 : ℂ) R)) = 0
  rw [← e.image_frontier]
  change volume (Complex.measurableEquivPi '' _) = 0
  rw [Complex.measurableEquivPi.image_eq_preimage_symm,
    (Complex.volume_preserving_equiv_pi.symm _).measure_preimage_equiv]
  exact measure_mono_null Metric.frontier_closedBall_subset_sphere (Measure.addHaar_sphere _ _ _)

theorem integrableOn_momentumDisk {E : Type*} [NormedAddCommGroup E]
    {f : (Fin 2 → ℝ) → E} (hf : Continuous f) (R : ℝ) :
    IntegrableOn f (momentumDisk R) :=
  hf.continuousOn.integrableOn_compact (isCompact_momentumDisk R)

/-- A scalar dilation of the integer lattice meets a bounded disk in a finite set. -/
instance (R c : ℝ) : Finite ↥(momentumDisk R ∩ c •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ))) := by
  apply Set.Finite.to_subtype
  by_cases hc : c = 0
  · rw [hc]
    exact (Set.subsingleton_zero_smul_set _).finite.subset Set.inter_subset_right
  rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ hc]
  exact ZSpan.setFinite_inter _ (isCompact_momentumDisk R).isBounded

/-- Every cutoff grid is finite. -/
theorem finite_cutoffMomentumGrid (R : ℝ) (n : ℕ) :
    (cutoffMomentumGrid R n).Finite := by
  by_cases hn : n = 0
  · simp [cutoffMomentumGrid, hn]
  rw [cutoffMomentumGrid_eq R hn]
  exact Set.finite_coe_iff.mp inferInstance

instance (R : ℝ) (n : ℕ) : Finite (cutoffMomentumGrid R n) :=
  (finite_cutoffMomentumGrid R n).to_subtype

/-- With cell area `1/n²`, an unweighted complex-valued disk mesh converges to
the two-dimensional Lebesgue integral. The same result applies in displacement coordinates. -/
theorem tendsto_cutoffMomentumGrid_integral (R : ℝ) (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => (∑' k : cutoffMomentumGrid R n, f k) / (n : ℂ) ^ 2)
      atTop (𝓝 (∫ k in momentumDisk R, f k)) := by
  have hs := isCompact_momentumDisk R
  have hr := tendsto_tsum_div_pow_atTop_integral (momentumDisk R) (fun k => (f k).re)
    (Complex.continuous_re.comp hf) hs.isBounded hs.measurableSet (volume_frontier_momentumDisk R)
  have hi := tendsto_tsum_div_pow_atTop_integral (momentumDisk R) (fun k => (f k).im)
    (Complex.continuous_im.comp hf) hs.isBounded hs.measurableSet (volume_frontier_momentumDisk R)
  have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp hr).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).mul_const Complex.I)
  rw [← setIntegral_re_add_im (hf.continuousOn.integrableOn_compact hs)]
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [Function.comp_apply]
  rw [← cutoffMomentumGrid_eq R hn.ne']
  letI := (finite_cutoffMomentumGrid R n).fintype
  have hsum := (hasSum_fintype (fun k : cutoffMomentumGrid R n => f k)).summable
  change ((↑((∑' k : cutoffMomentumGrid R n, (f k).re) / (n : ℝ) ^ Fintype.card (Fin 2)) : ℂ) +
    ↑((∑' k : cutoffMomentumGrid R n, (f k).im) / (n : ℝ) ^ Fintype.card (Fin 2)) * Complex.I) = _
  simp only [Fintype.card_fin, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.re_tsum hsum, ← Complex.im_tsum hsum]
  rw [div_mul_eq_mul_div, ← add_div, Complex.re_add_im]

/-- Cartesian and polar integrals over the same cutoff disk. The radial Jacobian occurs once. -/
theorem integral_momentumDisk_eq_polar (R : ℝ) (hR : 0 ≤ R)
    (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f) :
    (∫ k in momentumDisk R, f k) =
      ∫ p in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), (p : ℂ) * f (polarPoint2D p θ) := by
  let g (q : ℝ × ℝ) : ℂ := (q.1 : ℂ) * f (polarPoint2D q.1 q.2)
  have hg : Continuous g := by
    dsimp [g, polarPoint2D]
    fun_prop (disch := assumption)
  let B := Metric.closedBall (0 : ℂ) R
  have _hdisk : Integrable f (volume.restrict (Complex.measurableEquivPi '' B)) :=
    integrableOn_momentumDisk hf R
  have he : Continuous Complex.measurableEquivPi :=
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.continuous
  have hB : Integrable (fun z => f (Complex.measurableEquivPi z)) (volume.restrict B) :=
    (hf.comp he).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have _hi := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 hB
  let cut : Set (ℝ × ℝ) := {q | q.1 ≤ R}
  have hcut : MeasurableSet cut := measurable_fst measurableSet_Iic
  have hh : polarCoord.target ∩ cut = Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext q
    simp [polarCoord_target, cut, and_assoc, and_comm, and_left_comm]
  have heq (q : ℝ × ℝ) (hq : q ∈ polarCoord.target) :
      q.1 • B.indicator (fun x => f (Complex.measurableEquivPi x)) (Complex.polarCoord.symm q) =
        cut.indicator g q := by
    have hpos : 0 < q.1 := hq.1
    have hmem : Complex.polarCoord.symm q ∈ Metric.closedBall (0 : ℂ) R ↔ q.1 ≤ R := by
      simp [Metric.mem_closedBall, abs_of_pos hpos]
    by_cases hc : q.1 ≤ R
    · rw [Set.indicator_of_mem (hmem.mpr hc), Set.indicator_of_mem (show q ∈ cut from hc)]
      change q.1 • f (polarPoint2D q.1 q.2) = (q.1 : ℂ) * f (polarPoint2D q.1 q.2)
      exact RCLike.real_smul_eq_coe_mul _ _
    · rw [Set.indicator_of_notMem (mt hmem.mp hc),
        Set.indicator_of_notMem (show q ∉ cut from hc), smul_zero]
  have hprod : Integrable g (volume.restrict (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi)) := by
    apply (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self
  have hinter : Integrable g (volume.restrict (polarCoord.target ∩ cut)) := by
    rw [hh]
    exact hprod
  have hgcut : Integrable (cut.indicator g) (volume.restrict polarCoord.target) := by
    rw [integrable_indicator_iff hcut, IntegrableOn, Measure.restrict_restrict hcut, Set.inter_comm]
    exact hinter
  have _hp : Integrable (fun q : ℝ × ℝ =>
      q.1 • B.indicator (fun x => f (Complex.measurableEquivPi x)) (Complex.polarCoord.symm q))
      (volume.restrict polarCoord.target) :=
    hgcut.congr ((ae_restrict_mem polarCoord.open_target.measurableSet).mono fun q hq => (heq q hq).symm)
  have _hangle (p a b : ℝ) : IntervalIntegrable (fun θ => g (p, θ)) volume a b :=
    (hg.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have _hradial : IntervalIntegrable (fun p => ∫ θ in (0 : ℝ)..(2 * Real.pi), g (p, θ)) volume 0 R := by
    apply Continuous.intervalIntegrable
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hg
  have _hradialIoc := _hradial.1
  have _hangleIoc (p : ℝ) := (_hangle p (-Real.pi) Real.pi).1
  have _hin (p : ℝ) : Integrable (fun θ => g (p, θ)) (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) :=
    ((hg.comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have _ho : Integrable (fun p => ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (p, θ))
      (volume.restrict (Set.Ioc (0 : ℝ) R)) := by
    apply Integrable.integral_prod_left (f := g)
    rw [Measure.prod_restrict]
    exact hprod
  rw [momentumDisk, Complex.volume_preserving_equiv_pi.setIntegral_image_emb
    Complex.measurableEquivPi.measurableEmbedding, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  calc
    _ = ∫ q in polarCoord.target, cut.indicator g q :=
      setIntegral_congr_fun polarCoord.open_target.measurableSet heq
    _ = ∫ q in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, g q := by
      rw [setIntegral_indicator hcut, hh]
    _ = ∫ p in Set.Ioc (0 : ℝ) R, ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (p, θ) := by
      exact setIntegral_prod g hprod
    _ = _ := by
      rw [intervalIntegral.integral_of_le hR]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro p _
      change (∫ θ in Set.Ioo (-Real.pi) Real.pi, g (p, θ)) = ∫ θ in (0 : ℝ)..(2 * Real.pi), g (p, θ)
      have hperiod : Function.Periodic (fun θ => g (p, θ)) (2 * Real.pi) := by
        intro θ
        simp [g, polarPoint2D, Real.cos_add_two_pi, Real.sin_add_two_pi]
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      simpa [g, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
        hperiod.intervalIntegral_add_eq (-Real.pi) 0

/-- Displacement quadrature on the physical mesh of spacing `c/n`. Scaling the
unit Cartesian disk grid by `c>0` contributes one area Jacobian `c²`; the polar
integral on the right is taken over the original, unscaled physical radius. -/
theorem tendsto_cutoffMomentumGrid_scaledPolarIntegral (c R : ℝ) (hc : 0 < c) (hR : 0 ≤ R)
    (f : (Fin 2 → ℝ) → ℂ) (hf : Continuous f) :
    Tendsto (fun n : ℕ => ((c : ℂ) / n) ^ 2 *
      ∑' q : cutoffMomentumGrid (R / c) n, f (c • q.val)) atTop
      (𝓝 (∫ p in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..(2 * Real.pi), (p : ℂ) * f (polarPoint2D p θ))) := by
  let F (p : ℝ) := ∫ θ in (0 : ℝ)..(2 * Real.pi), (p : ℂ) * f (polarPoint2D p θ)
  have hcf : Continuous (fun q : Fin 2 → ℝ => f (c • q)) := hf.comp (continuous_const_smul c)
  have h := (tendsto_cutoffMomentumGrid_integral (R / c) _ hcf).const_mul ((c : ℂ) ^ 2)
  rw [integral_momentumDisk_eq_polar (R / c) (div_nonneg hR hc.le) _ hcf] at h
  have hpoint (p θ : ℝ) : c • polarPoint2D p θ = polarPoint2D (c * p) θ := by
    funext i
    fin_cases i <;> simp [polarPoint2D, mul_assoc]
  have hinner (p : ℝ) : ∫ θ in (0 : ℝ)..(2 * Real.pi), (p : ℂ) * f (c • polarPoint2D p θ) =
      (c : ℂ)⁻¹ * F (c * p) := by
    simp_rw [hpoint]
    simp only [F, intervalIntegral.integral_const_mul, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  simp_rw [hinner] at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left F hc.ne',
    mul_zero, mul_div_cancel₀ R hc.ne', Complex.real_smul, Complex.ofReal_inv] at h
  have hcancel : (c : ℂ)^2 * ((c : ℂ)⁻¹ * ((c : ℂ)⁻¹ * (∫ p in (0 : ℝ)..R, F p))) =
      ∫ p in (0 : ℝ)..R, F p := by field_simp [Complex.ofReal_ne_zero.mpr hc.ne']
  rw [hcancel] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [div_eq_mul_inv]
  ring

/-- A jointly continuous disk integrand may be evaluated at parameters that
vary with the momentum mesh, provided they tend to the specified parameter. -/
theorem tendsto_cutoffMomentumGrid_integral_of_tendsto {X : Type*} [TopologicalSpace X]
    (R : ℝ) (F : X × (Fin 2 → ℝ) → ℂ) (hF : Continuous F)
    {x : ℕ → X} {x₀ : X} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n : ℕ => (∑' k : cutoffMomentumGrid R n, F (x n, k)) / (n : ℂ) ^ 2)
      atTop (𝓝 (∫ k in momentumDisk R, F (x₀, k))) := by
  let K := momentumDisk R
  have hs : IsCompact K := isCompact_momentumDisk R
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hs
  let G : C(X × K, ℂ) := ⟨fun q => F (q.1, q.2), hF.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  let d n := ‖G.curry (x n) - G.curry x₀‖
  have hd : Tendsto d atTop (𝓝 0) := by
    simpa [d] using ((G.curry.continuous.continuousAt.tendsto.comp hx).sub_const (G.curry x₀)).norm
  have hm := (tendsto_cutoffMomentumGrid_integral R (fun _ => (1 : ℂ)) continuous_const).norm
  have hdiff : Tendsto (fun n : ℕ =>
      (∑' k : cutoffMomentumGrid R n, F (x n, k)) / (n : ℂ) ^ 2 -
      (∑' k : cutoffMomentumGrid R n, F (x₀, k)) / (n : ℂ) ^ 2) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' ?_ ?_
      (show Tendsto (fun n : ℕ => ‖(∑' _ : cutoffMomentumGrid R n, (1 : ℂ)) / (n : ℂ) ^ 2‖ * d n)
        atTop (𝓝 0) from by simpa only [mul_zero] using hm.mul hd)
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact norm_nonneg _
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    letI := (finite_cutoffMomentumGrid R n).fintype
    have hle : ‖∑ k : cutoffMomentumGrid R n, (F (x n, k) - F (x₀, k))‖ ≤
        (Fintype.card (cutoffMomentumGrid R n) : ℝ) * d n := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : cutoffMomentumGrid R n, d n := by
          apply Finset.sum_le_sum
          intro k _
          exact (G.curry (x n) - G.curry x₀).norm_coe_le_norm ⟨k, k.property.1⟩
        _ = _ := by simp
    simp only [tsum_fintype, ← sub_div, ← Finset.sum_sub_distrib, norm_div, norm_pow,
      Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hle (by positivity)
  have htotal := hdiff.add
    (tendsto_cutoffMomentumGrid_integral R (fun k => F (x₀, k)) (hF.comp (continuous_const.prodMk continuous_id)))
  rw [zero_add] at htotal
  refine htotal.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact sub_add_cancel _ _

end DiskGrid
