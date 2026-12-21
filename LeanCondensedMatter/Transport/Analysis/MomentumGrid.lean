import Mathlib.Data.ZMod.ValMinAbs
import LeanCondensedMatter.Transport.Analysis.PolarFourier
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Compact
import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Cartesian momentum meshes and the regulated inverse Fourier transform

The cutoff is a Euclidean disk, not a ball for the supremum norm on coordinate
pairs. At fixed position, a Cartesian mesh of spacing `1/n` samples each
continuous field entry with cell area `1/n²`. The polar integral is the same
integral, not a second discretization or an angular average. The integrand is
held fixed: no limit of the broadening, cutoff, or position integral is implied.
-/

noncomputable section

namespace QuantumTheory.Transport

open MeasureTheory Filter Set PolarRadialKernels
open scoped Topology Pointwise

/-- Momentum cutoff disk in the Cartesian coordinates used by the Fourier phase. -/
def momentumDisk (R : ℝ) : Set (Fin 2 → ℝ) :=
  Complex.measurableEquivPi '' Metric.closedBall (0 : ℂ) R

/-- Cartesian momenta in a fixed disk whose two coordinates are multiples of `1/n`. -/
def cutoffMomentumGrid (R : ℝ) (n : ℕ) : Set (Fin 2 → ℝ) :=
  momentumDisk R ∩ (n : ℝ)⁻¹ •
    (Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) : Set (Fin 2 → ℝ))

/-- Centered Cartesian coordinates of a torus momentum label, in units of the
mesh spacing `1/n`. At the Nyquist tie the positive representative is used. -/
def centeredMomentum (n : ℕ) {N : ℕ} (k : ZMod N × ZMod N) : Fin 2 → ℝ :=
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

private theorem centered_mem_grid {N : ℕ} (n : ℕ) (R : ℝ) (k : ZMod N × ZMod N)
    (hk : centeredMomentum n k ∈ momentumDisk R) : centeredMomentum n k ∈ cutoffMomentumGrid R n := by
  refine ⟨hk, ?_⟩
  have h : ![(k.1.valMinAbs : ℝ), (k.2.valMinAbs : ℝ)] ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) := by
    apply (mem_integer_span _).mpr
    intro j
    fin_cases j
    · exact ⟨k.1.valMinAbs, rfl⟩
    · exact ⟨k.2.valMinAbs, rfl⟩
  refine ⟨_, h, ?_⟩
  funext j
  fin_cases j
  · change (n : ℝ)⁻¹ * (k.1.valMinAbs : ℝ) = (k.1.valMinAbs : ℝ) / n
    rw [div_eq_mul_inv, mul_comm]
  · change (n : ℝ)⁻¹ * (k.2.valMinAbs : ℝ) = (k.2.valMinAbs : ℝ) / n
    rw [div_eq_mul_inv, mul_comm]

private theorem centered_injective {N : ℕ} {n : ℕ} (hn : 0 < n) :
    Function.Injective (centeredMomentum n : ZMod N × ZMod N → Fin 2 → ℝ) := by
  intro k l hg
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply Prod.ext
  · apply ZMod.injective_valMinAbs
    have he := congrFun hg (0 : Fin 2)
    change (k.1.valMinAbs : ℝ) / n = (l.1.valMinAbs : ℝ) / n at he
    exact_mod_cast (div_left_inj₀ hnr).mp he
  · apply ZMod.injective_valMinAbs
    have he := congrFun hg (1 : Fin 2)
    change (k.2.valMinAbs : ℝ) / n = (l.2.valMinAbs : ℝ) / n at he
    exact_mod_cast (div_left_inj₀ hnr).mp he

private theorem exists_centered_of_mem_grid {N n : ℕ} [NeZero N] (hn : 0 < n) {R : ℝ}
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ)) {p : Fin 2 → ℝ}
    (hp : p ∈ cutoffMomentumGrid R n) : ∃ k : ZMod N × ZMod N, centeredMomentum n k = p := by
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
    {k : ZMod N × ZMod N // centeredMomentum n k ∈ momentumDisk R} ≃ cutoffMomentumGrid R n := by
  let g (k : {k : ZMod N × ZMod N // centeredMomentum n k ∈ momentumDisk R}) :
      cutoffMomentumGrid R n :=
    ⟨centeredMomentum n k.val, centered_mem_grid n R k.val k.property⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro k l e
    apply Subtype.ext
    exact centered_injective hn (congrArg Subtype.val e)
  · intro p
    obtain ⟨k, hk⟩ := exists_centered_of_mem_grid (N := N) hn hNyquist p.property
    exact ⟨⟨k, hk.symm ▸ p.property.1⟩, Subtype.ext hk⟩

private theorem isCompact_momentumDisk (R : ℝ) : IsCompact (momentumDisk R) :=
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

/-- The lattice sum over a positive mesh index is genuinely finite. -/
theorem finite_cutoffMomentumGrid (R : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (cutoffMomentumGrid R n).Finite := by
  unfold cutoffMomentumGrid
  rw [← Submodule.coe_pointwise_smul, ZSpan.smul _ (inv_ne_zero (Nat.cast_ne_zero.mpr hn))]
  exact ZSpan.setFinite_inter _ (isCompact_momentumDisk R).isBounded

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
  filter_upwards [eventually_ne_atTop 0] with n hn
  letI := (finite_cutoffMomentumGrid R hn).fintype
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
  rw [momentumDisk, Complex.volume_preserving_equiv_pi.setIntegral_image_emb
    Complex.measurableEquivPi.measurableEmbedding, ← integral_indicator Metric.isClosed_closedBall.measurableSet,
    ← Complex.integral_comp_polarCoord_symm]
  let cut : Set (ℝ × ℝ) := {q | q.1 ≤ R}
  have hcut : MeasurableSet cut := measurable_fst measurableSet_Iic
  have hh : polarCoord.target ∩ cut = Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := by
    ext q
    simp [polarCoord_target, cut, and_assoc, and_comm, and_left_comm]
  calc
    _ = ∫ q in polarCoord.target, cut.indicator g q := by
      apply setIntegral_congr_fun polarCoord.open_target.measurableSet
      intro q hq
      change q.1 • (Metric.closedBall (0 : ℂ) R).indicator
        (fun x => f (Complex.measurableEquivPi x)) (Complex.polarCoord.symm q) = cut.indicator g q
      have hpos : 0 < q.1 := hq.1
      have hmem : Complex.polarCoord.symm q ∈ Metric.closedBall (0 : ℂ) R ↔ q.1 ≤ R := by
        simp [Metric.mem_closedBall, abs_of_pos hpos]
      by_cases hc : q.1 ≤ R
      · rw [Set.indicator_of_mem (hmem.mpr hc), Set.indicator_of_mem (show q ∈ cut from hc)]
        change q.1 • f (polarPoint2D q.1 q.2) = (q.1 : ℂ) * f (polarPoint2D q.1 q.2)
        exact RCLike.real_smul_eq_coe_mul _ _
      · rw [Set.indicator_of_notMem (mt hmem.mp hc),
          Set.indicator_of_notMem (show q ∉ cut from hc), smul_zero]
    _ = ∫ q in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, g q := by
      rw [setIntegral_indicator hcut, hh]
    _ = ∫ p in Set.Ioc (0 : ℝ) R, ∫ θ in Set.Ioo (-Real.pi) Real.pi, g (p, θ) := by
      apply setIntegral_prod
      apply (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioo_subset_Icc_self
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
  convert h using 1
  funext n
  simp only [div_eq_mul_inv]
  ring

/-- Genuine disk-truncated Cartesian momentum sums converge entrywise to the
existing physical polar inverse transform. The field (and hence any regulator)
is fixed and continuous; `ℏ ≠ 0` is the physical regime. -/
theorem tendsto_cutoffMomentumGrid_inverseFourier
    (hbar R : ℝ) (hR : 0 ≤ R) (field : (Fin 2 → ℝ) → ℂ) (hf : Continuous field)
    (r : Fin 2 → ℝ) :
    Tendsto (fun n : ℕ => (momentumMeasurePrefactor hbar : ℂ) *
      ((∑' k : cutoffMomentumGrid R n,
        Complex.exp (Complex.I * (((dotProduct (k : Fin 2 → ℝ) r / hbar : ℝ) : ℂ))) * field k) /
        (n : ℂ) ^ 2)) atTop
      (𝓝 (finiteCutoffMomentumPolarInverseFourier hbar R (fun p θ => field (polarPoint2D p θ)) r)) := by
  let f (k : Fin 2 → ℝ) := Complex.exp (Complex.I * (((dotProduct k r / hbar : ℝ) : ℂ))) * field k
  have hc : Continuous f := by
    dsimp [f, dotProduct]
    fun_prop (disch := assumption)
  have h := (tendsto_cutoffMomentumGrid_integral R f hc).const_mul (momentumMeasurePrefactor hbar : ℂ)
  rw [integral_momentumDisk_eq_polar R hR f hc] at h
  simpa only [finiteCutoffMomentumPolarInverseFourier, f, mul_assoc] using h

/-- For an `N × N` position lattice with spacing `a`, the momentum cell has
physical weight `1/(Na)²`, not the unitary site's `1/N²`. -/
theorem momentumMeasurePrefactor_mul_mesh_sq (hbar a : ℝ) (N : ℕ)
    (hh : hbar ≠ 0) (ha : a ≠ 0) (hN : N ≠ 0) :
    momentumMeasurePrefactor hbar * (2 * Real.pi * hbar / (N * a)) ^ 2 =
      (1 / (N : ℝ) ^ 2) / a ^ 2 := by
  unfold momentumMeasurePrefactor
  field_simp [Real.pi_ne_zero, hh, ha, Nat.cast_ne_zero.mpr hN]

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
  let mass (n : ℕ) : ℂ := (∑' _ : cutoffMomentumGrid R n, (1 : ℂ)) / (n : ℂ) ^ 2
  have hm := (tendsto_cutoffMomentumGrid_integral R (fun _ => (1 : ℂ)) continuous_const).norm
  let s (p : X) (n : ℕ) := (∑' k : cutoffMomentumGrid R n, F (p, k)) / (n : ℂ) ^ 2
  have hdiff : Tendsto (fun n => s (x n) n - s x₀ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (show Tendsto (fun n => ‖mass n‖ * d n) atTop (𝓝 0) from by simpa only [mass, mul_zero] using hm.mul hd)
    filter_upwards [eventually_ne_atTop 0] with n hn
    letI := (finite_cutoffMomentumGrid R hn).fintype
    have hle : ‖∑ k : cutoffMomentumGrid R n, (F (x n, k) - F (x₀, k))‖ ≤
        (Fintype.card (cutoffMomentumGrid R n) : ℝ) * d n := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : cutoffMomentumGrid R n, d n := by
          apply Finset.sum_le_sum
          intro k _
          exact (G.curry (x n) - G.curry x₀).norm_coe_le_norm ⟨k, k.property.1⟩
        _ = _ := by simp
    simp only [s, mass, tsum_fintype, ← sub_div, ← Finset.sum_sub_distrib, norm_div, norm_pow,
      Complex.norm_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hle (by positivity)
  simpa [s] using hdiff.add
    (tendsto_cutoffMomentumGrid_integral R (fun k => F (x₀, k)) (hF.comp (continuous_const.prodMk continuous_id)))

/-- Continuity of a disk-truncated Fourier block in physical displacement. -/
theorem continuous_finiteCutoffMomentumPolarInverseFourier
    (hbar R : ℝ) (hR : 0 ≤ R) (field : (Fin 2 → ℝ) → ℂ) (hf : Continuous field) :
    Continuous (finiteCutoffMomentumPolarInverseFourier hbar R
      (fun p θ => field (polarPoint2D p θ))) := by
  let F (r k : Fin 2 → ℝ) := Complex.exp (Complex.I * (((dotProduct k r / hbar : ℝ) : ℂ))) * field k
  have hc (r) : Continuous (F r) := by dsimp [F, dotProduct]; fun_prop (disch := assumption)
  have hs := isCompact_momentumDisk R
  have hi : Continuous (fun r => ∫ k in momentumDisk R, F r k) := by
    apply continuous_of_dominated (bound := fun k => ‖field k‖)
    · exact fun r => (hc r).aestronglyMeasurable
    · intro r
      exact .of_forall fun k => by
        change ‖Complex.exp (Complex.I * (((dotProduct k r / hbar : ℝ) : ℂ))) * field k‖ ≤ ‖field k‖
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    · exact hf.norm.continuousOn.integrableOn_compact hs
    · exact .of_forall fun k => by dsimp [F, dotProduct]; fun_prop
  convert (continuous_const (y := (momentumMeasurePrefactor hbar : ℂ))).mul hi using 1
  ext1 r
  change _ = (momentumMeasurePrefactor hbar : ℂ) * ∫ k in momentumDisk R, F r k
  rw [integral_momentumDisk_eq_polar R hR _ (hc r)]
  simp only [finiteCutoffMomentumPolarInverseFourier, F, mul_assoc]

/-- The sampled site may approach the target through physical lattice positions.
Neither the momentum cutoff nor the regulator is removed. -/
theorem tendsto_cutoffMomentumGrid_inverseFourier_of_tendsto
    (hbar R : ℝ) (hR : 0 ≤ R) (field : (Fin 2 → ℝ) → ℂ) (hf : Continuous field)
    {r : ℕ → Fin 2 → ℝ} {r₀ : Fin 2 → ℝ} (hr : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n : ℕ => (momentumMeasurePrefactor hbar : ℂ) *
      ((∑' k : cutoffMomentumGrid R n,
        Complex.exp (Complex.I * (((dotProduct (k : Fin 2 → ℝ) (r n) / hbar : ℝ) : ℂ))) * field k) /
        (n : ℂ) ^ 2)) atTop
      (𝓝 (finiteCutoffMomentumPolarInverseFourier hbar R (fun p θ => field (polarPoint2D p θ)) r₀)) := by
  let F (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    Complex.exp (Complex.I * (((dotProduct q.2 q.1 / hbar : ℝ) : ℂ))) * field q.2
  have hF : Continuous F := by dsimp [F, dotProduct]; fun_prop (disch := assumption)
  have h := (tendsto_cutoffMomentumGrid_integral_of_tendsto R F hF hr).const_mul
    (momentumMeasurePrefactor hbar : ℂ)
  rw [integral_momentumDisk_eq_polar R hR (fun k => F (r₀, k)) (hF.comp (continuous_const.prodMk continuous_id))] at h
  simpa only [finiteCutoffMomentumPolarInverseFourier, F, mul_assoc] using h

end QuantumTheory.Transport

namespace QuantumTheory.Transport.FiniteSiteFourier

open Set FiniteFourier
open scoped BigOperators Pointwise

noncomputable section

variable {ι : Type*}

/-- Square-torus Fourier weight in physical momentum units. If the lattice spacing
is `a`, the momentum mesh is `2πℏ/(Na)`; the orthonormal-site Fourier coefficient is the
area of one cell times the physical momentum quadrature. -/
theorem square_torus_fourier_weight (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0) :
    (Fintype.card (ZMod N × ZMod N) : ℝ)⁻¹ =
      a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp [ha, hℏ, hN, Real.pi_ne_zero]

/-- Actual square-lattice coefficient with its integer-site phase and physical
momentum mesh. Changing either integer representative by a period gives the same
site character. No refinement or removal of the Brillouin zone is asserted. -/
theorem kernel_square_torus (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (B : ZMod N × ZMod N → Matrix ι ι ℂ) (x y : ℤ) :
    inverseFourierCoeff B (ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N))) =
      ((a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 : ℝ) : ℂ) •
        ∑ k, Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) * k.1.val / N + (y : ℂ) * k.2.val / N)) • B k := by
  have weight := congrArg (fun r : ℝ => (r : ℂ)) (square_torus_fourier_weight N a ℏ ha hℏ)
  rw [inverseFourierCoeff, show (Fintype.card (ZMod N × ZMod N) : ℂ)⁻¹ = _ from
    (by simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using weight)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have phase := ZMod.rectangularFourierEquiv_intCast N N x y (k.1.val : ℤ) (k.2.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at phase
  rw [phase]

end

noncomputable section

/-- Sample a Cartesian matrix field on the square torus, setting all momentum
labels outside the given disk to zero. This truncates the symbol being
transformed, not individual factors of a matrix product. -/
def cutoffSample {ι : Type*} (R : ℝ) (n : ℕ) {N : ℕ}
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (k : ZMod N × ZMod N) : Matrix ι ι ℂ :=
  (momentumDisk R).indicator B (centeredMomentum n k)

private theorem centeredPhase (N n : ℕ) [NeZero N] (hn : 0 < n)
    (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (hmesh : (n : ℝ)⁻¹ = 2 * Real.pi * ℏ / ((N : ℝ) * a))
    (x y : ℤ) (k : ZMod N × ZMod N) :
    ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N)) k =
      Complex.exp (Complex.I * ((dotProduct (centeredMomentum n k)
        ![a * (x : ℝ), a * (y : ℝ)] / ℏ : ℝ) : ℂ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := ZMod.rectangularFourierEquiv_intCast N N x y k.1.valMinAbs k.2.valMinAbs
  rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h
  rw [h]
  have scale : a = 2 * Real.pi * ℏ * n / N := by
    field_simp [hn', ha, hN] at hmesh
    apply (eq_div_iff hN).2
    linear_combination hmesh
  have hmode (u v : ℤ) : ((v : ℝ) / n * (a * (u : ℝ))) / ℏ =
      2 * Real.pi * ((u : ℝ) * v / N) := by
    rw [scale]
    field_simp [hn', hN, hℏ]
  rw [show dotProduct (centeredMomentum n k) ![a * (x : ℝ), a * (y : ℝ)] / ℏ =
      ((k.1.valMinAbs : ℝ) / n * (a * (x : ℝ))) / ℏ +
      ((k.2.valMinAbs : ℝ) / n * (a * (y : ℝ))) / ℏ from by
        simp [dotProduct, Fin.sum_univ_two, centeredMomentum, add_div]]
  rw [hmode, hmode]
  push_cast
  congr 1
  ring

private theorem sum_indicator_of_equiv {α β : Type*} [Fintype α]
    (s : Set α) (e : s ≃ β) (g : α → ℂ) (f : β → ℂ) (h : ∀ k : s, g k = f (e k)) :
    (∑ k, s.indicator g k) = ∑' p, f p := by
  calc
    _ = ∑' k, s.indicator g k := (tsum_fintype _).symm
    _ = ∑' k : s, g k := (tsum_subtype s g).symm
    _ = ∑' k : s, f (e k) := tsum_congr h
    _ = _ := e.tsum_eq f

/-- Entrywise identification of the actual zero-padded torus Fourier coefficient
with the same Cartesian sum used in the regulated polar limit. The factor
`a²` is the position-cell area, not part of the physical momentum measure.
The field may be a propagator, the measured `A X R`, or the source `R Y A`
without identifying those ordered matrix products. -/
theorem kernel_cutoffSample {ι : Type*}
    (N n : ℕ) [NeZero N] (hn : 0 < n) (R a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (hmesh : (n : ℝ)⁻¹ = 2 * Real.pi * ℏ / ((N : ℝ) * a))
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ))
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (x y : ℤ) (i j : ι) :
    inverseFourierCoeff (cutoffSample (N := N) R n B)
        (ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N))) i j =
      (a : ℂ) ^ 2 * (momentumMeasurePrefactor ℏ : ℂ) *
        ((∑' p : cutoffMomentumGrid R n, Complex.exp (Complex.I *
          ((dotProduct (p : Fin 2 → ℝ) ![a * (x : ℝ), a * (y : ℝ)] / ℏ : ℝ) : ℂ)) * B p i j) /
          (n : ℂ) ^ 2) := by
  classical
  let phase (p : Fin 2 → ℝ) := Complex.exp (Complex.I *
    ((dotProduct p ![a * (x : ℝ), a * (y : ℝ)] / ℏ : ℝ) : ℂ))
  let f (p : Fin 2 → ℝ) := phase p * B p i j
  let e := centeredCutoffEquiv N n hn R hNyquist
  let good : Set (ZMod N × ZMod N) := {k | centeredMomentum n k ∈ momentumDisk R}
  have sums : (∑ k : ZMod N × ZMod N, good.indicator (fun k => f (centeredMomentum n k)) k) =
      ∑' p : cutoffMomentumGrid R n, f p := by
    exact sum_indicator_of_equiv good e (fun k => f (centeredMomentum n k))
      (fun p => f p) (fun _ => rfl)
  have weight := square_torus_fourier_weight N a ℏ ha hℏ
  rw [← hmesh] at weight
  have wc := congrArg (fun v : ℝ => (v : ℂ)) weight
  have wc' : (Fintype.card (ZMod N × ZMod N) : ℂ)⁻¹ =
      (a : ℂ) ^ 2 * (momentumMeasurePrefactor ℏ : ℂ) / (n : ℂ) ^ 2 := by
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul] at wc
    rw [wc, momentumMeasurePrefactor]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hℏ, Real.pi_ne_zero]
  simp only [inverseFourierCoeff, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [show (∑ k : ZMod N × ZMod N,
      ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N)) k * cutoffSample R n B k i j) =
      ∑' p : cutoffMomentumGrid R n, f p from by
    rw [← sums]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [centeredPhase N n hn a ℏ ha hℏ hmesh]
    by_cases hk : centeredMomentum n k ∈ momentumDisk R
    · rw [cutoffSample, Set.indicator_of_mem hk, Set.indicator_of_mem (show k ∈ good from hk)]
    · rw [cutoffSample, Set.indicator_of_notMem hk, Set.indicator_of_notMem (show k ∉ good from hk)]
      simp only [Matrix.zero_apply, mul_zero]]
  rw [wc', div_mul_eq_mul_div, ← mul_div_assoc]

/-- Zero-padding commutes with the ordered pointwise product. This permits
`A X R` and `R Y A` to be formed either before or after sampling, but does
not commute their matrix factors. -/
theorem cutoffSample_mul {ι : Type*} [Fintype ι] (R : ℝ) (n : ℕ) {N : ℕ}
    (B C : (Fin 2 → ℝ) → Matrix ι ι ℂ) :
    cutoffSample (N := N) R n (B * C) = cutoffSample R n B * cutoffSample R n C := by
  funext k
  exact congrFun (Set.indicator_mul (momentumDisk R) B C) (centeredMomentum n k)

section FixedDisplacement

open Filter PolarRadialKernels
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Position-cell normalized Fourier block at an integer displacement on the
square torus of side `M(n+1)`, with momentum spacing `1/(n+1)`. -/
def physicalCutoffKernel (M n : ℕ) [NeZero M] (R ℏ : ℝ)
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) : Matrix ι ι ℂ :=
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  let N := M * (n + 1)
  ((a : ℂ) ^ 2)⁻¹ • inverseFourierCoeff (cutoffSample (N := N) R (n + 1) B)
    (ZMod.rectangularFourierEquiv N N ((z.1 : ZMod N), (z.2 : ZMod N)))

/-- Matrix-valued physical polar inverse Fourier transform at fixed momentum
cutoff. The Fourier phase and measure are the entrywise canonical ones. -/
def polarCutoffKernel (R ℏ : ℝ) (B : (Fin 2 → ℝ) → Matrix ι ι ℂ)
    (r : Fin 2 → ℝ) : Matrix ι ι ℂ :=
  fun i j => finiteCutoffMomentumPolarInverseFourier ℏ R
    (fun p θ => B (polarPoint2D p θ) i j) r

omit [Fintype ι] in
/-- Physical normalization cancels the site-cell factor before taking the
fixed-displacement momentum refinement. -/
theorem tendsto_physicalCutoffKernel (M : ℕ) [NeZero M] (R ℏ : ℝ) (hR : 0 ≤ R)
    (hℏ : ℏ ≠ 0) (hNyquist : 2 * R < M)
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (hB : Continuous B) (z : ℤ × ℤ) :
    let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
    Tendsto (fun n => physicalCutoffKernel M n R ℏ B z) atTop
      (𝓝 (polarCutoffKernel R ℏ B ![a * (z.1 : ℝ), a * (z.2 : ℝ)])) := by
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) hM
  have ha₂ : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha)
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have h := (tendsto_cutoffMomentumGrid_inverseFourier ℏ R hR (fun p => B p i j)
    (hB.matrix_elem i j) ![a * (z.1 : ℝ), a * (z.2 : ℝ)]).comp (Filter.tendsto_add_atTop_nat 1)
  apply h.congr'
  refine Filter.Eventually.of_forall fun n => ?_
  have hn : 0 < n + 1 := Nat.succ_pos _
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm : ((n + 1 : ℕ) : ℝ)⁻¹ =
      2 * Real.pi * ℏ / ((M * (n + 1) : ℕ) * a) := by
    rw [Nat.cast_mul]
    dsimp [a]
    field_simp [hM, hn', hℏ, Real.pi_ne_zero]
  have hy : 2 * R * ((n + 1 : ℕ) : ℝ) < (M * (n + 1) : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right hNyquist (Nat.cast_pos.mpr hn)
  simp only [Function.comp_apply, physicalCutoffKernel, Matrix.smul_apply, smul_eq_mul]
  rw [kernel_cutoffSample (M * (n + 1)) (n + 1) hn R a ℏ ha hℏ hm hy B z.1 z.2 i j]
  change _ = ((a : ℂ) ^ 2)⁻¹ * ((a : ℂ) ^ 2 * _ * _)
  simp only [← mul_assoc, inv_mul_cancel₀ ha₂, one_mul]

end FixedDisplacement

end
end QuantumTheory.Transport.FiniteSiteFourier
