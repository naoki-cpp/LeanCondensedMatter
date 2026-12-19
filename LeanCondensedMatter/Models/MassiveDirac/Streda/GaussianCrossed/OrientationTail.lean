import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CompactOrientation
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.DisplacementGrid
import Mathlib.MeasureTheory.Function.L2Space

set_option linter.style.header false

/-!
# All-space source-orientation error of the regulated crossed response

A physical displacement disk is lifted into the same Cartesian coordinates as the Fourier
phase. The exact compact orientation bound extends to the full plane using tightness of one
scaled current and globally bounded Green L² masses.
-/

open Filter MeasureTheory QuantumTheory.Transport PolarRadialKernels
open scoped Matrix.Norms.Operator NNReal

noncomputable section

namespace QuantumTheory.Models.MassiveDirac

private theorem crossed_rowNorm_le {A : Matrix2} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ 2 * c := by
  rw [Matrix.linfty_opNorm_def]
  let d : ℝ≥0 := ⟨2 * c, by positivity⟩
  change ((↑(Finset.univ.sup fun i : Fin 2 => ∑ j, ‖A i j‖₊) : ℝ)) ≤ (d : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => by
    apply NNReal.coe_le_coe.mp
    rw [Fin.sum_univ_two, NNReal.coe_add]
    change ‖A i 0‖ + ‖A i 1‖ ≤ 2 * c
    linarith [hA i 0, hA i 1])

private theorem crossed_rowNorm_sq_le (A : Matrix2) :
    ‖A‖ ^ 2 ≤ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2 := by
  let S : ℝ := 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖A i j‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hrow (i : Fin 2) : ‖A i 0‖ + ‖A i 1‖ ≤ √S := by
    have hsum : ∑ j : Fin 2, ‖A i j‖ ^ 2 ≤ ∑ k : Fin 2, ∑ j : Fin 2, ‖A k j‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ∑ j : Fin 2, ‖A k j‖ ^ 2)
        (fun k _ => by positivity) (Finset.mem_univ i)
    rw [Fin.sum_univ_two] at hsum
    have hle : (‖A i 0‖ + ‖A i 1‖) ^ 2 ≤ S := by
      dsimp [S]
      nlinarith only [hsum, sq_nonneg (‖A i 0‖ - ‖A i 1‖)]
    exact le_of_sq_le_sq (hle.trans_eq (Real.sq_sqrt hS).symm) (Real.sqrt_nonneg _)
  have hmax : ‖A‖ ≤ √S := by
    rw [Matrix.linfty_opNorm_def]
    let d : ℝ≥0 := ⟨√S, Real.sqrt_nonneg _⟩
    change ((↑(Finset.univ.sup fun i : Fin 2 => ∑ j, ‖A i j‖₊) : ℝ)) ≤ (d : ℝ)
    exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => by
      apply NNReal.coe_le_coe.mp
      rw [Fin.sum_univ_two, NNReal.coe_add]
      exact hrow i)
  calc
    ‖A‖ ^ 2 ≤ (√S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmax 2
    _ = S := Real.sq_sqrt hS

private theorem crossed_memLp_and_mass_of_entries
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (G : S → Matrix2)
    (hG : AEStronglyMeasurable G μ)
    (hi : ∀ i j, Integrable (fun r => ‖G r i j‖ ^ 2) μ) :
    MemLp G 2 μ ∧
      (∫ r, ‖G r‖ ^ 2 ∂μ) ≤ 2 * ∑ i : Fin 2, ∑ j : Fin 2, ∫ r, ‖G r i j‖ ^ 2 ∂μ := by
  let f : S → ℝ := fun r => 2 * ∑ i : Fin 2, ∑ j : Fin 2, ‖G r i j‖ ^ 2
  have hsum (i : Fin 2) : Integrable (fun r => ∑ j : Fin 2, ‖G r i j‖ ^ 2) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  have hIsum : Integrable (fun r => ∑ i : Fin 2, ∑ j : Fin 2, ‖G r i j‖ ^ 2) μ :=
    integrable_finsetSum _ fun i _ => hsum i
  have hf : Integrable f μ := hIsum.const_mul 2
  have hle : ∀ᵐ r ∂μ, ‖G r‖ ^ 2 ≤ f r := .of_forall (fun r => crossed_rowNorm_sq_le (G r))
  have hI : Integrable (fun r => ‖G r‖ ^ 2) μ := by
    apply hf.mono' ((hG.norm.aemeasurable.pow_const 2).aestronglyMeasurable)
    filter_upwards [hle] with r hr
    change |‖G r‖ ^ 2| ≤ f r
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hr
  refine ⟨(memLp_two_iff_integrable_sq_norm hG).2 hI, (integral_mono_ae hI hf hle).trans_eq ?_⟩
  change (∫ r, 2 * (∑ i : Fin 2, ∑ j : Fin 2, ‖G r i j‖ ^ 2) ∂μ) = _
  rw [integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hsum i)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum Finset.univ (fun j _ => hi i j)

private theorem crossed_polar_of_notMem_disk {R : ℝ} (x : Fin 2 → ℝ)
    (hx : x ∉ momentumDisk R) : ∃ (r θ : ℝ), R < r ∧ x = polarPoint2D r θ := by
  let z := Complex.measurableEquivPi.symm x
  refine ⟨‖z‖, z.arg, ?_, ?_⟩
  · by_contra! hc
    exact hx ⟨z, by simpa [Metric.mem_closedBall] using hc, Complex.measurableEquivPi.apply_symm_apply x⟩
  · rw [← Complex.measurableEquivPi.apply_symm_apply x]
    funext i
    fin_cases i
    · change z.re = ‖z‖ * Real.cos z.arg
      exact (Complex.norm_mul_cos_arg z).symm
    · change z.im = ‖z‖ * Real.sin z.arg
      exact (Complex.norm_mul_sin_arg z).symm

private theorem crossed_isCompact_disk (R : ℝ) : IsCompact (momentumDisk R) :=
  (isCompact_closedBall (0 : ℂ) R).image
    Complex.basisOneI.equivFun.toContinuousLinearEquiv.continuous

/-- The positive regulators are eventually in their defining physical ranges. -/
private theorem crossed_eventually_pos :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
  intro l
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with W hW
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact ⟨hW, hη⟩

private theorem crossed_aestronglyMeasurable_of_continuous
    {f : (Fin 2 → ℝ) → Matrix2} (hf : Continuous f) :
    AEStronglyMeasurable f volume := by
  letI : TopologicalSpace.PseudoMetrizableSpace Matrix2 :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))
  exact hf.aestronglyMeasurable

private theorem crossed_integrable_reflect (f : (Fin 2 → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun x => f (-x)) := by
  let e := MeasurableEquiv.neg (Fin 2 → ℝ)
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  exact (he.integrable_comp_emb e.measurableEmbedding (g := f)).2 hf

private theorem crossed_weighted_green_mass (v m E ℏ P : ℝ) (s : SpectralSide)
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) (x : Fin 2 → ℝ) :=
      ((√q.1 : ℝ) : ℂ) • finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P x
    ∃ B : ℝ, ∀ᶠ q in l.curry l, MemLp (G q) 2 ∧ MemLp (fun x => G q (-x)) 2 ∧
      (∫ x, ‖G q x‖ ^ 2) ≤ B := by
  intro l G
  let U (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  have h (i j : Fin 2) : ∃ C : ℝ, ∀ᶠ q in l.curry l, q.1 * ∫ x, ‖U q x i j‖ ^ 2 ≤ C :=
    isBoundedUnder_disorder_mul_integral_norm_sq_realSpaceGreen_ordered v m E ℏ P s i j
      hv hh hP hmetal hcut
  choose C hC using h
  have hb : ∀ᶠ q in l.curry l, ∀ i j, q.1 * ∫ x, ‖U q x i j‖ ^ 2 ≤ C i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hC i j
  refine ⟨2 * ∑ i : Fin 2, ∑ j : Fin 2, C i j, ?_⟩
  filter_upwards [crossed_eventually_pos, hb] with q hq hqB
  have hG : Continuous (G q) := by
    change Continuous (fun x => ((√q.1 : ℝ) : ℂ) • U q x)
    exact (continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP).const_smul
      ((√q.1 : ℝ) : ℂ)
  have eq (i j : Fin 2) (x : Fin 2 → ℝ) : ‖G q x i j‖ ^ 2 = q.1 * ‖U q x i j‖ ^ 2 := by
    simp only [G, U, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hq.1.le]
  have hI (i j : Fin 2) : Integrable (fun x => ‖G q x i j‖ ^ 2) := by
    simp_rw [eq]
    exact (finiteCutoffBornDyson_realSpaceGreen_plancherel s v m E q.2 q.1 ℏ P i j
      hq.2.ne' hq.1.le hh hP).1.const_mul _
  have hG' := crossed_memLp_and_mass_of_entries volume (G q)
    (crossed_aestronglyMeasurable_of_continuous hG) hI
  have hGn := crossed_memLp_and_mass_of_entries volume (fun x => G q (-x))
    (crossed_aestronglyMeasurable_of_continuous (hG.comp continuous_neg))
    (fun i j => crossed_integrable_reflect (fun x => ‖G q x i j‖ ^ 2) (hI i j))
  refine ⟨hG'.1, hGn.1, hG'.2.trans ?_⟩
  simp_rw [eq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hqB i j) (by norm_num)

/-- At fixed metallic momentum cutoff, replacing the mixed source orientation by the same AR
orientation in either diagonal-dressed crossed trace gives a vanishing all-space difference
in the ordered limit.
The estimate uses both the single-current exterior tightness and normalized
Green-function Plancherel; it neither removes the momentum cutoff nor computes
the common limiting crossed conductivity. -/
theorem tendsto_integral_univ_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E ℏ P : ℝ) (hv : v ≠ 0) (hh : 0 < ℏ) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => ∫ x, weightedCrossedOrientationError d v m E q.2 q.1 ℏ P x)
      (l.curry l) (nhds 0) := by
  intro l
  let U (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let G (q : ℝ × ℝ) s (x : Fin 2 → ℝ) := ((√q.1 : ℝ) : ℂ) • U q s x
  let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P
  let V (q : ℝ × ℝ) i := F q • InternalSpace.inPlanePauli i
  let J (q : ℝ × ℝ) s i := finiteCutoffContinuumBornDysonFourierVertex s (V q i) v m E q.2 q.1 ℏ P
  let H (q : ℝ × ℝ) : Fin 2 → (Fin 2 → ℝ) → Matrix2 :=
    ![(fun x => (q.1 : ℂ) • J q .advanced 0 x),
      (fun x => J q .retarded 1 x - J q .advanced 1 x)]
  let K q := gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (H q)
  let D (n : ℕ) := momentumDisk (n : ℝ)
  have hD (n : ℕ) : IsCompact (D n) := crossed_isCompact_disk n
  have eqK (q : ℝ × ℝ) (hq : 0 ≤ q.1) (x : Fin 2 → ℝ) :
      weightedCrossedOrientationError d v m E q.2 q.1 ℏ P x = K q x := by
    have eqJ : (fun i => J q .advanced i) = ![J q .advanced 0,J q .advanced 1] := by
      funext i; fin_cases i <;> rfl
    change (q.1 : ℂ)^2 * (gaussianCrossedTraceKernel d _ _ ![J q .advanced 0,J q .retarded 1] x -
      gaussianCrossedTraceKernel d _ _ (fun i => J q .advanced i) x) = _
    rw [eqJ]
    exact gaussianCrossedTraceKernel_weighted_source_sub d (U q .retarded) (U q .advanced)
      (J q .advanced 0) (J q .retarded 1) (J q .advanced 1) x q.1 hq
  have hK (q : ℝ × ℝ) (hη : 0 < q.2) (hW : 0 ≤ q.1) : Continuous (K q) := by
    have hG (s : SpectralSide) : Continuous (G q s) := by
      change Continuous (fun x => ((√q.1 : ℝ) : ℂ) • U q s x)
      exact (continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hη.ne' hW hP).const_smul
        ((√q.1 : ℝ) : ℂ)
    have hJ (s : SpectralSide) (i : Fin 2) : Continuous (J q s i) :=
      continuous_finiteCutoffContinuumBornDysonFourierVertex s (V q i) v m E q.2 q.1 ℏ P hη.ne' hW hP
    refine continuous_crossedTrace d (G q) (H q) hG (fun i => ?_)
    fin_cases i
    · exact (hJ .advanced 0).const_smul (q.1 : ℂ)
    · exact (hJ .retarded 1).sub (hJ .advanced 1)
  obtain ⟨BR, hBR⟩ := crossed_weighted_green_mass v m E ℏ P .retarded hv hh.ne' hP hmetal hcut
  obtain ⟨BA, hBA⟩ := crossed_weighted_green_mass v m E ℏ P .advanced hv hh.ne' hP hmetal hcut
  let B := max 0 (max BR BA)
  have hB : 0 ≤ B := le_max_left _ _
  obtain ⟨mJ, hMJ⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E ℏ P 1 hv hh.ne' hP hmetal hcut
  let c := max 0 mJ
  let M := 2 * c
  have hc : 0 ≤ c := le_max_left _ _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdefect : ∀ᶠ q in l.curry l, ∀ x, ‖H q 1 x‖ ≤ M := by
    filter_upwards [hMJ] with q h x
    exact crossed_rowNorm_le hc (fun i j => ((h x i j).2).trans (le_max_right _ _))
  have eqInt : (fun q : ℝ × ℝ => ∫ x, K q x) =ᶠ[l.curry l]
      (fun q : ℝ × ℝ => ∫ x, weightedCrossedOrientationError d v m E q.2 q.1 ℏ P x) := by
    filter_upwards [crossed_eventually_pos] with q hq
    exact integral_congr_ae (.of_forall fun x => (eqK q hq.1.le x).symm)
  refine Filter.Tendsto.congr' eqInt ?_
  apply tendsto_integral_gaussianCrossedTraceKernel_of_window_tail volume (l.curry l) d
    (fun q => G q .retarded) (fun q => G q .advanced) H D
    (fun n => (hD n).measurableSet) M B hM hB
  · let μ : Measure (Fin 2 → ℝ) := volume
    have hn := Measure.measurePreserving_neg μ
    have hmass (s : SpectralSide) (q : ℝ × ℝ) :
        (∫ x, ‖G q s (-x)‖ ^ 2) = (∫ x, ‖G q s x‖ ^ 2) :=
      hn.integral_comp' (f := MeasurableEquiv.neg _) (fun x => ‖G q s x‖ ^ 2)
    filter_upwards [crossed_eventually_pos, hBR, hBA] with q hq hR hA
    have hRb := hR.2.2.trans ((le_max_left BR BA).trans (le_max_right 0 _))
    have hAb := hA.2.2.trans ((le_max_right BR BA).trans (le_max_right 0 _))
    refine ⟨(hK q hq.2 hq.1.le).aestronglyMeasurable, hR.2.1, ?_, ?_⟩
    · cases d
      · exact hA.2.1
      · exact hR.1
    · rw [hmass .retarded q]
      calc
        _ ≤ √B * √B := by
          apply mul_le_mul (Real.sqrt_le_sqrt hRb) (Real.sqrt_le_sqrt ?_)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
          cases d
          · change (∫ x, ‖G q .advanced (-x)‖ ^ 2) ≤ B
            exact (hmass .advanced q).trans_le hAb
          · exact hRb
        _ = B := Real.mul_self_sqrt hB
  · intro n
    refine ⟨?_, ?_⟩
    · filter_upwards [crossed_eventually_pos] with q hq
      exact (hK q hq.2 hq.1.le).continuousOn.integrableOn_compact (hD n)
    · apply (tendsto_integral_weightedCrossedOrientationError d v m E ℏ P n hv hh.ne' hP
        (Nat.cast_nonneg _) hmetal hcut).congr'
      filter_upwards [crossed_eventually_pos] with q hq
      have eq : weightedCrossedOrientationError d v m E q.2 q.1 ℏ P = K q :=
        funext (eqK q hq.1.le)
      rw [eq]
      exact (integral_momentumDisk_eq_polar n (Nat.cast_nonneg _) (K q)
        (hK q hq.2 hq.1.le)).symm
  · intro δ hδ
    obtain ⟨R, hR⟩ := eventually_small_exterior_weightedFourier_current_ordered v m E ℏ P 0
      hv hh hP hmetal hcut (δ / 2) (half_pos hδ)
    obtain ⟨n, hn⟩ := exists_nat_ge R
    refine ⟨n, ?_⟩
    filter_upwards [hR, hdefect] with q hq hY
    filter_upwards [ae_restrict_mem ((hD n).measurableSet.compl)] with x hx
    obtain ⟨r, θ, hr, heq⟩ := crossed_polar_of_notMem_disk x hx
    refine ⟨?_, hY _⟩
    have hX (i j : Fin 2) : ‖(H q 0 x) i j‖ ≤ δ / 2 := by
      rw [heq]
      exact hq r (hn.trans hr.le) θ .advanced i j
    exact (crossed_rowNorm_le (half_pos hδ).le hX).trans_eq (by ring)

end QuantumTheory.Models.MassiveDirac

