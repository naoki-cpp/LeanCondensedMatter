import LeanCondensedMatter.Math.Analysis.Fourier.DiskGrid
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CompactOrientation
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.DisplacementGrid
import LeanCondensedMatter.Math.Analysis.Calculus.L2WindowTail
import Mathlib.MeasureTheory.Function.L2Space
import LeanCondensedMatter.Math.Analysis.Calculus.CurriedDominatedConvergence
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.SpectralBoundary

set_option linter.style.header false

/-!
# All-space orientation and dressing errors of the regulated crossed response

A physical displacement disk is lifted into the same Cartesian coordinates as the Fourier
phase. The exact compact orientation bound extends to the full plane using tightness of one
scaled current and globally bounded Green L² masses. The same masses control the
full-vs-diagonal dressing tail, which contains one defect current on either leg.
-/

open DiskGrid
open Filter MeasureTheory QuantumTheory.Transport PolarRadialKernels
open scoped Matrix.Norms.Operator NNReal

noncomputable section

namespace QuantumTheory.Models.MassiveDirac

private theorem crossed_rowNorm_le {A : InternalSpace.PauliMatrix} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ 2 * c := by
  rw [Matrix.linfty_opNorm_def]
  let d : ℝ≥0 := ⟨2 * c, by positivity⟩
  change ((↑(Finset.univ.sup fun i : Fin 2 => ∑ j, ‖A i j‖₊) : ℝ)) ≤ (d : ℝ)
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ => by
    apply NNReal.coe_le_coe.mp
    rw [Fin.sum_univ_two, NNReal.coe_add]
    change ‖A i 0‖ + ‖A i 1‖ ≤ 2 * c
    linarith [hA i 0, hA i 1])

private theorem crossed_rowNorm_sq_le (A : InternalSpace.PauliMatrix) :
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
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (G : S → InternalSpace.PauliMatrix)
    (hG : AEStronglyMeasurable G μ)
    (hi : ∀ i j, Integrable (fun r => ‖G r i j‖ ^ 2) μ) :
    ∃ _hi : Integrable (fun r => ‖G r‖ ^ 2) μ, MemLp G 2 μ ∧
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
  refine ⟨hI, (memLp_two_iff_integrable_sq_norm hG).2 hI, (integral_mono_ae hI hf hle).trans_eq ?_⟩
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
  have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  exact (h.prod_mk h).filter_mono curry_le_prod

private theorem crossed_aestronglyMeasurable_of_continuous
    {f : (Fin 2 → ℝ) → InternalSpace.PauliMatrix} (hf : Continuous f) :
    AEStronglyMeasurable f volume := by
  letI : TopologicalSpace.PseudoMetrizableSpace InternalSpace.PauliMatrix :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ))
  exact hf.aestronglyMeasurable

private theorem crossed_integrable_reflect (f : (Fin 2 → ℝ) → ℝ) (hf : Integrable f) :
    Integrable (fun x => f (-x)) := by
  let e := MeasurableEquiv.neg (Fin 2 → ℝ)
  have he : MeasurePreserving e volume volume := Measure.measurePreserving_neg volume
  exact (he.integrable_comp_emb e.measurableEmbedding (g := f)).2 hf

private def crossedGreenMassBound {E : Type} [NormedAddCommGroup E]
    (G : (Fin 2 → ℝ) → E) (B : ℝ) : Prop :=
  ∃ _h : MemLp G 2, MemLp (fun x => G (-x)) 2 ∧ (∫ x, ‖G x‖ ^ 2) ≤ B

private def crossedGreenPairMassBound {E : Type} [NormedAddCommGroup E]
    (R S : (Fin 2 → ℝ) → E) (B : ℝ) : Prop :=
  MemLp R 2 ∧ MemLp S 2 ∧ √(∫ x, ‖R x‖ ^ 2) * √(∫ x, ‖S x‖ ^ 2) ≤ B

private theorem crossed_weighted_green_mass (v m E ℏ P : ℝ) [NeZero ℏ] (s : SpectralSide)
    (hP : 0 ≤ P) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) (x : Fin 2 → ℝ) :=
      ((√(max 0 q.1) : ℝ) : ℂ) • finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P x
    ∃ B : ℝ, ∀ᶠ q in l.curry l, crossedGreenMassBound (G q) B := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l G
  let U (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  have _hiDisk (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) (i j : Fin 2) :=
    integrableOn_momentumDisk
      (((continuous_finiteCutoffContinuumBornDysonGreenMatrix s v m E q.2 q.1 ℏ P
        hη.ne' hW.le hP).matrix_elem i j).norm.pow 2) P
  have hU (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) (i j : Fin 2) :=
    (finiteCutoffBornDyson_realSpaceGreen_plancherel s v m E q.2 q.1 ℏ P i j
      hη.ne' hW.le hP).1
  have h (i j : Fin 2) : ∃ C : ℝ, ∀ᶠ q in l.curry l, q.1 * ∫ x, ‖U q x i j‖ ^ 2 ≤ C :=
    isBoundedUnder_disorder_mul_integral_norm_sq_realSpaceGreen_ordered v m E ℏ P s i j
      hP hmetal hcut
  choose C hC using h
  have hb : ∀ᶠ q in l.curry l, ∀ i j, 0 < q.1 → 0 < q.2 →
      q.1 * ∫ x, ‖U q x i j‖ ^ 2 ≤ C i j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine (hC i j).mp (crossed_eventually_pos.mono ?_)
    intro q hq
    have _hi := hU q hq.1 hq.2 i j
    exact fun h _ _ => h
  refine ⟨2 * ∑ i : Fin 2, ∑ j : Fin 2, C i j, ?_⟩
  filter_upwards [crossed_eventually_pos, hb] with q hq hqB
  have hUq := hU q hq.1 hq.2
  have hG : Continuous (G q) := by
    change Continuous (fun x => ((√(max 0 q.1) : ℝ) : ℂ) • U q x)
    exact (continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP).const_smul
      ((√(max 0 q.1) : ℝ) : ℂ)
  have eq (i j : Fin 2) (x : Fin 2 → ℝ) : ‖G q x i j‖ ^ 2 = q.1 * ‖U q x i j‖ ^ 2 := by
    simp only [G, U, max_eq_right hq.1.le, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hq.1.le]
  have hI (i j : Fin 2) : Integrable (fun x => ‖G q x i j‖ ^ 2) := by
    simp_rw [eq]
    exact (hUq i j).const_mul _
  obtain ⟨_hiG, hG', hbound⟩ := crossed_memLp_and_mass_of_entries volume (G q)
    (crossed_aestronglyMeasurable_of_continuous hG) hI
  have hIn (i j : Fin 2) := crossed_integrable_reflect (fun x => ‖G q x i j‖ ^ 2) (hI i j)
  obtain ⟨_hiGn, hGn, _⟩ := crossed_memLp_and_mass_of_entries volume (fun x => G q (-x))
    (crossed_aestronglyMeasurable_of_continuous (hG.comp continuous_neg)) hIn
  refine ⟨hG', hGn, hbound.trans ?_⟩
  simp_rw [eq, integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hqB i j hq.1 hq.2) (by norm_num)

private theorem crossed_pair_mass_bound {E : Type} [NormedAddCommGroup E]
    (d : GaussianCrossedDiagram) (G : SpectralSide → (Fin 2 → ℝ) → E) {BR BA B : ℝ}
    (hR : crossedGreenMassBound (G .retarded) BR) (hA : crossedGreenMassBound (G .advanced) BA)
    (hB : 0 ≤ B) (hBR : BR ≤ B) (hBA : BA ≤ B) :
    let S (x : Fin 2 → ℝ) := match d with | .x => G .advanced (-x) | .psi => G .retarded x
    crossedGreenPairMassBound (fun x => G .retarded (-x)) S B := by
  intro S
  let μ : Measure (Fin 2 → ℝ) := volume
  have hn := Measure.measurePreserving_neg μ
  have hmass (s : SpectralSide) (_h : MemLp (G s) 2)
      (_hn : MemLp (fun x => G s (-x)) 2) :
      (∫ x, ‖G s (-x)‖ ^ 2) = (∫ x, ‖G s x‖ ^ 2) :=
    hn.integral_comp' (f := MeasurableEquiv.neg _) (fun x => ‖G s x‖ ^ 2)
  obtain ⟨hR', hRn, hRb'⟩ := hR
  obtain ⟨hA', hAn, hAb'⟩ := hA
  have hRb := hRb'.trans hBR
  have hAb := hAb'.trans hBA
  have hS : MemLp S 2 := by
    cases d
    · exact hAn
    · exact hR'
  refine ⟨hRn, hS, ?_⟩
  rw [hmass .retarded hR' hRn]
  calc
    _ ≤ √B * √B := by
      apply mul_le_mul (Real.sqrt_le_sqrt hRb) (Real.sqrt_le_sqrt ?_)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      cases d
      · change (∫ x, ‖G .advanced (-x)‖ ^ 2) ≤ B
        exact (hmass .advanced hA' hAn).trans_le hAb
      · exact hRb
    _ = B := Real.mul_self_sqrt hB

private theorem crossed_weighted_green_pair_mass (d : GaussianCrossedDiagram)
    (v m E ℏ P : ℝ) [NeZero ℏ] (hP : 0 ≤ P) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) (s : SpectralSide) (x : Fin 2 → ℝ) :=
      ((√(max 0 q.1) : ℝ) : ℂ) • finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P x
    let R (q : ℝ × ℝ) (x : Fin 2 → ℝ) := G q .retarded (-x)
    let S (q : ℝ × ℝ) (x : Fin 2 → ℝ) := match d with | .x => G q .advanced (-x) | .psi => G q .retarded x
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q in l.curry l, crossedGreenPairMassBound (R q) (S q) B := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l G R S
  obtain ⟨BR, hBR⟩ := crossed_weighted_green_mass v m E ℏ P .retarded hP hmetal hcut
  obtain ⟨BA, hBA⟩ := crossed_weighted_green_mass v m E ℏ P .advanced hP hmetal hcut
  let B := max 0 (max BR BA)
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B, hB, ?_⟩
  filter_upwards [hBR, hBA] with q hR hA
  exact crossed_pair_mass_bound d (G q) hR hA hB
    ((le_max_left BR BA).trans (le_max_right 0 _)) ((le_max_right BR BA).trans (le_max_right 0 _))

/-- At fixed metallic momentum cutoff, replacing the mixed source orientation by the same AR
orientation in either diagonal-dressed crossed trace gives a vanishing all-space difference
in the ordered limit.
The estimate uses both the single-current exterior tightness and normalized
Green-function Plancherel; it neither removes the momentum cutoff nor computes
the common limiting crossed conductivity. -/
theorem tendsto_integral_univ_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E ℏ P : ℝ) [NeZero ℏ] (hh : 0 < ℏ) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    (∀ᶠ q : ℝ × ℝ in l.curry l, Integrable (weightedCrossedOrientationError d v m E q.2 q.1 ℏ P)) ∧
      Tendsto (fun q : ℝ × ℝ => ∫ x, weightedCrossedOrientationError d v m E q.2 q.1 ℏ P x)
        (l.curry l) (nhds 0) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  let U (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let G (q : ℝ × ℝ) s (x : Fin 2 → ℝ) := ((√(max 0 q.1) : ℝ) : ℂ) • U q s x
  let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P
  let V (q : ℝ × ℝ) i := F q • InternalSpace.inPlanePauli i
  let J (q : ℝ × ℝ) s i := finiteCutoffContinuumBornDysonFourierVertex s (V q i) v m E q.2 q.1 ℏ P
  let H (q : ℝ × ℝ) : Fin 2 → (Fin 2 → ℝ) → InternalSpace.PauliMatrix :=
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
    have h := gaussianCrossedTraceKernel_weighted_sub d (U q .retarded) (U q .advanced)
      (J q .advanced 0) (J q .retarded 1) (J q .advanced 0) (J q .advanced 1) x q.1 hq
    cases d <;> simpa [K, G, H, max_eq_right hq, gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord] using h
  have hK (q : ℝ × ℝ) (hη : 0 < q.2) (hW : 0 ≤ q.1) : Continuous (K q) := by
    have hG (s : SpectralSide) : Continuous (G q s) := by
      change Continuous (fun x => ((√(max 0 q.1) : ℝ) : ℂ) • U q s x)
      exact (continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hη.ne' hW hP).const_smul
        ((√(max 0 q.1) : ℝ) : ℂ)
    have hJ (s : SpectralSide) (i : Fin 2) : Continuous (J q s i) :=
      continuous_finiteCutoffContinuumBornDysonFourierVertex s (V q i) v m E q.2 q.1 ℏ P hη.ne' hW hP
    refine continuous_crossedTrace d (G q) (H q) hG (fun i => ?_)
    fin_cases i
    · exact (hJ .advanced 0).const_smul (q.1 : ℂ)
    · exact (hJ .retarded 1).sub (hJ .advanced 1)
  obtain ⟨B, hB, hMass⟩ := crossed_weighted_green_pair_mass d v m E ℏ P hP hmetal hcut
  obtain ⟨mJ, hMJ⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E ℏ P 1 hP hmetal hcut
  let c := max 0 mJ
  let M := 2 * c
  have hc : 0 ≤ c := le_max_left _ _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hdefect : ∀ᶠ q in l.curry l, ∀ x, ‖H q 1 x‖ ≤ M := by
    filter_upwards [hMJ] with q h x
    exact crossed_rowNorm_le hc (fun i j => ((h x i j).2).trans (le_max_right _ _))
  suffices h : (∀ᶠ q in l.curry l, Integrable (K q)) ∧
      Tendsto (fun q => ∫ x, K q x) (l.curry l) (nhds 0) by
    have hEq : ∀ᶠ q in l.curry l,
        K q = weightedCrossedOrientationError d v m E q.2 q.1 ℏ P := by
      filter_upwards [crossed_eventually_pos] with q hq
      exact funext fun x => (eqK q hq.1.le x).symm
    have hiK := h.1
    have hi : ∀ᶠ q in l.curry l, Integrable (weightedCrossedOrientationError d v m E q.2 q.1 ℏ P) := by
      filter_upwards [hiK, hEq] with q hq heq
      exact heq ▸ hq
    refine ⟨hi, h.2.congr' ?_⟩
    refine ((hiK.and hi).and hEq).mono ?_
    intro q hq
    have _hiK := hq.1.1
    have _hi := hq.1.2
    change (∫ x, K q x) = ∫ x, weightedCrossedOrientationError d v m E q.2 q.1 ℏ P x
    rw [hq.2]
  apply tendsto_integral_gaussianCrossedTraceKernel_of_window_tail volume (l.curry l) d
    (fun q => G q .retarded) (fun q => G q .advanced) H D
    (fun n => (hD n).measurableSet) M B hM hB
  · have hmeas : ∀ᶠ q in l.curry l, AEStronglyMeasurable (K q) volume :=
      crossed_eventually_pos.mono fun q hq => (hK q hq.2 hq.1.le).aestronglyMeasurable
    have h := hmeas.and hMass
    exact h
  · intro n
    have hi : ∀ᶠ q in l.curry l, IntegrableOn
        (gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (H q)) (D n) :=
      crossed_eventually_pos.mono fun q hq =>
        (hK q hq.2 hq.1.le).continuousOn.integrableOn_compact (hD n)
    refine ⟨hi, ?_⟩
    apply (tendsto_integral_weightedCrossedOrientationError d v m E ℏ P n hP
      (Nat.cast_nonneg _) hmetal hcut).congr'
    refine crossed_eventually_pos.mono ?_
    intro q hq
    have hc := hK q hq.2 hq.1.le
    have _hf := continuous_weightedCrossedOrientationError d v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP
    have eq : weightedCrossedOrientationError d v m E q.2 q.1 ℏ P = K q :=
      funext (eqK q hq.1.le)
    change (∫ ρ in (0 : ℝ)..(n : ℝ), ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * weightedCrossedOrientationError d v m E q.2 q.1 ℏ P (polarPoint2D ρ θ)) =
        ∫ x in D n, K q x
    rw [eq]
    exact (integral_momentumDisk_eq_polar n (Nat.cast_nonneg _) (K q) hc).symm
  · intro δ hδ
    obtain ⟨R, hR⟩ := eventually_small_exterior_weightedFourier_current_ordered v m E ℏ P 0
      hh hP hmetal hcut (δ / 2) (half_pos hδ)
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

private theorem crossed_neg_mem_disk {R : ℝ} {x : Fin 2 → ℝ} (hx : x ∈ momentumDisk R) :
    -x ∈ momentumDisk R := by
  obtain ⟨z, hz, rfl⟩ := hx
  refine ⟨-z, ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using hz
  · change Complex.basisOneI.equivFun (-z) = -(Complex.basisOneI.equivFun z)
    exact map_neg _ _

/-- At fixed metallic momentum cutoff, removing the transverse feedback from
the two source vertices changes neither whole-plane crossed diagram in the
ordered width-first weak-disorder limit: the full-minus-diagonal X and Ψ
integrals tend to zero. The propagators and the sandwich orders on both legs
are the same on both sides. This proves a dressing reduction, not removal of
the momentum cutoff or a value for the surviving conductivity. -/
theorem tendsto_integral_univ_weightedCrossedDressingError
    (d : GaussianCrossedDiagram) (side : Fin 2 → SpectralSide) (v m E ℏ P : ℝ) [NeZero ℏ]
    (hh : 0 < ℏ) (hP : 0 ≤ P) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    (∀ᶠ q : ℝ × ℝ in l.curry l, Integrable (weightedCrossedDressingError d side v m E q.2 q.1 ℏ P)) ∧
      Tendsto (fun q : ℝ × ℝ => ∫ x, weightedCrossedDressingError d side v m E q.2 q.1 ℏ P x)
        (l.curry l) (nhds 0) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  let U (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let G (q : ℝ × ℝ) s (x : Fin 2 → ℝ) := ((√(max 0 q.1) : ℝ) : ℂ) • U q s x
  let R (q : ℝ × ℝ) (x : Fin 2 → ℝ) := G q .retarded (-x)
  let S (q : ℝ × ℝ) (x : Fin 2 → ℝ) := match d with | .x => G q .advanced (-x) | .psi => G q .retarded x
  let τ (x : Fin 2 → ℝ) := match d with | .x => x | .psi => -x
  let k : ℝ := match d with | .x => 1 | .psi => 2
  let F (q : ℝ × ℝ) i := bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  let D (q : ℝ × ℝ) i := bornDysonDiagonalDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  let K (q : ℝ × ℝ) := weightedCrossedDressingError d side v m E q.2 q.1 ℏ P
  let Δ (q : ℝ × ℝ) i (x : Fin 2 → ℝ) := F q i x - D q i x
  let DF (q : ℝ × ℝ) i (x : Fin 2 → ℝ) := (q.1 : ℂ) • F q i x
  let DD (q : ℝ × ℝ) i (x : Fin 2 → ℝ) := (q.1 : ℂ) • D q i x
  let window (n : ℕ) := momentumDisk (n : ℝ)
  have hD (n : ℕ) : IsCompact (window n) := crossed_isCompact_disk n
  have eqK (q : ℝ × ℝ) (hq : 0 ≤ q.1) (x : Fin 2 → ℝ) :
      K q x = gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) ![DF q 0, Δ q 1] x +
        gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) ![Δ q 0, DD q 1] x := by
    have eF : F q = ![F q 0, F q 1] := by funext i; fin_cases i <;> rfl
    have eD : D q = ![D q 0, D q 1] := by funext i; fin_cases i <;> rfl
    change (q.1 : ℂ)^2 * (gaussianCrossedTraceKernel d _ _ (F q) x -
      gaussianCrossedTraceKernel d _ _ (D q) x) = _
    rw [eF, eD]
    simp only [G, max_eq_right hq]
    exact gaussianCrossedTraceKernel_weighted_sub d (U q .retarded) (U q .advanced)
      (F q 0) (F q 1) (D q 0) (D q 1) x q.1 hq
  have hK (q : ℝ × ℝ) (hη : 0 < q.2) (hW : 0 ≤ q.1) : Continuous (K q) :=
    continuous_weightedCrossedDressingError d side v m E q.2 q.1 ℏ P hη.ne' hW hP
  obtain ⟨B, hB, hMass⟩ := crossed_weighted_green_pair_mass d v m E ℏ P hP hmetal hcut
  obtain ⟨b, hb⟩ := eventually_bounded_bornDysonDressedFourierCurrent_sub side v m E ℏ P hP hmetal hcut
  let M := 2 * max 0 b
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hΔ : ∀ᶠ q in l.curry l, ∀ i x, ‖Δ q i x‖ ≤ M := by
    filter_upwards [hb] with q h i x
    exact crossed_rowNorm_le (le_max_left _ _) (fun j k' => (h i x j k').trans (le_max_right _ _))
  apply MeasureTheory.tendsto_integral_of_window_tail_le_mul_norm volume (l.curry l) K R S
    window (fun n => (hD n).measurableSet) B hB
  · have hmeas : ∀ᶠ q in l.curry l, AEStronglyMeasurable (K q) volume :=
      crossed_eventually_pos.mono fun q hq => (hK q hq.2 hq.1.le).aestronglyMeasurable
    have h := hmeas.and hMass
    exact h
  · intro n
    have hi : ∀ᶠ q in l.curry l, IntegrableOn (K q) (window n) :=
      crossed_eventually_pos.mono fun q hq =>
        (hK q hq.2 hq.1.le).continuousOn.integrableOn_compact (hD n)
    refine ⟨hi, ?_⟩
    apply (tendsto_integral_weightedCrossedDressingError d side v m E ℏ P n
      hP (Nat.cast_nonneg _) hmetal hcut).congr'
    refine crossed_eventually_pos.mono ?_
    intro q hq
    have hc := hK q hq.2 hq.1.le
    exact (integral_momentumDisk_eq_polar n (Nat.cast_nonneg _) (K q) hc).symm
  · intro ε hε
    let c := ε / (16 * (M + 1))
    have hc : 0 < c := by dsimp [c]; positivity
    obtain ⟨R0, hR0⟩ := eventually_small_exterior_weightedFourier_current_ordered v m E ℏ P 0
      hh hP hmetal hcut (c / 2) (half_pos hc)
    obtain ⟨R1, hR1⟩ := eventually_small_exterior_weightedFourier_current_ordered v m E ℏ P 1
      hh hP hmetal hcut (c / 2) (half_pos hc)
    obtain ⟨n, hn⟩ := exists_nat_ge (max R0 R1)
    have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) (nhds 0) :=
      Filter.tendsto_fst.mono_left Filter.curry_le_prod |>.mono_right inf_le_left
    have hwM : ∀ᶠ q : ℝ × ℝ in l.curry l, q.1 * M < c := by
      have ht := hw.mul_const M
      rw [zero_mul] at ht
      exact ht.eventually (Iio_mem_nhds hc)
    have hk : 0 ≤ k := by cases d <;> norm_num [k]
    have hk4 : k * (Fintype.card (Fin 2) : ℝ) ≤ 4 := by cases d <;> norm_num [k]
    have hε' : k * (Fintype.card (Fin 2) : ℝ) * ((2 * c) * M + M * c) ≤ ε := calc
      _ ≤ 4 * ((2 * c) * M + M * c) := mul_le_mul_of_nonneg_right hk4 (by positivity)
      _ = c * (12 * M) := by
        rw [mul_comm M c, mul_assoc 2 c M, ← add_one_mul 2 (c * M), ← mul_assoc]
        norm_num
        ac_rfl
      _ ≤ c * (16 * (M + 1)) := by
        apply mul_le_mul_of_nonneg_left _ hc.le
        exact mul_le_mul (by norm_num) (le_add_of_nonneg_right zero_le_one) hM (by norm_num)
      _ = ε := div_mul_cancel₀ _ (by positivity)
    refine ⟨n, ?_⟩
    filter_upwards [hR0, hR1, hΔ, hwM, crossed_eventually_pos] with q h0 h1 hd hwq hq
    have small (i : Fin 2) (x : Fin 2 → ℝ) (hx : x ∉ window n) : ‖DD q i x‖ ≤ c := by
      obtain ⟨r, θ, hr, rfl⟩ := crossed_polar_of_notMem_disk x hx
      apply (crossed_rowNorm_le (half_pos hc).le ?_).trans_eq (by rw [two_mul, add_halves])
      intro j k'
      fin_cases i
      · exact h0 r ((le_max_left _ _).trans (hn.trans hr.le)) θ (side 0) j k'
      · exact h1 r ((le_max_right _ _).trans (hn.trans hr.le)) θ (side 1) j k'
    filter_upwards [ae_restrict_mem ((hD n).measurableSet.compl)] with x hx
    have hτ : τ x ∉ window n := by
      cases d
      · exact hx
      · intro hhx
        change -x ∈ momentumDisk (n : ℝ) at hhx
        exact hx (by simpa only [neg_neg] using crossed_neg_mem_disk hhx)
    have hFull : ‖DF q 0 x‖ ≤ 2 * c := by
      have hf : DF q 0 x = DD q 0 x + (q.1 : ℂ) • Δ q 0 x := by
        simp only [DF, DD, Δ, smul_sub]
        abel
      rw [hf]
      apply (norm_add_le _ _).trans
      have hterm : ‖(q.1 : ℂ) • Δ q 0 x‖ ≤ c := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq.1]
        exact (mul_le_mul_of_nonneg_left (hd 0 x) hq.1.le).trans hwq.le
      exact (add_le_add (small 0 x hx) hterm).trans_eq (two_mul c).symm
    rw [eqK q hq.1.le]
    refine (norm_add_le _ _).trans ((add_le_add
      (norm_gaussianCrossedTraceTensor_le d (G q .retarded) (G q .advanced) ![DF q 0, Δ q 1] x 0 1)
      (norm_gaussianCrossedTraceTensor_le d (G q .retarded) (G q .advanced) ![Δ q 0, DD q 1] x 0 1)).trans ?_)
    change k * (Fintype.card (Fin 2) : ℝ) * (‖DF q 0 x‖ * ‖Δ q 1 (τ x)‖) * (‖R q x‖ * ‖S q x‖) +
      k * (Fintype.card (Fin 2) : ℝ) * (‖Δ q 0 x‖ * ‖DD q 1 (τ x)‖) * (‖R q x‖ * ‖S q x‖) ≤ _
    calc
      _ = (k * (Fintype.card (Fin 2) : ℝ) *
        (‖DF q 0 x‖ * ‖Δ q 1 (τ x)‖ + ‖Δ q 0 x‖ * ‖DD q 1 (τ x)‖)) * (‖R q x‖ * ‖S q x‖) := by ring
      _ ≤ (k * (Fintype.card (Fin 2) : ℝ) * ((2 * c) * M + M * c)) * (‖R q x‖ * ‖S q x‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul hFull (hd 1 (τ x)) (norm_nonneg _) (by positivity))
            (mul_le_mul (hd 0 x) (small 1 (τ x) hτ) (norm_nonneg _) hM))
          (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hε' (by positivity)

open scoped ComplexConjugate

private theorem norm_spin_rotation (θ : ℝ) : ‖InternalSpace.inPlaneSpinRotation θ‖ = 1 := by
  rw [InternalSpace.inPlaneSpinRotation, Matrix.linfty_opNorm_diagonal]
  let w : Fin 2 → ℂ := ![1, Complex.exp ((θ : ℂ) * Complex.I)]
  change ‖w‖ = 1
  have hw (i : Fin 2) : ‖w i‖ = 1 := by
    fin_cases i <;> simp [w, Complex.norm_exp_ofReal_mul_I]
  have h : (fun i => ‖w i‖₊) = fun _ => (1 : ℝ≥0) := by
    funext i
    exact Subtype.ext (hw i)
  rw [Pi.norm_def, h, Finset.sup_const Finset.univ_nonempty]
  rfl

private theorem crossed_cartesian_eq_polar (x : Fin 2 → ℝ) :
    let z := Complex.measurableEquivPi.symm x
    x = polarPoint2D ‖z‖ z.arg := by
  intro z
  rw [← Complex.measurableEquivPi.apply_symm_apply x]
  funext i
  fin_cases i
  · change z.re = ‖z‖ * Real.cos z.arg
    exact (Complex.norm_mul_cos_arg z).symm
  · change z.im = ‖z‖ * Real.sin z.arg
    exact (Complex.norm_mul_sin_arg z).symm

/-- The clean hard-cutoff Green matrix in the same Cartesian coordinates as the Fourier phase. -/
def bornDysonCleanFourierGreen (s : SpectralSide) (v m E ℏ : ℝ)
    [_hv_ne : NeZero v] [_hbar_ne : NeZero ℏ] (P : ℝ)
    (hshell : E ^ 2 - m ^ 2 ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2)) (x : Fin 2 → ℝ) : InternalSpace.PauliMatrix :=
  let z := Complex.measurableEquivPi.symm x
  InternalSpace.inPlaneSpinRotation z.arg *
    finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P hshell ‖z‖ *
    InternalSpace.inPlaneSpinRotation (-z.arg)

private def onShellMomentum (v m E : ℝ) (hv : v ≠ 0) (hmetal : |m| < E) : ℝ :=
  have _hp : 0 ≤ (E ^ 2 - m ^ 2) / v ^ 2 :=
    (div_pos (sub_pos.mpr (sq_lt_sq.mpr (hmetal.trans_le (le_abs_self _)))) (sq_pos_of_ne_zero hv)).le
  Real.sqrt ((E ^ 2 - m ^ 2) / v ^ 2)

private def onShellSpinor (v m E : ℝ) (hv : v ≠ 0) (hmetal : |m| < E) (θ : ℝ) : InternalSpace.PauliMatrix :=
  let p₀ := onShellMomentum v m E hv hmetal
  (E : ℂ) • (1 : InternalSpace.PauliMatrix) + (m : ℂ) • InternalSpace.pauliZ +
    (((v * p₀ * Real.cos θ : ℝ) : ℂ) • InternalSpace.pauliX + ((v * p₀ * Real.sin θ : ℝ) : ℂ) • InternalSpace.pauliY)

private def onShellFourierPhase (v m E ℏ : ℝ) (hv : v ≠ 0) (_hh : ℏ ≠ 0)
    (hmetal : |m| < E) (r : Fin 2 → ℝ) (θ : ℝ) : ℂ :=
  let p₀ := onShellMomentum v m E hv hmetal
  Complex.exp (Complex.I * (((dotProduct (polarPoint2D p₀ θ) r / ℏ : ℝ) : ℂ)))

private theorem continuous_onShellSpinor (v m E : ℝ) (hv : v ≠ 0) (hmetal : |m| < E) :
    Continuous (onShellSpinor v m E hv hmetal) := by
  unfold onShellSpinor
  dsimp only
  exact continuous_const.add (((Complex.continuous_ofReal.comp
    (Real.continuous_cos.const_mul _)).smul continuous_const).add
    ((Complex.continuous_ofReal.comp (Real.continuous_sin.const_mul _)).smul continuous_const))

private theorem continuous_onShellFourierPhase (v m E ℏ : ℝ) (hv : v ≠ 0) (hh : ℏ ≠ 0)
    (hmetal : |m| < E) :
    Continuous (Function.uncurry (onShellFourierPhase v m E ℏ hv hh hmetal)) := by
  change Continuous (fun x : (Fin 2 → ℝ) × ℝ => onShellFourierPhase v m E ℏ hv hh hmetal x.1 x.2)
  unfold onShellFourierPhase
  simp only [dotProduct, Fin.sum_univ_two, polarPoint2D, Matrix.cons_val_zero, Matrix.cons_val_one]
  fun_prop

private theorem continuous_onShellCurrentEntry (v m E ℏ : ℝ)
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hmetal : |m| < E) (V : InternalSpace.PauliMatrix) (i j : Fin 2) :
    let N := onShellSpinor v m E hv hmetal
    Continuous (fun x : (Fin 2 → ℝ) × ℝ =>
      onShellFourierPhase v m E ℏ hv hh hmetal x.1 x.2 * (N x.2 * V * N x.2) i j) := by
  intro N
  have hn : Continuous (fun x : (Fin 2 → ℝ) × ℝ => N x.2) :=
    (continuous_onShellSpinor v m E hv hmetal).comp continuous_snd
  have hm : Continuous (fun x : (Fin 2 → ℝ) × ℝ => N x.2 * V * N x.2) :=
    (hn.matrix_mul continuous_const).matrix_mul hn
  exact (continuous_onShellFourierPhase v m E ℏ hv hh hmetal).mul (hm.matrix_elem i j)

/-- The common RA and AR angular mean of the on-shell weighted current. The shell mass
and the clean diagonal ladder factor are already included. -/
def bornDysonOnShellFourierCurrent (v m E ℏ : ℝ) (hv : v ≠ 0) (hh : ℏ ≠ 0)
    (hmetal : |m| < E) (s : Fin 2) (r : Fin 2 → ℝ) : InternalSpace.PauliMatrix :=
  let N := onShellSpinor v m E hv hmetal
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m E (sq_add_sq_ne_zero_of_metallic hmetal)
  have _hκ : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have _hE : 2 * (E ^ 2 + m ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (sq_add_sq_ne_zero_of_metallic hmetal)
  let V : InternalSpace.PauliMatrix := (1 - κ)⁻¹ • InternalSpace.inPlanePauli s
  fun i j =>
    have hc := continuous_onShellCurrentEntry v m E ℏ hv hh hmetal V i j
    have _hi : IntervalIntegrable (fun θ =>
        onShellFourierPhase v m E ℏ hv hh hmetal r θ * (N θ * V * N θ) i j)
        volume 0 (2 * Real.pi) :=
      (hc.comp ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable _ _
    ((((2 * (E ^ 2 + m ^ 2))⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        onShellFourierPhase v m E ℏ hv hh hmetal r θ * (N θ * V * N θ) i j)

private theorem continuous_bornDysonOnShellFourierCurrent (v m E ℏ : ℝ)
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hmetal : |m| < E) (s : Fin 2) :
    Continuous (bornDysonOnShellFourierCurrent v m E ℏ hv hh hmetal s) := by
  apply continuous_matrix
  intro i j
  let N := onShellSpinor v m E hv hmetal
  let κ : ℂ := continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m E (sq_add_sq_ne_zero_of_metallic hmetal)
  have _hκ : 1 - κ ≠ 0 := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  have _hE : 2 * (E ^ 2 + m ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (sq_add_sq_ne_zero_of_metallic hmetal)
  let V : InternalSpace.PauliMatrix := (1 - κ)⁻¹ • InternalSpace.inPlanePauli s
  let A (r : Fin 2 → ℝ) (θ : ℝ) :=
    onShellFourierPhase v m E ℏ hv hh hmetal r θ * (N θ * V * N θ) i j
  have hA : Continuous (Function.uncurry A) :=
    continuous_onShellCurrentEntry v m E ℏ hv hh hmetal V i j
  have _hi (r : Fin 2 → ℝ) : IntervalIntegrable (A r) volume 0 (2 * Real.pi) :=
    (hA.comp ((continuous_const (y := r)).prodMk continuous_id)).intervalIntegrable _ _
  change Continuous (fun r : Fin 2 → ℝ => ((((2 * (E ^ 2 + m ^ 2))⁻¹ / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), A r θ))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hA 0 (2 * Real.pi)).const_mul _

local instance : SecondCountableTopology InternalSpace.PauliMatrix :=
  (inferInstance : SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
/-- Borel measurability for the local matrix norm used in the crossed integrals. -/
local instance : MeasurableSpace InternalSpace.PauliMatrix := borel InternalSpace.PauliMatrix
local instance : BorelSpace InternalSpace.PauliMatrix := ⟨rfl⟩
local instance : MeasurableMul₂ InternalSpace.PauliMatrix :=
  ⟨(continuous_fst.matrix_mul continuous_snd :
    Continuous (fun p : InternalSpace.PauliMatrix × InternalSpace.PauliMatrix => p.1 * p.2)).measurable⟩

private theorem measurable_bornDysonCleanFourierGreen
    (s : SpectralSide) (v m E ℏ P : ℝ) (hh : ℏ ≠ 0)
    (hP : 0 ≤ P) (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    Measurable (bornDysonCleanFourierGreen (_hv_ne := ⟨hv⟩) (_hbar_ne := ⟨hh⟩) s v m E ℏ P
      ⟨radialShell_metallic hmetal, hcut⟩) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  letI : NeZero v := ⟨hv⟩
  letI : NeZero ℏ := ⟨hh⟩
  have hrad : Continuous (finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P
      ⟨radialShell_metallic hmetal, hcut⟩) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    let R := |r| + 1
    exact ((bounded_finiteCutoffBornDysonRadialGreen_ordered v m E ℏ P R hh hP hmetal hcut).2 s)
      |>.continuousAt (Icc_mem_nhds (by dsimp [R]; linarith [neg_abs_le r])
        (by dsimp [R]; linarith [le_abs_self r]))
  have hrot : Continuous InternalSpace.inPlaneSpinRotation := by
    unfold InternalSpace.inPlaneSpinRotation
    apply Continuous.matrix_diagonal
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun _ : ℝ => (1 : ℂ))
      exact continuous_const
    · change Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
      exact Complex.continuous_exp.comp (Complex.continuous_ofReal.mul_const _)
  have hz := Complex.measurableEquivPi.symm.measurable
  unfold bornDysonCleanFourierGreen
  exact ((hrot.measurable.comp (Complex.measurable_arg.comp hz)).mul
    (hrad.measurable.comp hz.norm)).mul (hrot.measurable.comp (Complex.measurable_arg.comp hz).neg)

private theorem tendsto_weightedFullCurrent_onShell
    (side : Fin 2 → SpectralSide) (s : Fin 2) (v m E ℏ P : ℝ) [NeZero ℏ] (r : Fin 2 → ℝ)
    (hP : 0 ≤ P) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) •
      bornDysonFullDressedFourierCurrent (side s) s v m E q.2 q.1 ℏ P r)
      (l.curry l) (nhds (bornDysonOnShellFourierCurrent v m E ℏ hv (NeZero.ne ℏ) hmetal s r)) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  obtain ⟨C, hC⟩ := eventually_bounded_bornDysonDressedFourierCurrent_sub side v m E ℏ P hP hmetal hcut
  let D (q : ℝ × ℝ) := (bornDysonFullDressedFourierCurrent (side s) s v m E q.2 q.1 ℏ P r -
      bornDysonDiagonalDressedFourierCurrent (side s) s v m E q.2 q.1 ℏ P r) i j
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) (nhds 0) :=
    (Filter.tendsto_fst.mono_left Filter.curry_le_prod).mono_right inf_le_left
  have hD : Tendsto (fun q => (q.1 : ℂ) * D q) (l.curry l) (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (by simpa using hw.norm.mul_const (max 0 C))
    filter_upwards [hC] with q hq
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left ((hq s r i j).trans (le_max_right _ _)) (norm_nonneg _)
  have hdiag : Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) *
      bornDysonDiagonalDressedFourierCurrent (side s) s v m E q.2 q.1 ℏ P r i j)
      (l.curry l) (nhds (bornDysonOnShellFourierCurrent v m E ℏ hv (NeZero.ne ℏ) hmetal s r i j)) :=
    tendsto_weightedFourier_current_onShell_ordered v m E ℏ P s i j (side s) r hP hmetal hcut
  have ht := hdiag.add hD
  rw [add_zero] at ht
  apply ht.congr
  intro q
  simp only [Matrix.smul_apply, smul_eq_mul, D, Matrix.sub_apply]
  ring

private theorem eventually_norm_realSpaceGreen_disk (v m E ℏ P R : ℝ) [NeZero ℏ]
    (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ q : ℝ × ℝ in l.curry l,
      ∀ s x, x ∈ momentumDisk R → ‖G q s x‖ ≤ B := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l G
  obtain ⟨B, hB⟩ := (bounded_finiteCutoffBornDysonRadialGreen_ordered v m E ℏ P R (NeZero.ne ℏ) hP hmetal hcut).1
  refine ⟨max 0 B, le_max_left _ _, ?_⟩
  filter_upwards [hB] with q hq
  intro s x hx
  let z := Complex.measurableEquivPi.symm x
  have hρ : ‖z‖ ≤ R := by
    obtain ⟨y, hy, rfl⟩ := hx
    simpa [z, Metric.mem_closedBall, dist_zero_right] using hy
  have hr : ‖z‖ ∈ Set.Icc (-R) R := ⟨(neg_nonpos.mpr hR).trans (norm_nonneg _), hρ⟩
  change ‖finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P x‖ ≤ _
  have hpol : G q s x = InternalSpace.inPlaneSpinRotation z.arg *
      finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P ‖z‖ *
      InternalSpace.inPlaneSpinRotation (-z.arg) :=
    (congrArg (G q s) (crossed_cartesian_eq_polar x)).trans
      (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_radial_spinRotation
        s v m E q.2 q.1 ℏ P ‖z‖ z.arg)
  rw [show finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P x = _ from hpol]
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
  rw [norm_spin_rotation, norm_spin_rotation, one_mul, mul_one]
  exact (hq s ‖z‖ hr).trans (le_max_right _ _)

private theorem eventually_norm_weightedFullCurrent_onPlane
    (side : Fin 2 → SpectralSide) (v m E ℏ P : ℝ) [NeZero ℏ] (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let J (q : ℝ × ℝ) i x := (q.1 : ℂ) • bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P x
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ i x, ‖J q i x‖ ≤ L := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l J
  obtain ⟨D, hD⟩ := eventually_bounded_bornDysonDressedFourierCurrent_sub side v m E ℏ P hP hmetal hcut
  obtain ⟨C₀, hC₀⟩ := eventually_uniformly_bounded_fourier_current_and_orientation v m E ℏ P 0 hP hmetal hcut
  obtain ⟨C₁, hC₁⟩ := eventually_uniformly_bounded_fourier_current_and_orientation v m E ℏ P 1 hP hmetal hcut
  let L := 2 * (max 0 D + max 0 (max C₀ C₁))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hw : ∀ᶠ q : ℝ × ℝ in l.curry l, ‖q.1‖ ≤ 1 := by
    have ht := (Filter.tendsto_fst.mono_left Filter.curry_le_prod :
      Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l).mono_right (show l ≤ nhds 0 from inf_le_left)
    have hz : ‖(0 : ℝ)‖ < 1 := by norm_num
    exact (ht.norm.eventually (Iio_mem_nhds hz)).mono (fun _ hq => hq.le)
  refine ⟨L, hL, ?_⟩
  filter_upwards [hD, hC₀, hC₁, hw] with q hq h0 h1 hqW
  intro i x
  apply crossed_rowNorm_le (by positivity : 0 ≤ max 0 D + max 0 (max C₀ C₁))
  intro j k
  let F := bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P x
  let A := bornDysonDiagonalDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P x
  have hdiag : ‖(q.1 : ℂ) * A j k‖ ≤ max 0 (max C₀ C₁) := by
    fin_cases i
    · exact ((h0 x j k).1 (side 0)).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact ((h1 x j k).1 (side 1)).trans ((le_max_right _ _).trans (le_max_right _ _))
  change ‖(q.1 : ℂ) * F j k‖ ≤ _
  rw [show (q.1 : ℂ) * F j k = (q.1 : ℂ) * (F - A) j k + (q.1 : ℂ) * A j k by
    rw [Matrix.sub_apply]; ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ hdiag)
  rw [norm_mul, Complex.norm_real]
  exact (mul_le_mul hqW ((hq i x j k).trans (le_max_right _ _)) (norm_nonneg _) (by positivity))
    |>.trans_eq (one_mul _)

private theorem norm_crossed_kernel_disk_le (d : GaussianCrossedDiagram)
    (G A : (Fin 2 → ℝ) → InternalSpace.PauliMatrix) (J : Fin 2 → (Fin 2 → ℝ) → InternalSpace.PauliMatrix)
    (x : Fin 2 → ℝ) (B L : ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hG : ‖G x‖ ≤ B) (hGn : ‖G (-x)‖ ≤ B) (hAn : ‖A (-x)‖ ≤ B)
    (hJ : ‖J 0 x‖ ≤ L) (hJy : ‖J 1 x‖ ≤ L) (hJyn : ‖J 1 (-x)‖ ≤ L) :
    ‖gaussianCrossedTraceKernel d G A J x‖ ≤ 4 * (L * L) * (B * B) := by
  have h := norm_gaussianCrossedTraceTensor_le d G A J x 0 1
  cases d <;> refine h.trans ?_ <;>
    simp only [Fintype.card_fin, Nat.cast_ofNat, one_mul] <;>
    gcongr <;> norm_num

/-- The actual full-vertex crossed X and Ψ traces on a fixed displacement disk
converge to the traces built from the on-shell weighted currents and the clean,
unweighted, hard-cutoff Green matrices. The per-source `side` keeps the mixed
ordering available; Ψ retains its conjugate trace. The momentum cutoff stays fixed,
and the area and regulator limits are not interchanged. -/
theorem tendsto_integral_disk_weightedBornDysonCrossed_ordered
    (d : GaussianCrossedDiagram) (side : Fin 2 → SpectralSide) (v m E ℏ P R : ℝ) [NeZero ℏ]
    (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
    let J (q : ℝ × ℝ) i x := (q.1 : ℂ) •
      bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P x
    let C s := bornDysonCleanFourierGreen (_hv_ne := ⟨hv⟩) s v m E ℏ P
      ⟨radialShell_metallic hmetal, hcut⟩
    let K := bornDysonOnShellFourierCurrent v m E ℏ hv (NeZero.ne ℏ) hmetal
    IntegrableOn (gaussianCrossedTraceKernel d (C .retarded) (C .advanced) K) (momentumDisk R) ∧
    (∀ᶠ q in l.curry l, IntegrableOn
      (gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q)) (momentumDisk R)) ∧
    Tendsto (fun q : ℝ × ℝ => ∫ x in momentumDisk R,
      gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q) x) (l.curry l)
      (nhds (∫ x in momentumDisk R, gaussianCrossedTraceKernel d (C .retarded) (C .advanced) K x)) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l G J C K
  let μ := (volume : Measure (Fin 2 → ℝ)).restrict (momentumDisk R)
  have hcompact := crossed_isCompact_disk R
  letI : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hcompact.measure_lt_top⟩
  have hG (s : SpectralSide) (x : Fin 2 → ℝ) : Tendsto (fun q => G q s x) (l.curry l) (nhds (C s x)) := by
    apply (tendsto_finiteCutoffBornDysonRealSpaceGreenMatrix_polarPoint2D_ordered
      s v m E ℏ P ‖Complex.measurableEquivPi.symm x‖ (Complex.measurableEquivPi.symm x).arg
      hP hmetal hcut).congr
    intro q
    exact congrArg (G q s) (crossed_cartesian_eq_polar x).symm
  have hJ (i : Fin 2) (x : Fin 2 → ℝ) : Tendsto (fun q => J q i x) (l.curry l) (nhds (K i x)) :=
    tendsto_weightedFullCurrent_onShell side i v m E ℏ P x hP hmetal hcut
  obtain ⟨B, hB, hbG⟩ := eventually_norm_realSpaceGreen_disk v m E ℏ P R hP hR hmetal hcut
  obtain ⟨L, hL, hbJ⟩ := eventually_norm_weightedFullCurrent_onPlane side v m E ℏ P hP hmetal hcut
  let F (q : ℝ × ℝ) := gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q)
  let f := gaussianCrossedTraceKernel d (C .retarded) (C .advanced) K
  have hmC (s : SpectralSide) : Measurable (C s) :=
    measurable_bornDysonCleanFourierGreen s v m E ℏ P (NeZero.ne ℏ) hP hmetal hcut
  have hmK (i : Fin 2) : Measurable (K i) :=
    (continuous_bornDysonOnShellFourierCurrent v m E ℏ hv (NeZero.ne ℏ) hmetal i).measurable
  have ht : Continuous (Matrix.trace : InternalSpace.PauliMatrix → ℂ) := continuous_id.matrix_trace
  have hmf : Measurable f := by
    cases d with
    | x => exact ht.measurable.comp ((((hmK 0).mul ((hmC .retarded).comp measurable_neg)).mul (hmK 1)).mul
        ((hmC .advanced).comp measurable_neg))
    | psi =>
      have h := ht.measurable.comp ((((hmK 0).mul ((hmC .retarded).comp measurable_neg)).mul (hmC .retarded)).mul
        ((hmK 1).comp measurable_neg))
      exact h.add (Complex.continuous_conj.measurable.comp h)
  have hF : ∀ᶠ q in l.curry l, Measurable (F q) ∧
      ∀ᵐ x ∂μ, ‖F q x‖ ≤ 4 * (L * L) * (B * B) := by
    filter_upwards [hbG, hbJ, crossed_eventually_pos] with q hqG hqJ hq
    have hGc (s : SpectralSide) := continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP
    have hJc (i : Fin 2) : Continuous (J q i) := by
      dsimp only [J, bornDysonFullDressedFourierCurrent]
      exact (continuous_finiteCutoffContinuumBornDysonFourierVertex
        (side i) _ v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP).const_smul (q.1 : ℂ)
    refine ⟨(continuous_crossedTrace d (G q) (J q) hGc hJc).measurable, ?_⟩
    filter_upwards [ae_restrict_mem hcompact.measurableSet] with x hx
    have hneg := crossed_neg_mem_disk hx
    exact norm_crossed_kernel_disk_le d (G q .retarded) (G q .advanced) (J q) x B L hB hL
      (hqG .retarded x hx) (hqG .retarded (-x) hneg) (hqG .advanced (-x) hneg)
      (hqJ 0 x) (hqJ 1 x) (hqJ 1 (-x))
  apply tendsto_integral_curry_of_norm_le_const (μ := μ) l l F f hmf _ hF
  apply Eventually.of_forall
  intro x
  cases d with
  | x =>
    exact ht.continuousAt.tendsto.comp ((((hJ 0 x).mul (hG .retarded (-x))).mul (hJ 1 x)).mul (hG .advanced (-x)))
  | psi =>
    have h := ht.continuousAt.tendsto.comp
      ((((hJ 0 x).mul (hG .retarded (-x))).mul (hG .retarded x)).mul (hJ 1 (-x)))
    exact h.add (Complex.continuous_conj.continuousAt.tendsto.comp h)

private theorem eventually_integrableOn_scaledCrossed_disk
    (d : GaussianCrossedDiagram) (side : Fin 2 → SpectralSide) (v m E ℏ P R : ℝ) [NeZero ℏ]
    (hP : 0 ≤ P) (w : ℝ → ℂ) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
    let J (q : ℝ × ℝ) i := bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
    ∀ᶠ q in l.curry l, IntegrableOn (gaussianCrossedTraceKernel d
      (G q .retarded) (G q .advanced) (fun i x => w q.1 • J q i x)) (momentumDisk R) := by
  intro l G J
  filter_upwards [crossed_eventually_pos] with q hq
  have hGc (s : SpectralSide) : Continuous (G q s) :=
    continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP
  have hJc (i : Fin 2) : Continuous (J q i) :=
    continuous_finiteCutoffContinuumBornDysonFourierVertex (side i) _ v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP
  exact (continuous_crossedTrace d (G q) (fun i x => w q.1 • J q i x) hGc
    (fun i => (hJc i).const_smul (w q.1))).continuousOn.integrableOn_compact (crossed_isCompact_disk R)

/-- The same disk limit with the two disorder lines written as an external
factor. In particular `side = ![.advanced, .retarded]` retains the mixed source
order without replacing it by the same-side approximation. -/
theorem tendsto_integral_disk_fullBornDysonCrossed_ordered
    (d : GaussianCrossedDiagram) (side : Fin 2 → SpectralSide) (v m E ℏ P R : ℝ) [NeZero ℏ]
    (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
    let J (q : ℝ × ℝ) i := bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
    let C s := bornDysonCleanFourierGreen (_hv_ne := ⟨hv⟩) s v m E ℏ P
      ⟨radialShell_metallic hmetal, hcut⟩
    let K := bornDysonOnShellFourierCurrent v m E ℏ hv (NeZero.ne ℏ) hmetal
    have _hlim : IntegrableOn (gaussianCrossedTraceKernel d (C .retarded) (C .advanced) K)
        (momentumDisk R) :=
      (tendsto_integral_disk_weightedBornDysonCrossed_ordered d side v m E ℏ P R hP hR hmetal hcut).1
    have _hi : ∀ᶠ q in l.curry l, IntegrableOn
        (gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q)) (momentumDisk R) := by
  intro hv
      simpa only [one_smul] using
        eventually_integrableOn_scaledCrossed_disk d side v m E ℏ P R hP (fun _ => 1)
    Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ) ^ 2 * (∫ x in momentumDisk R,
      gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q) x)) (l.curry l)
      (nhds (∫ x in momentumDisk R, gaussianCrossedTraceKernel d (C .retarded) (C .advanced) K x)) := by
  letI : NeZero v := ⟨hv⟩
  intro l G J C K _hlim _hi
  have hreg : ∀ᶠ q in l.curry l, IntegrableOn (gaussianCrossedTraceKernel d
      (G q .retarded) (G q .advanced) (fun i x => (q.1 : ℂ) • J q i x)) (momentumDisk R) :=
    eventually_integrableOn_scaledCrossed_disk d side v m E ℏ P R hP (fun w => (w : ℂ))
  apply (tendsto_integral_disk_weightedBornDysonCrossed_ordered d side v m E ℏ P R hP hR hmetal hcut).2.2.congr'
  refine (hreg.and _hi).mono ?_
  intro q hq
  have _hw := hq.1
  have _hint := hq.2
  change (∫ x in momentumDisk R, gaussianCrossedTraceKernel d
      (G q .retarded) (G q .advanced) (fun i y => (q.1 : ℂ) • J q i y) x) =
    (q.1 : ℂ) ^ 2 * (∫ x in momentumDisk R,
      gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q) x)
  rw [← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  cases d <;> simp only [gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul,
    smul_eq_mul, map_mul, Complex.conj_ofReal, mul_add] <;> ring

end QuantumTheory.Models.MassiveDirac
