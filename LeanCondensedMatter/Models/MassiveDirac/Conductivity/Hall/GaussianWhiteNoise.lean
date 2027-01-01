import LeanCondensedMatter.Math.Analysis.Fourier.DiskGrid
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.DisplacementGrid
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianCrossedLimit
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CompactOrientation
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianCrossedBenchmark
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossing
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder
import LeanCondensedMatter.Math.Analysis.Calculus.CurriedDominatedConvergence

set_option linter.style.header false

/-!
# Leading anomalous Hall conductivity for scalar Gaussian white noise

The non-crossing Hall tensor and both crossed traces share all four regulators.
The two crossed diagrams already include their two disorder lines and each
Fourier block includes the physical momentum measure.
-/

namespace QuantumTheory.Models.MassiveDirac

open scoped NNReal
noncomputable section
open Set (Ioi Ici)
open Filter QuantumTheory.Transport FiniteCutoffBornDyson
open scoped Topology

private theorem tendsto_surface_hall (e v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hh : 0 < ℏ) (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    Tendsto (fun q : Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      (surfaceTensor e v m E q.2 q.1 ℏ P
        (Set.mem_Ioi.mp q.2.property).ne' (Set.mem_Ioi.mp q.1.property).le P.property).hallComponent 0 1)
      (atBot.curry atBot) (𝓝 (nonCrossingHallConductivity e ℏ m E hh.ne' (hallDenominator_ne_zero hmetal) : ℂ)) := by
  have hv := velocity_ne_zero_of_cutoff hmetal hcut
  letI : NeZero v := ⟨hv⟩
  let l := 𝓝[>] (0 : ℝ)
  have hN := Hall.ZeroBroadeningWeakDisorder.tendsto_hallComponent_nonCrossing
    e v m E ℏ P hv hh hmetal hcut
  refine tendsto_iff_forall_eventually_mem.mpr fun s hs => eventually_curry_iff.mpr ?_
  rw [comap_coe_Ioi_nhdsGT (0 : ℝ)] at hN
  have hboundary := hN.eventually (eventually_mem_nhds_iff.mpr hs)
  have ht : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atBot l :=
    (tendsto_Ioi_atBot (a := (0 : ℝ))).mp tendsto_id
  have hr : Tendsto (fun W => finiteCutoffContinuumBornBoundaryRealRenormalization v m E W ℏ P)
      l (𝓝 0) := by
    have hw : Tendsto (fun W : ℝ => W) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [finiteCutoffContinuumBornBoundaryRealRenormalization, zero_mul] using ((hw.mul_const (fullAngleMomentumMeasurePrefactor ℏ)).mul_const
      (finiteCutoffContinuumBornDenominatorIntegralBoundaryValue .retarded v m E P).re)
  filter_upwards [(hr.comp ht).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      ht.eventually (eventually_finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary_ne_zero_disorder_zero
        v m E ℏ P hv hmetal hcut), hboundary] with W hren hdet hb
  let r : FixedCutoffMetallicBornRegime := ⟨v, m, E, W, ℏ, P, P.property, hh.ne', W.property, hmetal, hcut⟩
  have hη := ((tendsto_surfaceTensor_component 0 1 e r hren hdet).sub
    (tendsto_surfaceTensor_component 1 0 e r hren hdet)).div_const 2
  exact hη.eventually_mem hb


/-- The leading Gaussian white-noise Hall response from the finite-width
Born–ladder tensor and both physical crossed conductivities, in the metallic
regime of [Ado et al., Eq. (4)](https://arxiv.org/pdf/1504.03658#page=1).

The tuple is `(R, P, W, η)`. The outer radius goes to infinity last. Each
finite momentum cutoff encloses the shell eventually, and the weak-disorder
limit is taken at that fixed cutoff after the external width goes to zero.
No fixed-positive-disorder removal of the ultraviolet cutoff is used. -/
theorem tendsto_gaussianWhiteNoiseHall_ordered (e v m E ℏ : ℝ) [NeZero ℏ] (hv : v ≠ 0)
    (hh : 0 < ℏ) (hmetal : |m| < E) :
    Tendsto (fun q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      (surfaceTensor e v m E q.2.2.2 q.2.2.1 ℏ q.2.1
        (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property).hallComponent 0 1 +
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal
        e v m E q.2.2.2 q.2.2.1 ℏ q.2.1 q.1
          (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property)
      (atTop.curry (atTop.curry (atBot.curry atBot)))
      (𝓝 ((-(8 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m ^ 3 / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
  letI : NeZero v := ⟨hv⟩
  let N := (nonCrossingHallConductivity e ℏ m E hh.ne' (hallDenominator_ne_zero hmetal) : ℂ)
  have hn : Tendsto (fun q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      (surfaceTensor e v m E q.2.2.2 q.2.2.1 ℏ q.2.1
        (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property).hallComponent 0 1)
      (atTop.curry (atTop.curry (atBot.curry atBot))) (𝓝 N) := by
    apply (tendsto_const_nhds (x := N)).curry_nhds
    refine Eventually.of_forall fun _ => ?_
    apply (tendsto_const_nhds (x := N)).curry_nhds
    have htop : Tendsto (fun P : ℝ => v ^ 2 * P ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (sq_pos_of_ne_zero hv)
    have hc : Tendsto (Subtype.val : Ici (0 : ℝ) → ℝ) atTop atTop :=
      tendsto_Ici_atTop.mp tendsto_id
    filter_upwards [(htop.comp hc).eventually_gt_atTop (E ^ 2 - m ^ 2)] with P hcut
    exact tendsto_surface_hall e v m E ℏ ⟨P, P.property⟩ hh hmetal hcut
  have hx := tendsto_gaussianCrossedX_ordered e v m E ℏ hv hh hmetal
  have hp := tendsto_gaussianCrossedPsi_ordered e v m E ℏ hv hh hmetal
  have h := hn.add (hx.add hp)
  rw [add_zero, show N + (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
    (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) =
      ((-(8 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m ^ 3 / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) by
      unfold N
      rw [← Complex.ofReal_add]
      have hE := (abs_nonneg m).trans_lt hmetal
      exact congrArg Complex.ofReal
        (nonCrossing_add_crossed_eq_whiteNoiseHallBenchmark e ℏ m E hh.ne' (by positivity))] at h
  simpa only [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal_eq_x_add_psi]
    using h


open DiskGrid MeasureTheory PolarRadialKernels

private theorem integrableOn_fullCrossed (d : GaussianCrossedDiagram) (v m E ℏ : ℝ) [NeZero ℏ]
    (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
    IntegrableOn (gaussianCrossedTraceKernel d
      (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .retarded v m E q.2.2.2 q.2.2.1 ℏ q.2.1)
      (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix .advanced v m E q.2.2.2 q.2.2.1 ℏ q.2.1)
      (fun i => bornDysonFullDressedFourierCurrent (if i = 0 then .advanced else .retarded)
        i v m E q.2.2.2 q.2.2.1 ℏ q.2.1)) (momentumDisk q.1) := by
  let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2.2.2 q.2.2.1 ℏ q.2.1
  let J i := bornDysonFullDressedFourierCurrent (if i = 0 then .advanced else .retarded)
    i v m E q.2.2.2 q.2.2.1 ℏ q.2.1
  have hη := (Set.mem_Ioi.mp q.2.2.2.property).ne'
  have hW := (Set.mem_Ioi.mp q.2.2.1.property).le
  exact integrableOn_momentumDisk (continuous_crossedTrace d G J
    (fun s => continuous_bornDysonRealSpaceGreen s v m E _ _ ℏ _ hη hW q.2.1.property)
    (fun i => continuous_finiteCutoffContinuumBornDysonFourierVertex
      (if i = 0 then .advanced else .retarded) _ v m E _ _ ℏ _ hη hW q.2.1.property)) _

/-- The physical mixed orientation with the full in-plane ladder has the
same leading conductivity as the diagonal-current expression, separately for
X and Ψ. Both error bounds are used on each fixed disk, before either cutoff
is removed. -/
theorem tendsto_fullCrossed_sub_gaussianCrossed_ordered (d : GaussianCrossedDiagram)
    (e v m E ℏ : ℝ) [NeZero ℏ] (hv : v ≠ 0) (_hh : 0 < ℏ) (hmetal : |m| < E) :
    let G (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) s :=
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2.2.2 q.2.2.1 ℏ q.2.1
    let J (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) (i : Fin 2) :=
      bornDysonFullDressedFourierCurrent (if i = 0 then .advanced else .retarded)
        i v m E q.2.2.2 q.2.2.1 ℏ q.2.1
    Tendsto (fun q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      ((bastinStredaTraceConductivityPrefactor ℏ * (e * v) ^ 2 : ℝ) : ℂ) *
        ((q.2.2.1.val : ℂ) ^ 2 * ∫ x in momentumDisk q.1,
          gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q) x) -
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        d e v m E q.2.2.2 q.2.2.1 ℏ q.2.1 q.1
          (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property)
      (atTop.curry (atTop.curry (atBot.curry atBot))) (𝓝 0) := by
  letI : NeZero v := ⟨hv⟩
  intro G J
  have hfull (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
      IntegrableOn (fun x => gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q) x)
        (momentumDisk q.1) := integrableOn_fullCrossed d v m E ℏ q
  let side (i : Fin 2) : SpectralSide := if i = 0 then .advanced else .retarded
  let c := ((bastinStredaTraceConductivityPrefactor ℏ * (e * v) ^ 2 : ℝ) : ℂ)
  apply (tendsto_const_nhds (x := (0 : ℂ))).curry_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  apply (tendsto_const_nhds (x := (0 : ℂ))).curry_nhds
  have htop : Tendsto (fun P : ℝ => v ^ 2 * P ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).const_mul_atTop (sq_pos_of_ne_zero hv)
  have hc : Tendsto (Subtype.val : Ici (0 : ℝ) → ℝ) atTop atTop :=
    tendsto_Ici_atTop.mp tendsto_id
  filter_upwards [(htop.comp hc).eventually_gt_atTop (E ^ 2 - m ^ 2)] with P hcut
  have hP : 0 ≤ P.val := P.property
  have hDressing (q : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
    continuous_weightedCrossedDressingError d side v m E q.2 q.1 ℏ P
      (Set.mem_Ioi.mp q.2.property).ne' (Set.mem_Ioi.mp q.1.property).le hP
  have hOrientation (q : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
    continuous_weightedCrossedOrientationError d v m E q.2 q.1 ℏ P
      (Set.mem_Ioi.mp q.2.property).ne' (Set.mem_Ioi.mp q.1.property).le hP
  have _hrD (q : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
    intervalIntegrable_polar_radius (hDressing q) R
  have _hrO (q : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
    intervalIntegrable_polar_radius (hOrientation q) R
  have hd := tendsto_integral_polar_of_tendstoUniformly_zero (l := atBot.curry atBot)
    (f := fun q : Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      weightedCrossedDressingError d side v m E q.2 q.1 ℏ P) hR
    (Metric.tendstoUniformly_iff.mpr fun ε hε => tendsto_positive_regulators.eventually
      (Metric.tendstoUniformly_iff.mp (tendstoUniformly_weightedCrossedDressingError
        d side v m E ℏ ⟨P, hP⟩ hmetal hcut) ε hε)) (Eventually.of_forall hDressing)
  have ho := tendsto_integral_polar_of_tendstoUniformly_zero (l := atBot.curry atBot)
    (f := fun q : Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      weightedCrossedOrientationError d v m E q.2 q.1 ℏ P) hR
    (Metric.tendstoUniformly_iff.mpr fun ε hε => tendsto_positive_regulators.eventually
      (Metric.tendstoUniformly_iff.mp (tendstoUniformly_weightedCrossedOrientationError
        d v m E ℏ ⟨P, hP⟩ hmetal hcut) ε hε)) (Eventually.of_forall hOrientation)
  have h := (hd.add ho).const_mul c
  rw [add_zero, mul_zero] at h
  apply h.congr
  intro q
  have hq : 0 < q.1.val ∧ 0 < q.2.val := ⟨q.1.property, q.2.property⟩
  let z := (R, P, q)
  let K (i : Fin 2) := bornDysonDiagonalDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  let A := gaussianCrossedTraceKernel d (G z .retarded) (G z .advanced) (J z)
  let B := gaussianCrossedTraceKernel d (G z .retarded) (G z .advanced) K
  let C := finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m E q.2 q.1 ℏ P
  have hG (s : SpectralSide) : Continuous (G z s) :=
    continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP
  have hA : Continuous A := continuous_crossedTrace d (G z) (J z) hG (fun i =>
    continuous_finiteCutoffContinuumBornDysonFourierVertex (side i) _ v m E q.2 q.1 ℏ P
      hq.2.ne' hq.1.le hP)
  have hB : Continuous B := continuous_crossedTrace d (G z) K hG (fun i =>
    continuous_finiteCutoffContinuumBornDysonFourierVertex (side i) _ v m E q.2 q.1 ℏ P
      hq.2.ne' hq.1.le hP)
  have hC : Continuous C := continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    d v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP
  have eqD : weightedCrossedDressingError d side v m E q.2 q.1 ℏ P =
      fun x => (q.1.val : ℂ)^2 * (A x - B x) := rfl
  have eqO : weightedCrossedOrientationError d v m E q.2 q.1 ℏ P =
      fun x => (q.1.val : ℂ)^2 * (B x - C x) := by
    have hk : ![bornDysonDiagonalDressedFourierCurrent .advanced 0 v m E q.2 q.1 ℏ P,
        bornDysonDiagonalDressedFourierCurrent .retarded 1 v m E q.2 q.1 ℏ P] = K := by
      funext i
      fin_cases i <;> rfl
    unfold weightedCrossedOrientationError
    change (fun x => (q.1.val : ℂ)^2 * (gaussianCrossedTraceKernel d (G z .retarded) (G z .advanced)
      ![bornDysonDiagonalDressedFourierCurrent .advanced 0 v m E q.2 q.1 ℏ P,
        bornDysonDiagonalDressedFourierCurrent .retarded 1 v m E q.2 q.1 ℏ P] x - C x)) = _
    rw [hk]
  have hD : Continuous (weightedCrossedDressingError d side v m E q.2 q.1 ℏ P) := by
    rw [eqD]
    exact (hA.sub hB).const_mul _
  have hO : Continuous (weightedCrossedOrientationError d v m E q.2 q.1 ℏ P) := by
    rw [eqO]
    exact (hB.sub hC).const_mul _
  have _haC := intervalIntegrable_polar_angle hC
  have _hrC := intervalIntegrable_polar_radius hC R
  have ha : IntegrableOn A (momentumDisk R) := hfull z
  have hb := hB.continuousOn.integrableOn_compact (μ := volume) (isCompact_momentumDisk R)
  have hc := hC.continuousOn.integrableOn_compact (μ := volume) (isCompact_momentumDisk R)
  have _hab := ha.sub hb
  have _hbc := hb.sub hc
  have _hd := hD.continuousOn.integrableOn_compact (μ := volume) (isCompact_momentumDisk R)
  have _ho := hO.continuousOn.integrableOn_compact (μ := volume) (isCompact_momentumDisk R)
  have _hw := (ha.sub hb).const_mul ((q.1.val : ℂ) ^ 2)
  have _hu := (hb.sub hc).const_mul ((q.1.val : ℂ) ^ 2)
  rw [← integral_momentumDisk_eq_polar R hR _ hD, ← integral_momentumDisk_eq_polar R hR _ hO,
    eqD, eqO, integral_const_mul, integral_const_mul,
    integral_sub ha hb, integral_sub hb hc,
    integral_momentumDisk_eq_polar R hR C hC]
  change c * _ = c * ((q.1.val : ℂ) ^ 2 * ∫ x in momentumDisk R, A x) -
    c * (((q.1.val ^ 2 : ℝ) : ℂ) * ∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * C (polarPoint2D ρ θ))
  rw [Complex.ofReal_pow]
  ring

/-- The same white-noise response with the full local ladder on both crossed
current legs. The x current has the A–R orientation and y has R–A. The disk
integral carries the physical displacement measure and exactly two scalar
disorder correlators. -/
theorem tendsto_fullGaussianWhiteNoiseHall_ordered (e v m E ℏ : ℝ) [NeZero ℏ] (hv : v ≠ 0)
    (hh : 0 < ℏ) (hmetal : |m| < E) :
    let G (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) s :=
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2.2.2 q.2.2.1 ℏ q.2.1
    let J (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) (i : Fin 2) :=
      bornDysonFullDressedFourierCurrent (if i = 0 then .advanced else .retarded)
        i v m E q.2.2.2 q.2.2.1 ℏ q.2.1
    let T (d : GaussianCrossedDiagram) (q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ)) :=
      ((bastinStredaTraceConductivityPrefactor ℏ * (e * v) ^ 2 : ℝ) : ℂ) *
        ((q.2.2.1.val : ℂ) ^ 2 * ∫ x in momentumDisk q.1,
          gaussianCrossedTraceKernel d (G q .retarded) (G q .advanced) (J q) x)
    Tendsto (fun q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      (surfaceTensor e v m E q.2.2.2 q.2.2.1 ℏ q.2.1
        (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property).hallComponent 0 1 + T .x q + T .psi q)
      (atTop.curry (atTop.curry (atBot.curry atBot)))
      (𝓝 ((-(8 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m ^ 3 / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
  letI : NeZero v := ⟨hv⟩
  intro G J T
  have hd (d : GaussianCrossedDiagram) := tendsto_fullCrossed_sub_gaussianCrossed_ordered
    d e v m E ℏ hv hh hmetal
  have h := (tendsto_gaussianWhiteNoiseHall_ordered e v m E ℏ hv hh hmetal).add
    ((hd .x).add (hd .psi))
  rw [add_zero, add_zero] at h
  apply h.congr
  intro q
  dsimp only [T, J, G]
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal_eq_x_add_psi]
  ring

end
end QuantumTheory.Models.MassiveDirac
