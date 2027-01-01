import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CurrentInPlaneResolvent
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.DisplacementGrid
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundaryWeakDisorder

set_option linter.style.header false

/-!
# Orientation and dressing errors in the bounded-displacement crossed integral

The source in the mixed trace is R–vertex–A instead of A–vertex–R.
Its *unweighted* difference is bounded, not necessarily zero. Distribute the two
white-noise weights as one on the measured current and one square root on each
single Green function. This gives a uniformly small integrand and hence a
vanishing error on any fixed displacement disk. The same local bound controls the
replacement of both full ladder vertices by their diagonal parts. Neither cutoff is removed here.
-/

namespace QuantumTheory.Models.MassiveDirac

open scoped NNReal

noncomputable section

open Filter MeasureTheory PolarRadialKernels QuantumTheory.Transport
open scoped Interval Matrix.Norms.Operator

private theorem entry_mul_bound (A B : InternalSpace.PauliMatrix) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ 2 * a * b := by
  have ht (k : Fin 2) : ‖A i k * B k j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (by linarith only [ht 0, ht 1])

private theorem trace_four_bound (A B C D : InternalSpace.PauliMatrix) {a b c d : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b)
    (hc : ∀ i j, ‖C i j‖ ≤ c) (hd : ∀ i j, ‖D i j‖ ≤ d) :
    ‖Matrix.trace (A * B * C * D)‖ ≤ 16 * a * b * c * d := by
  have h := entry_mul_bound _ _ (entry_mul_bound _ _ (entry_mul_bound _ _ ha hb) hc) hd
  rw [Matrix.trace, Fin.sum_univ_two]
  change ‖(A * B * C * D) 0 0 + (A * B * C * D) 1 1‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith only [h 0 0, h 1 1])

private theorem norm_crossed_le_of_entries {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A X Y : R → InternalSpace.PauliMatrix) (r : R) (a b t : ℝ)
    (hx : ∀ r i j, ‖X r i j‖ ≤ a) (hy : ∀ r i j, ‖Y r i j‖ ≤ b)
    (hg : ∀ r i j, ‖G r i j‖ ≤ t) (ha : ∀ r i j, ‖A r i j‖ ≤ t) :
    ‖gaussianCrossedTraceKernel d G A ![X,Y] r‖ ≤ 32 * a * b * t^2 := by
  cases d with
  | x =>
    have h := trace_four_bound (X r) (G (-r)) (Y r) (A (-r)) (hx r) (hg (-r)) (hy r) (ha (-r))
    change ‖Matrix.trace (X r * G (-r) * Y r * A (-r))‖ ≤ _
    have hnon : 0 ≤ 16 * a * t * b * t := (norm_nonneg _).trans h
    exact h.trans (by linarith only [hnon])
  | psi =>
    have h := trace_four_bound (X r) (G (-r)) (G r) (Y (-r)) (hx r) (hg (-r)) (hg r) (hy (-r))
    let z := Matrix.trace (X r * G (-r) * G r * Y (-r))
    change ‖z + (starRingEnd ℂ) z‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [Complex.norm_conj]
    exact (add_le_add h h).trans_eq (by ring)

private theorem norm_weighted_crossed_sub_le {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A X Y Z : R → InternalSpace.PauliMatrix) (r : R) (W : ℝ) (hW : 0 ≤ W) (a b t : ℝ)
    (hx : ∀ r i j, ‖(W : ℂ) * X r i j‖ ≤ a) (hy : ∀ r i j, ‖Y r i j - Z r i j‖ ≤ b)
    (hg : ∀ r i j, ‖((√W : ℝ) : ℂ) * G r i j‖ ≤ t)
    (ha : ∀ r i j, ‖((√W : ℝ) : ℂ) * A r i j‖ ≤ t) :
    ‖(W : ℂ)^2 * (gaussianCrossedTraceKernel d G A ![X,Y] r -
      gaussianCrossedTraceKernel d G A ![X,Z] r)‖ ≤ 32 * a * b * t^2 := by
  rw [gaussianCrossedTraceKernel_weighted_sub d G A X Y X Z r W hW]
  have h := norm_crossed_le_of_entries d
    (fun x => ((√W : ℝ) : ℂ) • G x) (fun x => ((√W : ℝ) : ℂ) • A x)
    (fun x => (W : ℂ) • X x) (fun x => Y x - Z x) r a b t hx hy hg ha
  cases d <;> simpa [gaussianCrossedTraceKernel, gaussianCrossedTraceTensor, gaussianCrossedTraceWord] using h

/-- The impurity-weighted error from replacing the mixed source orientation by the
same AR orientation in either diagonal-dressed crossed trace. -/
def weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E η W ℏ P : ℝ) [NeZero ℏ] (r : Fin 2 → ℝ) : ℂ :=
  let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W ℏ P
  let F := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W ℏ P
  let J s i := finiteCutoffContinuumBornDysonFourierVertex s
    (F • InternalSpace.inPlanePauli i) v m E η W ℏ P
  (W : ℂ)^2 * (gaussianCrossedTraceKernel d (G .retarded) (G .advanced)
    ![J .advanced 0, J .retarded 1] r -
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m E η W ℏ P r)

/-- Both trace orientations are continuous in displacement on the regulated domain. -/
theorem continuous_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E η W ℏ P : ℝ) [NeZero ℏ] (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    Continuous (weightedCrossedOrientationError d v m E η W ℏ P) := by
  let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W ℏ P
  let F := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W ℏ P
  let J s i := finiteCutoffContinuumBornDysonFourierVertex s
    (F • InternalSpace.inPlanePauli i) v m E η W ℏ P
  have hG (s : SpectralSide) : Continuous (G s) :=
    continuous_bornDysonRealSpaceGreen s v m E η W ℏ P hη hW hP
  have hJ (s : SpectralSide) (i : Fin 2) : Continuous (J s i) :=
    continuous_finiteCutoffContinuumBornDysonFourierVertex s _ v m E η W ℏ P hη hW hP
  have hC := continuous_crossedTrace d G ![J .advanced 0, J .retarded 1] hG
    (by
      intro i
      fin_cases i
      · exact hJ .advanced 0
      · exact hJ .retarded 1)
  exact (hC.sub (continuous_finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel
    d v m E η W ℏ P hη hW hP)).const_mul _

/-- The error of the complete trace, weights and conjugate Ψ word included, tends
uniformly to zero at fixed momentum cutoff. Uniformity alone does not imply an
all-space integrated limit. -/
theorem tendstoUniformly_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    TendstoUniformly (fun q : ℝ × ℝ => weightedCrossedOrientationError d v m E q.2 q.1 ℏ P)
      (fun _ => 0) (l.curry l) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P
  let J (q : ℝ × ℝ) s i := finiteCutoffContinuumBornDysonFourierVertex s
    (F q • InternalSpace.inPlanePauli i) v m E q.2 q.1 ℏ P
  obtain ⟨a, hxa⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E ℏ P 0 hmetal hcut
  obtain ⟨b, hyb⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E ℏ P 1 hmetal hcut
  have hx : ∀ᶠ q in l.curry l, ∀ r i j, ‖(q.1 : ℂ) * J q .advanced 0 r i j‖ ≤ a := by
    filter_upwards [hxa] with q h r i j
    exact (h r i j).1 .advanced
  have hy : ∀ᶠ q in l.curry l, ∀ r i j, ‖J q .retarded 1 r i j - J q .advanced 1 r i j‖ ≤ b := by
    filter_upwards [hyb] with q h r i j
    exact (h r i j).2
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 ≤ q.1 :=
    (Filter.tendsto_fst.mono_left Filter.curry_le_prod : Tendsto Prod.fst (l.curry l) l).eventually
      (Filter.Eventually.mono (self_mem_nhdsWithin : ∀ᶠ t : ℝ in l, t ∈ Set.Ioi 0)
        (fun _ h => le_of_lt h))
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have ht : Tendsto (fun t : ℝ => 32 * a * b * t^2) l (nhds 0) := by
    simpa using ((continuous_id.pow 2).const_mul (32 * a * b)).continuousAt.tendsto.mono_left
      (show l ≤ nhds (0 : ℝ) from inf_le_left)
  obtain ⟨t, htε, htpos⟩ := ((ht.eventually (Iio_mem_nhds hε)).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in l, t ∈ Set.Ioi 0)).exists
  have small (s : SpectralSide) : ∀ᶠ q in l.curry l, ∀ i j r, 0 ≤ q.1 →
      ‖((√q.1 : ℝ) : ℂ) * G q s r i j‖ ≤ t := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hg := tendstoUniformly_sqrtDisorder_fourierGreen_ordered v m E ℏ P s i j hmetal hcut
    refine (Metric.tendstoUniformly_iff.mp hg t htpos).mp (hpos.mono ?_)
    intro q hq h r _
    exact le_of_lt (by simpa only [dist_comm (0 : ℂ), dist_zero_right, G,
      finiteCutoffContinuumBornDysonRealSpaceGreenMatrix] using h r)
  filter_upwards [hx, hy, hpos, small .retarded, small .advanced] with q hX hY hW hG hA
  intro r
  rw [dist_comm, dist_zero_right]
  apply lt_of_le_of_lt _ htε
  have eqJ : (fun i => J q .advanced i) = ![J q .advanced 0,J q .advanced 1] := by
    funext i; fin_cases i <;> rfl
  change ‖(q.1 : ℂ)^2 * (_ - gaussianCrossedTraceKernel d _ _ (fun i => J q .advanced i) r)‖ ≤ _
  rw [eqJ]
  exact norm_weighted_crossed_sub_le d (G q .retarded) (G q .advanced)
    (J q .advanced 0) (J q .retarded 1) (J q .advanced 1) r q.1 hW a b t hX hY
    (fun x i j => hG i j x hW) (fun x i j => hA i j x hW)

/-- A continuous displacement integrand is integrable on each angular slice,
including the polar Jacobian. -/
theorem intervalIntegrable_polar_angle {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (ρ : ℝ) :
    IntervalIntegrable (fun θ => (ρ : ℂ) * f (polarPoint2D ρ θ)) volume 0 (2 * Real.pi) :=
  ((hf.comp (continuous_polarPoint2D (continuous_const (y := ρ)) continuous_id)).const_mul
    (ρ : ℂ)).intervalIntegrable _ _

/-- The angular integral of a continuous displacement integrand is integrable
over each finite radius interval. -/
theorem intervalIntegrable_polar_radius {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (R : ℝ) :
    IntervalIntegrable (fun ρ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * f (polarPoint2D ρ θ)) volume 0 R := by
  apply Continuous.intervalIntegrable
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (Complex.continuous_ofReal.comp continuous_fst).mul
    (hf.comp (continuous_polarPoint2D continuous_fst continuous_snd))

private theorem disk_le (f : (Fin 2 → ℝ) → ℂ) (R c : ℝ) (hR : 0 ≤ R)
    (hf : Continuous f) (h : ∀ r, ‖f r‖ ≤ c) :
    ‖∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi, (ρ : ℂ) * f (polarPoint2D ρ θ)‖ ≤
      R * (2 * Real.pi) * R * c := by
  have _hi := intervalIntegrable_polar_radius hf R
  have _ha := intervalIntegrable_polar_angle hf
  have hc : 0 ≤ c := (norm_nonneg _).trans (h 0)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := R * c * (2 * Real.pi)) ?_).trans_eq
  · rw [sub_zero, abs_of_nonneg hR]; ring
  intro ρ hρ
  rw [Set.uIoc_of_le hR] at hρ
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := R * c) ?_).trans_eq
  · rw [sub_zero, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  intro θ _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ.1.le]
  exact mul_le_mul hρ.2 (h _) (norm_nonneg _) hR

/-- Uniform convergence to zero controls the polar integral on every fixed disk
once the integrands are eventually continuous. -/
theorem tendsto_integral_polar_of_tendstoUniformly_zero {Q : Type*} {l : Filter Q}
    {f : Q → (Fin 2 → ℝ) → ℂ} {R : ℝ} (hR : 0 ≤ R)
    (hu : TendstoUniformly f (fun _ => 0) l) (hf : ∀ᶠ q in l, Continuous (f q)) :
    Tendsto (fun q => ∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * f q (polarPoint2D ρ θ)) l (nhds 0) := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have _hc : R * (2 * Real.pi) * R + 1 ≠ 0 := by positivity
  let c := ε / (R * (2 * Real.pi) * R + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  refine (hf.and (Metric.tendstoUniformly_iff.mp hu c hc)).mono ?_
  intro q h
  have hfq := h.1
  have hq := h.2
  have _hi := intervalIntegrable_polar_radius hfq R
  have _ha := intervalIntegrable_polar_angle hfq
  apply hsub
  rw [Metric.mem_ball, dist_zero_right]
  apply lt_of_le_of_lt (disk_le _ R c hR hfq (fun r => le_of_lt (by simpa [dist_comm (0 : ℂ)] using hq r))) _
  have he : (R * (2 * Real.pi) * R + 1) * c = ε := by
    dsimp [c]; field_simp
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_right (lt_add_one _) hc) he

/-- On each *fixed* physical displacement disk the integrated X/Ψ orientation error
vanishes after the ordered regulator limits. No estimate uniform in disk radius, no
ultraviolet cutoff removal, and no weak-disorder value of the surviving term is asserted. -/
theorem tendsto_integral_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E ℏ : ℝ) (P : ℝ≥0) (R : ℝ) [NeZero ℏ] (hR : 0 ≤ R)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => ∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * weightedCrossedOrientationError d v m E q.2 q.1 ℏ P (polarPoint2D ρ θ))
      (l.curry l) (nhds 0) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  have hc (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    continuous_weightedCrossedOrientationError d v m E q.2 q.1 ℏ P hη.ne' hW.le P.property
  have _ha (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    intervalIntegrable_polar_angle (hc q hW hη)
  have _hr (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    intervalIntegrable_polar_radius (hc q hW hη) R
  have hu := tendstoUniformly_weightedCrossedOrientationError d v m E ℏ P hmetal hcut
  refine tendsto_integral_polar_of_tendstoUniformly_zero hR hu ?_
  have hpos : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  filter_upwards [(hpos.prod_mk hpos).filter_mono curry_le_prod] with q hq
  exact hc q hq.1 hq.2

private def inPlaneLadderPauliSource (S : Fin 2 → ℂ) (i : Fin 2) : InternalSpace.PauliMatrix :=
  ((Matrix.planarRotationBlock S).transpose i 0) • InternalSpace.inPlanePauli 0 +
    ((Matrix.planarRotationBlock S).transpose i 1) • InternalSpace.inPlanePauli 1

/-- Fourier sandwich of the full two-component source-indexed RA ladder vertex.
The chosen spectral side orders the two sandwich propagators; it does not change
the rung from which the local vertex is obtained. -/
def bornDysonFullDressedFourierCurrent (s : SpectralSide) (i : Fin 2)
    (v m E η W ℏ P : ℝ) [NeZero ℏ] : (Fin 2 → ℝ) → InternalSpace.PauliMatrix :=
  finiteCutoffContinuumBornDysonFourierVertex s
    (inPlaneLadderPauliSource (finiteCutoffContinuumBornDysonLadderSolvedVector v m E η W ℏ P) i)
    v m E η W ℏ P

/-- Fourier sandwich with only the diagonal ladder factor, in the same side convention. -/
def bornDysonDiagonalDressedFourierCurrent (s : SpectralSide) (i : Fin 2)
    (v m E η W ℏ P : ℝ) [NeZero ℏ] : (Fin 2 → ℝ) → InternalSpace.PauliMatrix :=
  finiteCutoffContinuumBornDysonFourierVertex s
    (finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W ℏ P •
      InternalSpace.inPlanePauli i) v m E η W ℏ P

/-- Change both full two-component local ladder vertices to their diagonal
approximations while keeping the same ordering on each Fourier current leg. The
choice of spectral side per source permits either the mixed or same-AR pair. -/
def weightedCrossedDressingError (d : GaussianCrossedDiagram) (side : Fin 2 → SpectralSide)
    (v m E η W ℏ P : ℝ) [NeZero ℏ] (r : Fin 2 → ℝ) : ℂ :=
  let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W ℏ P
  (W : ℂ)^2 * (gaussianCrossedTraceKernel d (G .retarded) (G .advanced)
    (fun i => bornDysonFullDressedFourierCurrent (side i) i v m E η W ℏ P) r -
    gaussianCrossedTraceKernel d (G .retarded) (G .advanced)
      (fun i => bornDysonDiagonalDressedFourierCurrent (side i) i v m E η W ℏ P) r)

/-- The full and diagonal ladder traces vary continuously with displacement
at nonzero regulator and nonnegative disorder and cutoff. -/
theorem continuous_weightedCrossedDressingError (d : GaussianCrossedDiagram) (side : Fin 2 → SpectralSide)
    (v m E η W ℏ P : ℝ) [NeZero ℏ] (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P) :
    Continuous (weightedCrossedDressingError d side v m E η W ℏ P) := by
  let U s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W ℏ P
  let D i := bornDysonDiagonalDressedFourierCurrent (side i) i v m E η W ℏ P
  let F i := bornDysonFullDressedFourierCurrent (side i) i v m E η W ℏ P
  have hG (s : SpectralSide) : Continuous (U s) :=
    continuous_bornDysonRealSpaceGreen s v m E η W ℏ P hη hW hP
  have hF (i : Fin 2) : Continuous (F i) :=
    continuous_finiteCutoffContinuumBornDysonFourierVertex (side i) _ v m E η W ℏ P hη hW hP
  have hJ (i : Fin 2) : Continuous (D i) :=
    continuous_finiteCutoffContinuumBornDysonFourierVertex (side i) _ v m E η W ℏ P hη hW hP
  exact ((continuous_crossedTrace d U F hG hF).sub (continuous_crossedTrace d U D hG hJ)).const_mul _

private theorem pauliSource_sub_eq_weighted
    (S : Fin 2 → ℂ) (F w : ℂ) (hw : w ≠ 0) (i : Fin 2) :
    inPlaneLadderPauliSource S i - F • InternalSpace.inPlanePauli i =
      w • inPlaneLadderPauliSource ((![((S 0 - F) / w), (S 1 / w)] : Fin 2 → ℂ)) i := by
  have hx : w * ((S 0 - F) / w) = S 0 - F := by field_simp
  have hy : w * (S 1 / w) = S 1 := by field_simp
  have hn : w * (-(S 1 / w)) = -(S 1) := by rw [mul_neg, hy]
  fin_cases i
  · change (S 0 • InternalSpace.inPlanePauli 0 + S 1 • InternalSpace.inPlanePauli 1) -
      F • InternalSpace.inPlanePauli 0 = w •
      (((S 0 - F) / w) • InternalSpace.inPlanePauli 0 + (S 1 / w) • InternalSpace.inPlanePauli 1)
    rw [add_sub_right_comm, ← sub_smul, smul_add, smul_smul, smul_smul, hx, hy]
  · change (-(S 1) • InternalSpace.inPlanePauli 0 + S 0 • InternalSpace.inPlanePauli 1) -
      F • InternalSpace.inPlanePauli 1 = w •
      (-(S 1 / w) • InternalSpace.inPlanePauli 0 + ((S 0 - F) / w) • InternalSpace.inPlanePauli 1)
    rw [add_sub_assoc, ← sub_smul, smul_add, smul_smul, smul_smul, hx, hn]

private theorem norm_inPlaneLadderPauliSource_le (x y : ℂ) (i : Fin 2) :
    ‖inPlaneLadderPauliSource ((![x, y] : Fin 2 → ℂ)) i‖ ≤
      (‖x‖ + ‖y‖) * (‖InternalSpace.inPlanePauli 0‖ + ‖InternalSpace.inPlanePauli 1‖) := by
  fin_cases i
  · change ‖x • InternalSpace.inPlanePauli 0 + y • InternalSpace.inPlanePauli 1‖ ≤ _
    apply (norm_add_le _ _).trans
    simp only [norm_smul]
    nlinarith only [mul_nonneg (norm_nonneg x) (norm_nonneg (InternalSpace.inPlanePauli 1)),
      mul_nonneg (norm_nonneg y) (norm_nonneg (InternalSpace.inPlanePauli 0))]
  · change ‖(-y) • InternalSpace.inPlanePauli 0 + x • InternalSpace.inPlanePauli 1‖ ≤ _
    apply (norm_add_le _ _).trans
    simp only [norm_smul, norm_neg]
    nlinarith only [mul_nonneg (norm_nonneg x) (norm_nonneg (InternalSpace.inPlanePauli 0)),
      mul_nonneg (norm_nonneg y) (norm_nonneg (InternalSpace.inPlanePauli 1))]

/-- The unweighted difference of the full and diagonal Fourier current sandwiches is
eventually bounded uniformly in displacement. The local dressing correction is O(W)
and cancels the O(1/W) bound for the two-propagator Fourier map. -/
theorem eventually_bounded_bornDysonDressedFourierCurrent_sub
    (side : Fin 2 → SpectralSide) (v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∃ b : ℝ, ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ i r j k,
      ‖bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P r j k -
        bornDysonDiagonalDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P r j k‖ ≤ b := by
  have hv : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcut
  letI : NeZero v := ⟨hv⟩
  intro l
  let S (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonLadderSolvedVector v m E q.2 q.1 ℏ P
  let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P
  let J (q : ℝ × ℝ) i V := finiteCutoffContinuumBornDysonFourierVertex (side i) V v m E q.2 q.1 ℏ P
  let D (q : ℝ × ℝ) i := bornDysonDiagonalDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  let U (q : ℝ × ℝ) i := bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l :=
    Filter.tendsto_fst.mono_left Filter.curry_le_prod
  have hw0 : Tendsto (fun q : ℝ × ℝ => (q.1 : ℂ)) (l.curry l) (nhds 0) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp (hw.mono_right inf_le_left)
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  have _ha := weakDisorderTargetOneMinusRung_ne_zero m E hmetal
  obtain ⟨hx, hy⟩ := tendsto_bornDysonDressedCurrent_diagonalCorrection_ordered v m E ℏ P hmetal hcut
  have hx0 := hx.mul hw0
  rw [mul_zero] at hx0
  let pM : ℝ := ‖InternalSpace.inPlanePauli 0‖ + ‖InternalSpace.inPlanePauli 1‖
  -- Work on positive disorder throughout the bound. Its image belongs to the
  -- original filter, so pushing the restricted filter forward recovers it.
  have hi : Tendsto (Subtype.val : {q : ℝ × ℝ // 0 < q.1} → ℝ × ℝ)
      (comap Subtype.val (l.curry l)) (l.curry l) := tendsto_comap
  have hrange : Set.range (Subtype.val : {q : ℝ × ℝ // 0 < q.1} → ℝ × ℝ) ∈ l.curry l := by
    change ∀ᶠ q in l.curry l, q ∈ Set.range (Subtype.val : {p : ℝ × ℝ // 0 < p.1} → ℝ × ℝ)
    exact hpos.mono fun q hp => ⟨⟨q, hp.1⟩, rfl⟩
  obtain ⟨B, hB⟩ := (((hx0.norm.add hy.norm).mul
    (tendsto_const_nhds (x := pM))).comp hi).isBoundedUnder_le
  obtain ⟨C, hC⟩ := eventually_norm_disorder_mul_fourierVertex_le v m E ℏ P hmetal hcut
  let b := max 0 C * max 0 B
  refine ⟨b, ?_⟩
  rw [← map_comap_of_mem hrange, eventually_map]
  filter_upwards [hi.eventually hpos, hB, hi.eventually hC] with z hp hqb hqc
  let q : ℝ × ℝ := z.val
  intro i r j k
  have hwne : (q.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.1.ne'
  let x := (S q 0 - F q) / (q.1 : ℂ)
  let y := S q 1 / (q.1 : ℂ)
  change (‖(S q 0 - F q) / (q.1 : ℂ) ^ 2 * (q.1 : ℂ)‖ + ‖y‖) * pM ≤ B at hqb
  rw [show (S q 0 - F q) / (q.1 : ℂ) ^ 2 * (q.1 : ℂ) = x by
    unfold x
    field_simp [hwne] ] at hqb
  let A := inPlaneLadderPauliSource ((![x, y] : Fin 2 → ℂ)) i
  have h := pauliSource_sub_eq_weighted (S q) (F q) (q.1 : ℂ) hwne i
  have he : U q i r j k - D q i r j k = (q.1 : ℂ) * J q i A r j k := by
    change (U q i r - D q i r) j k = _
    rw [show U q i r - D q i r = J q i (inPlaneLadderPauliSource (S q) i -
        F q • InternalSpace.inPlanePauli i) r from
      (finiteCutoffContinuumBornDysonFourierVertex_sub (side i) _ _ v m E q.2 q.1 ℏ P r
        hp.2.ne' hp.1.le P.property).symm, show _ = (q.1 : ℂ) • A from h]
    exact congrArg (fun M : InternalSpace.PauliMatrix => M j k)
      (finiteCutoffContinuumBornDysonFourierVertex_smul (side i) (q.1 : ℂ) A v m E q.2 q.1 ℏ P r
        hp.2.ne' hp.1.le P.property)
  rw [he]
  exact (hqc (side i) A r j k).trans (mul_le_mul (le_max_right _ _)
    ((norm_inPlaneLadderPauliSource_le x y i).trans (hqb.trans (le_max_right _ _)))
    (norm_nonneg _) (le_max_left _ _))

/-- At fixed metallic momentum cutoff the complete impurity-weighted dressing
error tends uniformly to zero in displacement. Here the transverse vertex
remainder stays bounded after the two-Green Fourier transform; it is the two
square-root-disorder Green factors that force the local trace error to zero. -/
theorem tendstoUniformly_weightedCrossedDressingError (d : GaussianCrossedDiagram)
    (side : Fin 2 → SpectralSide) (v m E ℏ : ℝ) (P : ℝ≥0) [NeZero ℏ]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    TendstoUniformly (fun q : ℝ × ℝ => weightedCrossedDressingError d side v m E q.2 q.1 ℏ P)
      (fun _ => 0) (l.curry l) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let D (q : ℝ × ℝ) i := bornDysonDiagonalDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  let U (q : ℝ × ℝ) i := bornDysonFullDressedFourierCurrent (side i) i v m E q.2 q.1 ℏ P
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l :=
    Filter.tendsto_fst.mono_left Filter.curry_le_prod
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  obtain ⟨b, hb⟩ := eventually_bounded_bornDysonDressedFourierCurrent_sub side v m E ℏ P hmetal hcut
  have hD (i : Fin 2) : ∃ a : ℝ, ∀ᶠ q in l.curry l, ∀ r j k, ‖(q.1 : ℂ) * D q i r j k‖ ≤ a := by
    obtain ⟨a, ha⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
      v m E ℏ P i hmetal hcut
    refine ⟨a, ?_⟩
    filter_upwards [ha] with q h r j k
    exact (h r j k).1 (side i)
  obtain ⟨a0, ha0⟩ := hD 0
  obtain ⟨a1, ha1⟩ := hD 1
  let a := max a0 a1
  have hw1 : ∀ᶠ q : ℝ × ℝ in l.curry l, q.1 < 1 :=
    (hw.mono_right inf_le_left).eventually (Iio_mem_nhds zero_lt_one)
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have ht : Tendsto (fun t : ℝ => 32 * (a + b) * b * t^2 + 32 * b * a * t^2) l (nhds 0) := by
    have H : Continuous (fun t : ℝ => 32 * (a + b) * b * t^2 + 32 * b * a * t^2) := by fun_prop
    simpa using H.continuousAt.tendsto.mono_left (show l ≤ nhds (0 : ℝ) from inf_le_left)
  obtain ⟨t, htε, htpos⟩ := ((ht.eventually (Iio_mem_nhds hε)).and
    (self_mem_nhdsWithin : ∀ᶠ t : ℝ in l, t ∈ Set.Ioi 0)).exists
  have small (s : SpectralSide) : ∀ᶠ q in l.curry l, ∀ j k r, 0 ≤ q.1 →
      ‖(((√q.1 : ℝ) : ℂ) • G q s r) j k‖ ≤ t := by
    apply eventually_all.mpr
    intro j
    apply eventually_all.mpr
    intro k
    have hg := tendstoUniformly_sqrtDisorder_fourierGreen_ordered v m E ℏ P s j k hmetal hcut
    refine (Metric.tendstoUniformly_iff.mp hg t htpos).mp (hpos.mono ?_)
    intro q hq h r _
    exact le_of_lt (by simpa only [dist_comm (0 : ℂ), dist_zero_right, G,
      Matrix.smul_apply, smul_eq_mul, finiteCutoffContinuumBornDysonRealSpaceGreenMatrix] using h r)
  filter_upwards [ha0, ha1, hb, hpos, hw1, small .retarded, small .advanced] with q h0 h1 hδ hW h1W hR hA
  have hU (r : Fin 2 → ℝ) (j k : Fin 2) : ‖(q.1 : ℂ) * U q 0 r j k‖ ≤ a + b := by
    have h := (hδ 0 r j k)
    have hb0 : 0 ≤ b := (norm_nonneg _).trans h
    have hδ' : ‖(q.1 : ℂ) * (U q 0 r j k - D q 0 r j k)‖ ≤ b := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hW.1]
      exact (mul_le_mul_of_nonneg_left h hW.1.le).trans (mul_le_of_le_one_left hb0 h1W.le)
    rw [← sub_add_cancel (U q 0 r j k) (D q 0 r j k), mul_add]
    exact ((norm_add_le _ _).trans
      (add_le_add hδ' ((h0 r j k).trans (le_max_left _ _)))).trans_eq (add_comm b a)
  intro r
  rw [dist_comm, dist_zero_right]
  have eU : U q = ![U q 0, U q 1] := by funext i; fin_cases i <;> rfl
  have eD : D q = ![D q 0, D q 1] := by funext i; fin_cases i <;> rfl
  change ‖(q.1 : ℂ)^2 * (gaussianCrossedTraceKernel d _ _ (U q) r -
    gaussianCrossedTraceKernel d _ _ (D q) r)‖ < ε
  rw [eU, eD, gaussianCrossedTraceKernel_weighted_sub _ _ _ _ _ _ _ _ _ hW.1.le]
  dsimp only
  apply lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add ?_ ?_)) htε
  · exact norm_crossed_le_of_entries d _ _ _ _ r (a + b) b t hU (hδ 1)
      (fun x j k => hR j k x hW.1.le) (fun x j k => hA j k x hW.1.le)
  · exact norm_crossed_le_of_entries d _ _ _ _ r b a t (hδ 0)
      (fun x j k => (h1 x j k).trans (le_max_right _ _)) (fun x j k => hR j k x hW.1.le) (fun x j k => hA j k x hW.1.le)

/-- The full and diagonal-only dressings have the same ordered weak-disorder
limit on every fixed displacement disk in the sense that their X/Ψ difference
vanishes. Their current orientations are identical on each leg. This justifies
the vertex reduction used in Ado et al., Eq. (14), on bounded displacements;
it neither evaluates the surviving conductivity nor removes either cutoff. -/
theorem tendsto_integral_weightedCrossedDressingError (d : GaussianCrossedDiagram)
    (side : Fin 2 → SpectralSide) (v m E ℏ : ℝ) (P : ℝ≥0) (R : ℝ) [NeZero ℏ]
    (hR : 0 ≤ R) (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => ∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * weightedCrossedDressingError d side v m E q.2 q.1 ℏ P (polarPoint2D ρ θ))
      (l.curry l) (nhds 0) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  intro l
  have hc (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    continuous_weightedCrossedDressingError d side v m E q.2 q.1 ℏ P hη.ne' hW.le P.property
  have _ha (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    intervalIntegrable_polar_angle (hc q hW hη)
  have _hr (q : ℝ × ℝ) (hW : 0 < q.1) (hη : 0 < q.2) :=
    intervalIntegrable_polar_radius (hc q hW hη) R
  refine tendsto_integral_polar_of_tendstoUniformly_zero hR
    (tendstoUniformly_weightedCrossedDressingError d side v m E ℏ P hmetal hcut) ?_
  have hpos : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  filter_upwards [(hpos.prod_mk hpos).filter_mono curry_le_prod] with q hq
  exact hc q hq.1 hq.2

end
end QuantumTheory.Models.MassiveDirac
