import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.CurrentInPlaneResolvent

set_option linter.style.header false

/-!
# Orientation error in the bounded-displacement crossed integral

The source in the mixed trace is R–vertex–A instead of A–vertex–R.
Its *unweighted* difference is bounded, not necessarily zero. Distribute the two
white-noise weights as one on the measured current and one square root on each
single Green function. This gives a uniformly small integrand and hence a
vanishing error on any fixed displacement disk. Neither cutoff is removed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter MeasureTheory PolarRadialKernels QuantumTheory.Transport
open scoped Interval

private theorem entry_mul_bound (A B : Matrix2) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i j : Fin 2) :
    ‖(A * B) i j‖ ≤ 2 * a * b := by
  have ht (k : Fin 2) : ‖A i k * B k j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact (norm_add_le _ _).trans (by linarith only [ht 0, ht 1])

private theorem trace_four_bound (A B C D : Matrix2) {a b c d : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b)
    (hc : ∀ i j, ‖C i j‖ ≤ c) (hd : ∀ i j, ‖D i j‖ ≤ d) :
    ‖Matrix.trace (A * B * C * D)‖ ≤ 16 * a * b * c * d := by
  have h := entry_mul_bound _ _ (entry_mul_bound _ _ (entry_mul_bound _ _ ha hb) hc) hd
  rw [Matrix.trace, Fin.sum_univ_two]
  change ‖(A * B * C * D) 0 0 + (A * B * C * D) 1 1‖ ≤ _
  exact (norm_add_le _ _).trans (by linarith only [h 0 0, h 1 1])

private theorem weighted_crossed_sub {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A X Y Z : R → Matrix2) (r : R) (W : ℝ) (hW : 0 ≤ W) :
    (W : ℂ)^2 * (gaussianCrossedTraceKernel d G A ![X,Y] r -
        gaussianCrossedTraceKernel d G A ![X,Z] r) =
      gaussianCrossedTraceKernel d (fun x => ((√W : ℝ) : ℂ) • G x)
        (fun x => ((√W : ℝ) : ℂ) • A x)
        ![(fun x => (W : ℂ) • X x), (fun x => Y x - Z x)] r := by
  have hs : ((√W : ℝ) : ℂ)^2 = (W : ℂ) := by exact_mod_cast Real.sq_sqrt hW
  rw [← hs]
  cases d <;> simp only [gaussianCrossedTraceKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    smul_smul, smul_eq_mul, map_mul, map_sub, Complex.conj_ofReal] <;> ring

private theorem norm_weighted_crossed_sub_le {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A X Y Z : R → Matrix2) (r : R) (W : ℝ) (hW : 0 ≤ W) (a b t : ℝ)
    (hx : ∀ r i j, ‖(W : ℂ) * X r i j‖ ≤ a) (hy : ∀ r i j, ‖Y r i j - Z r i j‖ ≤ b)
    (hg : ∀ r i j, ‖((√W : ℝ) : ℂ) * G r i j‖ ≤ t)
    (ha : ∀ r i j, ‖((√W : ℝ) : ℂ) * A r i j‖ ≤ t) :
    ‖(W : ℂ)^2 * (gaussianCrossedTraceKernel d G A ![X,Y] r -
      gaussianCrossedTraceKernel d G A ![X,Z] r)‖ ≤ 32 * a * b * t^2 := by
  rw [weighted_crossed_sub _ _ _ _ _ _ _ _ hW]
  cases d with
  | x =>
    have h := trace_four_bound ((W : ℂ) • X r) (((√W : ℝ) : ℂ) • G (-r)) (Y r - Z r)
      (((√W : ℝ) : ℂ) • A (-r)) (hx r) (hg (-r)) (hy r) (ha (-r))
    change ‖Matrix.trace (_ * _ * _ * _)‖ ≤ _
    have hnon : 0 ≤ 16 * a * t * b * t := (norm_nonneg _).trans h
    exact h.trans (by linarith only [hnon])
  | psi =>
    have h := trace_four_bound ((W : ℂ) • X r) (((√W : ℝ) : ℂ) • G (-r))
      (((√W : ℝ) : ℂ) • G r) (Y (-r) - Z (-r)) (hx r) (hg (-r)) (hg r) (hy (-r))
    change ‖_ + (starRingEnd ℂ) _‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [Complex.norm_conj]
    exact (add_le_add h h).trans_eq (by ring)

/-- The impurity-weighted error from replacing the mixed source orientation by the
same AR orientation in either diagonal-dressed crossed trace. -/
def weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E η W ℏ P : ℝ) (r : Fin 2 → ℝ) : ℂ :=
  let G s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E η W ℏ P
  let F := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E η W ℏ P
  let J s i := finiteCutoffContinuumBornDysonFourierVertex s
    (F • InternalSpace.inPlanePauli i) v m E η W ℏ P
  (W : ℂ)^2 * (gaussianCrossedTraceKernel d (G .retarded) (G .advanced)
    ![J .advanced 0, J .retarded 1] r -
    finiteCutoffContinuumBornDysonGaussianCrossedTraceKernel d v m E η W ℏ P r)

/-- The error of the complete trace, weights and conjugate Ψ word included, tends
uniformly to zero at fixed momentum cutoff. Uniformity alone does not imply an
all-space integrated limit. -/
theorem tendstoUniformly_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E ℏ P : ℝ) (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    TendstoUniformly (fun q : ℝ × ℝ => weightedCrossedOrientationError d v m E q.2 q.1 ℏ P)
      (fun _ => 0) (l.curry l) := by
  intro l
  let G (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let F (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P
  let J (q : ℝ × ℝ) s i := finiteCutoffContinuumBornDysonFourierVertex s
    (F q • InternalSpace.inPlanePauli i) v m E q.2 q.1 ℏ P
  obtain ⟨a, hxa⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E ℏ P 0 hv hh hP hmetal hcut
  obtain ⟨b, hyb⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
    v m E ℏ P 1 hv hh hP hmetal hcut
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
  have small (s : SpectralSide) : ∀ᶠ q in l.curry l, ∀ i j r,
      ‖((√q.1 : ℝ) : ℂ) * G q s r i j‖ ≤ t := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hg := tendstoUniformly_sqrtDisorder_fourierGreen_ordered v m E ℏ P s i j hv hh hP hmetal hcut
    filter_upwards [Metric.tendstoUniformly_iff.mp hg t htpos] with q h r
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
    (fun x i j => hG i j x) (fun x i j => hA i j x)

private theorem disk_le (f : (Fin 2 → ℝ) → ℂ) (R c : ℝ) (hR : 0 ≤ R)
    (h : ∀ r, ‖f r‖ ≤ c) :
    ‖∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi, (ρ : ℂ) * f (polarPoint2D ρ θ)‖ ≤
      R * (2 * Real.pi) * R * c := by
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

/-- On each *fixed* physical displacement disk the integrated X/Ψ orientation error
vanishes after the ordered regulator limits. No estimate uniform in disk radius, no
ultraviolet cutoff removal, and no weak-disorder value of the surviving term is asserted. -/
theorem tendsto_integral_weightedCrossedOrientationError (d : GaussianCrossedDiagram)
    (v m E ℏ P R : ℝ) (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => ∫ ρ in (0 : ℝ)..R, ∫ θ in (0 : ℝ)..2 * Real.pi,
      (ρ : ℂ) * weightedCrossedOrientationError d v m E q.2 q.1 ℏ P (polarPoint2D ρ θ))
      (l.curry l) (nhds 0) := by
  intro l
  have hu := tendstoUniformly_weightedCrossedOrientationError d v m E ℏ P hv hh hP hmetal hcut
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := ε / (R * (2 * Real.pi) * R + 1)
  have hc : 0 < c := by dsimp [c]; positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hu c hc] with q hq
  rw [dist_zero_right]
  apply lt_of_le_of_lt (disk_le _ R c hR (fun r => le_of_lt (by simpa [dist_comm (0 : ℂ)] using hq r))) _
  have he : (R * (2 * Real.pi) * R + 1) * c = ε := by
    dsimp [c]; field_simp
  linarith

end
end QuantumTheory.Models.MassiveDirac
