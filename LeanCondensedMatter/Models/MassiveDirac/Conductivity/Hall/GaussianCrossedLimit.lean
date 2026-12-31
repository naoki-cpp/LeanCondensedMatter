import Mathlib.Topology.Order.AtTopBotIxx
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.MixedEndpoint
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ShellFinitePart
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ShellMinor
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.FiniteHankel
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.GaussianCrossed
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.OnShell
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.DisplacementGrid
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.SpectralBoundary
import LeanCondensedMatter.Math.Analysis.Calculus.CurriedDominatedConvergence
import LeanCondensedMatter.QuantumTheory.PlanckConstant

set_option linter.style.header false

/-!
# Ordered limits of the crossed Hall conductivity

The radial Hall projection is taken before any limits. At fixed momentum and
displacement cutoffs, the two disorder lines scale one radial current each.
-/

namespace QuantumTheory.Models.MassiveDirac
noncomputable section
open Set (Ioi Ici)
open Filter MeasureTheory QuantumTheory.Transport PolarRadialKernels
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

private def radialTrace (d : GaussianCrossedDiagram) (r : ℝ) (G A X Y : InternalSpace.PauliMatrix) : ℂ :=
  let R := InternalSpace.pauliZ * G * InternalSpace.pauliZ
  let T := match d with
    | .x => Matrix.trace ((X * R * Y - Y * R * X) * (InternalSpace.pauliZ * A * InternalSpace.pauliZ))
    | .psi =>
      let a := Matrix.trace (X * R * G * (-(InternalSpace.pauliZ * Y * InternalSpace.pauliZ)) -
        Y * R * G * (-(InternalSpace.pauliZ * X * InternalSpace.pauliZ)))
      a + conj a
  (r : ℂ) * (T / 2)

private theorem continuous_radialTrace (d : GaussianCrossedDiagram) :
    Continuous (fun z : ℝ × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix =>
      radialTrace d z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let Z := ℝ × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix
  have hG : Continuous (fun z : Z => z.2.1) := continuous_snd.fst
  have hA : Continuous (fun z : Z => z.2.2.1) := continuous_snd.snd.fst
  have hX : Continuous (fun z : Z => z.2.2.2.1) := continuous_snd.snd.snd.fst
  have hY : Continuous (fun z : Z => z.2.2.2.2) := continuous_snd.snd.snd.snd
  have hz {F : Z → InternalSpace.PauliMatrix} (h : Continuous F) :
      Continuous (fun z => InternalSpace.pauliZ * F z * InternalSpace.pauliZ) :=
    (continuous_const.matrix_mul h).matrix_mul continuous_const
  have hr : Continuous (fun z : Z => (z.1 : ℂ)) := Complex.continuous_ofReal.comp continuous_fst
  have hx := hX.matrix_mul (hz hG)
  have hy := hY.matrix_mul (hz hG)
  cases d with
  | x =>
    exact hr.mul ((((hx.matrix_mul hY).sub (hy.matrix_mul hX)).matrix_mul
      (hz hA)).matrix_trace.div_const _)
  | psi =>
    have ha := (((hx.matrix_mul hG).matrix_mul (hz hY).neg).sub
      ((hy.matrix_mul hG).matrix_mul (hz hX).neg)).matrix_trace
    exact hr.mul ((ha.add (Complex.continuous_conj.comp ha)).div_const _)

private theorem weighted_trace_eq_radialTrace (d : GaussianCrossedDiagram)
    (v m E η W ℏ : ℝ) [_hbar_ne : NeZero ℏ] (P r : ℝ) :
    let T := finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor d v m E η W ℏ P r
    let G s := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix s v m E η W ℏ P r
    let J i := (W : ℂ) • finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
      i v m E η W ℏ P r
    (W : ℂ) ^ 2 * (r * ((T 0 1 - T 1 0) / 2)) =
      radialTrace d r (G .retarded) (G .advanced) (J 0) (J 1) := by
  intro T G J
  unfold T
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_antisymmetric_eq]
  cases d <;>
    simp only [radialTrace, J, G, finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_neg_radius,
      finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock_neg_radius,
      smul_mul_assoc, mul_smul_comm, ← smul_neg, ← smul_sub, smul_smul,
      Matrix.trace_smul, smul_eq_mul, map_mul, Complex.conj_ofReal] <;> ring

private theorem continuous_shell_current (m E b k : ℝ) (hE : 0 < E) (i : Fin 2) :
    Continuous fun r => onShellRadialCurrent m E b (k * r) hE i := by
  have hJ (n : ℕ) : Continuous fun r : ℝ => Complex.besselJ n (↑(k * r) : ℂ) := by
    have hc : Continuous (fun x : ℝ => Complex.besselJ n x) :=
      continuous_iff_continuousAt.mpr fun x =>
        (BesselHypergeometric.besselJ_nat_hasDerivAt n (x : ℂ)).comp_ofReal.continuousAt
    exact hc.comp (continuous_const.mul continuous_id)
  have term (c : ℂ) (A : InternalSpace.PauliMatrix) {f : ℝ → ℂ} (hf : Continuous f) :
      Continuous fun r => (c * f r / ((E : ℂ)^2 + 3 * (m : ℂ)^2)) • A :=
    by
      apply continuous_matrix
      intro a b
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact ((hf.const_mul c).div_const ((E : ℂ)^2 + 3 * (m : ℂ)^2)).mul_const (A a b)
  unfold onShellRadialCurrent
  dsimp only
  split
  · exact ((term (2 * Complex.I * b * E) 1 (hJ 1)).add
      (term ((b : ℂ)^2) InternalSpace.pauliX ((hJ 0).sub (hJ 2)))).add
      (term (2 * Complex.I * b * m) InternalSpace.pauliZ (hJ 1))
  · exact term ((b : ℂ)^2) InternalSpace.pauliY ((hJ 0).add (hJ 2))

/-- Positive disorder and width, in that order, approach the same two
right limits as the real-valued parameters in the Green functions. -/
theorem tendsto_positive_regulators :
    Tendsto (fun q : Ioi (0 : ℝ) × Ioi (0 : ℝ) => (q.1.val, q.2.val))
      (atBot.curry atBot) ((𝓝[>] 0).curry (𝓝[>] 0)) := by
  have h : Tendsto (Subtype.val : Ioi (0 : ℝ) → ℝ) atBot (𝓝[>] 0) :=
    (tendsto_Ioi_atBot (a := (0 : ℝ))).mp tendsto_id
  rw [tendsto_def]
  intro A hA
  rw [mem_curry_iff] at hA ⊢
  exact (h.eventually hA).mono fun _ hs => h.eventually hs

set_option maxHeartbeats 600000 in
-- Keep the compact bound and both ordered matrix limits in one dominated-convergence proof.
/-- Ordered clean limit of the canonical conductivity at fixed cutoffs, for both
topologies. Each of the two disorder correlators has been absorbed into a current. -/
private theorem tendsto_crossed_radial (d : GaussianCrossedDiagram) (e v m E ℏ P R : ℝ) [NeZero ℏ]
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P) (hR : 0 ≤ R) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let p := √((E ^ 2 - m ^ 2) / v ^ 2)
    let G s := finiteCutoffBornDysonRadialGreenCleanBoundary
      (_hv_ne := ⟨hv⟩) (_hbar_ne := ⟨hh⟩) s v m E ℏ P ⟨radialShell_metallic hmetal, hcut⟩
    let J r := onShellRadialCurrent m E (v * p) (p * r / ℏ) ((abs_nonneg m).trans_lt hmetal)
    ∃ _hi : IntervalIntegrable (fun r => radialTrace d r (G .retarded r) (G .advanced r)
      (J r 0) (J r 1)) volume 0 R,
    Tendsto (fun q : Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        d e v m E q.2 q.1 ℏ P R
          (Set.mem_Ioi.mp q.2.property).ne' (Set.mem_Ioi.mp q.1.property).le hP) (atBot.curry atBot)
      (𝓝 (((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * ∫ r in (0 : ℝ)..R,
        radialTrace d r (G .retarded r) (G .advanced r) (J r 0) (J r 1))) := by
  letI : NeZero v := ⟨hv⟩
  letI : NeZero ℏ := ⟨hh⟩
  intro p G J
  let l := 𝓝[>] (0 : ℝ)
  let g (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let j (q : ℝ × ℝ) i r := (q.1 : ℂ) •
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock i v m E q.2 q.1 ℏ P r
  let U (q : ℝ × ℝ) (r : ℝ) := (r, g q .retarded r, g q .advanced r, j q 0 r, j q 1 r)
  let V (r : ℝ) := (r, G .retarded r, G .advanced r, J r 0, J r 1)
  let T (z : ℝ × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix × InternalSpace.PauliMatrix) :=
    radialTrace d z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hT : Continuous T := continuous_radialTrace d
  have hG (s : SpectralSide) : Continuous (G s) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact ((bounded_finiteCutoffBornDysonRadialGreen_ordered v m E ℏ P (|r| + 1)
      hv hh hP hmetal hcut).2 s).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le r]) (by linarith [le_abs_self r]))
  have hJ (i : Fin 2) : Continuous fun r => J r i := by
    simpa only [J, div_mul_eq_mul_div] using continuous_shell_current m E (v * p) (p / ℏ) ((abs_nonneg m).trans_lt hmetal) i
  have hV : Continuous V :=
    continuous_id.prodMk ((hG _).prodMk ((hG _).prodMk ((hJ 0).prodMk (hJ 1))))
  have hiTrace : IntervalIntegrable (fun r => radialTrace d r (G .retarded r) (G .advanced r)
      (J r 0) (J r 1)) volume 0 R := (hT.comp hV).intervalIntegrable _ _
  refine ⟨hiTrace, ?_⟩
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have hp : ∀ᶠ x : ℝ in l, 0 < x := self_mem_nhdsWithin
    exact (hp.prod_mk hp).filter_mono curry_le_prod
  have hcont (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) : Continuous (U q) := by
    have hx : Continuous (fun r => polarPoint2D r 0) := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp only [polarPoint2D, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.mk_one] <;> fun_prop
    have hg (s : SpectralSide) : Continuous (g q s) := by
      simpa only [Function.comp_def, finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_radialAxis_eq]
        using (continuous_bornDysonRealSpaceGreen s v m E q.2 q.1 ℏ P hq.2.ne' hq.1.le hP).comp hx
    have hj (i : Fin 2) : Continuous (j q i) := by
      let A := finiteCutoffContinuumBornDysonGaussianCrossedCurrentFactor v m E q.2 q.1 ℏ P •
        InternalSpace.inPlanePauli i
      have h : Continuous (finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock
          i v m E q.2 q.1 ℏ P) :=
        continuous_finiteCutoffContinuumBornDysonFourierVertex .advanced A v m E q.2 q.1 ℏ P
          hq.2.ne' hq.1.le hP
      unfold j
      simp_rw [← finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq]
      exact (h.comp hx).const_smul (q.1 : ℂ)
    exact continuous_id.prodMk ((hg _).prodMk ((hg _).prodMk ((hj 0).prodMk (hj 1))))
  have hc : ∀ᶠ q in l.curry l, Continuous (U q) := hpos.mono hcont
  obtain ⟨B, hB⟩ := (bounded_finiteCutoffBornDysonRadialGreen_ordered v m E ℏ P R hv hh hP hmetal hcut).1
  have hcurrent (i : Fin 2) : ∃ C : ℝ, ∀ᶠ q in l.curry l, ∀ r, ‖j q i r‖ ≤ C := by
    obtain ⟨C, hC⟩ := eventually_uniformly_bounded_fourier_current_and_orientation
      v m E ℏ P i hv hh hP hmetal hcut
    refine ⟨max 0 C, ?_⟩
    filter_upwards [hC] with q hq
    intro r
    apply (Matrix.norm_le_iff (le_max_left _ _)).mpr
    intro a b
    unfold j
    rw [← finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceCurrentBlock_radialAxis_eq]
    exact ((hq (polarPoint2D r 0) a b).1 .advanced).trans (le_max_right _ _)
  obtain ⟨X, hX⟩ := hcurrent 0
  obtain ⟨Y, hY⟩ := hcurrent 1
  let K := max R (max B (max X Y))
  obtain ⟨C, hC⟩ := (isCompact_closedBall 0 K).exists_bound_of_continuousOn hT.continuousOn
  have _hi : ∀ᶠ q in l.curry l, Integrable (fun r => T (U q r)) (volume.restrict (Set.Ioc 0 R)) :=
    hc.mono fun _ hq => ((hT.comp hq).intervalIntegrable 0 R).1
  have _hv : Integrable (fun r => T (V r)) (volume.restrict (Set.Ioc 0 R)) :=
    ((hT.comp hV).intervalIntegrable 0 R).1
  have hlim : Tendsto (fun q => ∫ r in Set.Ioc (0 : ℝ) R, T (U q r)) (l.curry l)
      (𝓝 (∫ r in Set.Ioc (0 : ℝ) R, T (V r))) := by
    refine (tendsto_integral_curry_of_norm_le_const l l (fun q r => T (U q r))
      (fun r => T (V r)) (hT.comp hV).measurable C ?_ ?_).2.2
    · filter_upwards [hc, hB, hX, hY] with q hq hb hx hy
      refine ⟨(hT.comp hq).measurable, ?_⟩
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hg (s : SpectralSide) : ‖g q s r‖ ≤ K := by
        apply (Matrix.norm_le_iff (hR.trans (le_max_left _ _))).mpr
        intro a b
        apply (Matrix.norm_apply_le_linfty_opNorm (g q s r) a b).trans
        exact (hb s r ⟨(neg_nonpos.mpr hR).trans hr.1.le, hr.2⟩).trans
          ((le_max_left _ _).trans (le_max_right _ _))
      apply hC
      simp only [Metric.mem_closedBall, dist_zero_right, U, Prod.norm_def, max_le_iff,
        Real.norm_eq_abs, abs_of_pos hr.1]
      exact ⟨hr.2.trans (le_max_left _ _), hg _, hg _,
        (hx r).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
        (hy r).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
    · refine Eventually.of_forall fun r => ?_
      have hg (s : SpectralSide) := tendsto_finiteCutoffBornDysonRadialRealSpaceGreenMatrix_ordered
        s v m E ℏ P r hv hh hP hmetal hcut
      have hj (i : Fin 2) := tendsto_weightedRadialCurrent_ordered v m E ℏ P r i hv hh hP hmetal hcut
      exact (hT.tendsto (V r)).comp (tendsto_const_nhds.prodMk_nhds
        ((hg .retarded).prodMk_nhds ((hg .advanced).prodMk_nhds ((hj 0).prodMk_nhds (hj 1)))))
  have hreg (i : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
      IntervalIntegrable (fun r => T (U (i.1.val, i.2.val) r)) volume 0 R :=
    (hT.comp (hcont (i.1.val, i.2.val) ⟨i.1.property, i.2.property⟩)).intervalIntegrable _ _
  have _hregSet (i : Ioi (0 : ℝ) × Ioi (0 : ℝ)) :
      Integrable (fun r => T (U (i.1.val, i.2.val) r)) (volume.restrict (Set.Ioc 0 R)) :=
    (hreg i).1
  rw [intervalIntegral.integral_of_le hR]
  apply ((hlim.comp tendsto_positive_regulators).const_mul ((ℏ * (e * v) ^ 2 : ℝ) : ℂ)).congr
  intro q
  have hq : 0 < q.1.val ∧ 0 < q.2.val := ⟨q.1.property, q.2.property⟩
  change ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) *
    (∫ r in Set.Ioc (0 : ℝ) R, T (U (q.1.val, q.2.val) r)) = _
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    d e v m E q.2 q.1 ℏ P R hq.2.ne' hq.1.le hP]
  have _htrace := intervalIntegrable_gaussianCrossed_antisymmetric d v m E q.2 q.1 ℏ P R
    hq.2.ne' hq.1.le hP
  rw [← intervalIntegral.integral_of_le hR]
  have he (r : ℝ) : T (U (q.1.val, q.2.val) r) = _ := (weighted_trace_eq_radialTrace d v m E q.2 q.1 ℏ P r).symm
  simp_rw [he, intervalIntegral.integral_const_mul]
  rw [← mul_assoc]
  refine congrArg (fun z : ℂ => z * _) ?_
  unfold bastinStredaTraceConductivityPrefactor
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

/-- Change from radius to the dimensionless shell coordinate in a finite integral. -/
private theorem rescale_radial_integral {k R : ℝ} {A C : ℂ} {g f : ℝ → ℂ}
    (hk : k ≠ 0) (_hg : IntervalIntegrable g volume 0 R)
    (hf : IntervalIntegrable f volume 0 (k * R))
    (he : ∀ r ∈ Set.uIcc 0 R, A * g r = C * ((k : ℂ) * f (k * r))) :
    A * (∫ r in (0 : ℝ)..R, g r) = C * (∫ s in (0 : ℝ)..k * R, f s) := by
  have _hscaled : IntervalIntegrable (fun r => f (k * r)) volume 0 R := by
    simpa only [zero_div, mul_div_cancel_left₀ _ hk] using hf.comp_mul_left (c := k)
  have _hstart : IntervalIntegrable f volume (k * 0) (k * R) := by rwa [mul_zero]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := R) f k
  rw [mul_zero, Complex.real_smul] at hs
  rw [← hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr he

private theorem radialTrace_x (r : ℝ) (E m g h z t a u w : ℂ) :
    radialTrace .x r
      ((E * g) • (1 : InternalSpace.PauliMatrix) + z • InternalSpace.pauliX + (m * g) • InternalSpace.pauliZ)
      ((E * h) • (1 : InternalSpace.PauliMatrix) + t • InternalSpace.pauliX + (m * h) • InternalSpace.pauliZ)
      ((a * E) • (1 : InternalSpace.PauliMatrix) + u • InternalSpace.pauliX + (a * m) • InternalSpace.pauliZ)
      (w • InternalSpace.pauliY) =
    4 * Complex.I * E * m * a * w * (r * (g * t - h * z)) := by
  simp only [radialTrace, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp [InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ]
  ring

open BesselRadialMoments BesselHypergeometric

private theorem normalize_x (e v m E ℏ p : ℝ) [NeZero ℏ] (hv : v ≠ 0) (hh : 0 < ℏ)
    (hE : 0 < E) (ha : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2)
    (j t H : ℂ) :
    let D := (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2
    let b := ((v * p : ℝ) : ℂ)
    let c := (((2 * Real.pi : ℝ) : ℂ) * momentumMeasurePrefactor ℏ / (v : ℂ) ^ 2)
    ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * (4 * Complex.I * E * m * (2 * Complex.I * b * j / D) *
      (b ^ 2 * t / D) * (Complex.I * ((ℏ * v : ℝ) : ℂ) * (Complex.I * Real.pi * c ^ 2 * H))) =
      (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) *
        (((p / ℏ : ℝ) : ℂ) * (j * t * H)) := by
  intro D b c
  have hD : (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show E ^ 2 + 3 * m ^ 2 ≠ 0 by positivity)
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hv' := Complex.ofReal_ne_zero.mpr hv
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [← ha]
  unfold c b D momentumMeasurePrefactor planckConstantFromReduced
  push_cast
  generalize (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2 = d at hD ⊢
  field_simp
  ring_nf
  simp [show Complex.I ^ 4 = 1 by norm_num [show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul, Complex.I_sq]]

private theorem clean_radialTrace_x (e v m E ℏ P p r : ℝ) [NeZero ℏ]
    (hv : v ≠ 0) (hh : 0 < ℏ) (hE : 0 < E) (hP : p < P) (hp : 0 < p) (hr : 0 ≤ r)
    (ha : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2) :
    let G s := finiteCutoffBornDysonRadialGreenCleanBoundary
      (_hv_ne := ⟨hv⟩) (_hbar_ne := ⟨hh.ne'⟩) s v m E ℏ P
        (by rw [← ha]; exact radialShell_interior hv hp hP) r
    let s := p * r / ℏ
    let J := onShellRadialCurrent m E (v * p) s hE
    ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * radialTrace .x r (G .retarded) (G .advanced) (J 0) (J 1) =
      (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) *
        (((p / ℏ : ℝ) : ℂ) * (Complex.besselJ 1 s * (Complex.besselJ 0 s + Complex.besselJ 2 s) *
          hankelShellProjection (P / p) s)) := by
  intro G s J
  let b := ((v * p : ℝ) : ℂ)
  let D := (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2
  have _hD : D ≠ 0 := by
    unfold D
    exact_mod_cast (show E ^ 2 + 3 * m ^ 2 ≠ 0 by positivity)
  let a := 2 * Complex.I * b * Complex.besselJ 1 s / D
  let t := Complex.besselJ 0 s + Complex.besselJ 2 s
  let u := b ^ 2 * (Complex.besselJ 0 s - Complex.besselJ 2 s) / D
  let w := b ^ 2 * t / D
  have hX : J 0 = (a * E) • (1 : InternalSpace.PauliMatrix) + u • InternalSpace.pauliX + (a * m) • InternalSpace.pauliZ := by
    simp only [J, onShellRadialCurrent, ite_true, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    dsimp only [a, b, u, D]
    congr 3 <;> rw [div_mul_eq_mul_div, mul_right_comm]
  have hY : J 1 = w • InternalSpace.pauliY := by
    simp only [J, onShellRadialCurrent, one_ne_zero, ite_false, Nat.cast_zero, Nat.cast_ofNat]
    rfl
  have hm := finiteCutoffRetardedRadialShellMoment_minor v ℏ P p r hv hh.ne' hP hp (by positivity)
    (E ^ 2 - m ^ 2) ha
  have hshell : E ^ 2 - m ^ 2 ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2) := by
    rw [← ha]
    exact radialShell_interior hv hp hP
  let M := finiteCutoffRetardedRadialShellMoment v ℏ P (E ^ 2 - m ^ 2) hv hshell
  let g := M _ (radialShellZeroth_regular v ℏ r hv hshell.1)
  let z := M _ (radialShellFirst_regular v ℏ r hv hshell.1)
  let c := ((2 * Real.pi : ℝ) : ℂ) * momentumMeasurePrefactor ℏ / (v : ℂ) ^ 2
  let d := ((ℏ * v : ℝ) : ℂ)
  have hd : (r : ℂ) * (g * (-Complex.I * d * conj z) - conj g * (-Complex.I * d * z)) =
      Complex.I * d * (Complex.I * Real.pi * c ^ 2 * hankelShellProjection (P / p) s) := by
    change (r : ℂ) * (z * conj g - g * conj z) = Complex.I * Real.pi * c ^ 2 *
      hankelShellProjection (P / p) s at hm
    rw [← hm]
    ring
  rw [hX, hY, show radialTrace .x r (G .retarded) (G .advanced) _ _ = _ from
    radialTrace_x r E m g (conj g) (-Complex.I * d * z) (-Complex.I * d * conj z) a u w, hd]
  exact normalize_x e v m E ℏ p hv hh hE ha (Complex.besselJ 1 s) t
    (hankelShellProjection (P / p) s)

/-- The physically normalized X conductivity of the Gaussian white-noise model
in [Ado et al., Eq. (17)](https://arxiv.org/pdf/1504.03658#page=5).
The tuple is `(R, P, W, η)`. The curried filter removes external broadening
first, then disorder at fixed cutoffs, then momentum cutoff at fixed displacement
radius, and finally the radius. -/
theorem tendsto_gaussianCrossedX_ordered (e v m E ℏ : ℝ) [NeZero ℏ] (hv : v ≠ 0)
    (hh : 0 < ℏ) (hmetal : |m| < E) :
    Tendsto (fun q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m E q.2.2.2 q.2.2.1 ℏ q.2.1 q.1
          (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property)
      (atTop.curry (atTop.curry (atBot.curry atBot)))
      (𝓝 (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
  letI : NeZero v := ⟨hv⟩
  letI : NeZero ℏ := ⟨hh.ne'⟩
  let p := √((E ^ 2 - m ^ 2) / v ^ 2)
  let k := p / ℏ
  let C : ℂ := ((4 * e ^ 2 / planckConstantFromReduced ℏ) *
    (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ)
  let g (s : ℝ) := Complex.besselJ 1 s * (Complex.besselJ 0 s + Complex.besselJ 2 s)
  have hE := (abs_nonneg m).trans_lt hmetal
  have ha : 0 < E ^ 2 - m ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos ha (sq_pos_of_ne_zero hv))
  have hk : 0 < k := div_pos hp hh
  have hpsq : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg ha.le (sq_nonneg v)), mul_div_cancel₀ _ (pow_ne_zero 2 hv)]
  have hg : Continuous g := by
    have hj (n : ℕ) : Continuous fun s : ℝ => Complex.besselJ n s :=
      continuous_iff_continuousAt.mpr fun x => (besselJ_nat_hasDerivAt n (x : ℂ)).comp_ofReal.continuousAt
    have hc := (hj 1).mul ((hj 0).add (hj 2))
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at hc
    exact hc
  have _hproj (L R : ℝ) := (hg.mul (continuous_hankelShellProjection L)).intervalIntegrable
    (μ := volume) 0 (k * R)
  have hlarge : Tendsto (fun R => C * ∫ s in (0 : ℝ)..k * R, g s) atTop (𝓝 C) := by
    have h := (tendsto_integral_besselJ_one_sq_div.comp (tendsto_id.const_mul_atTop hk)).const_mul
      (2 * C)
    rw [show 2 * C * (1 / 2) = C by ring] at h
    apply h.congr
    intro R
    simp only [Function.comp_apply, id_eq, g, intervalIntegral.integral_div]
    ring
  apply hlarge.curry_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hL : Tendsto (fun P => P / p) atTop atTop := by
    simpa only [id_eq, div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have hcut := (tendsto_integral_mul_hankelShellProjection (k * R) (mul_nonneg hk.le hR)
    g (hg.intervalIntegrable _ _)).comp hL
  have hc : Tendsto (Subtype.val : Ici (0 : ℝ) → ℝ) atTop atTop :=
    tendsto_Ici_atTop.mp tendsto_id
  apply ((hcut.comp hc).const_mul C).curry_nhds
  filter_upwards [hc.eventually (eventually_gt_atTop p)] with Q hP
  let P := Q.val
  have hP' := hp.trans hP
  have hinside : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2 := by
    rw [← hpsq]
    exact mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_ne_zero hv)
  obtain ⟨hiTrace, h⟩ := tendsto_crossed_radial .x e v m E ℏ P R hv hh.ne' hP'.le hR hmetal hinside
  let f (s : ℝ) := g s * hankelShellProjection (P / p) s
  have hf : IntervalIntegrable f volume 0 (k * R) := _hproj (P / p) R
  change Tendsto _ _ (𝓝 (C * ∫ s in (0 : ℝ)..k * R, f s))
  let G s := finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P
      ⟨radialShell_metallic hmetal, hinside⟩
  let J r := onShellRadialCurrent m E (v * p) (p * r / ℏ) ((abs_nonneg m).trans_lt hmetal)
  have heq : ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * (∫ r in (0 : ℝ)..R,
        radialTrace .x r (G .retarded r) (G .advanced r) (J r 0) (J r 1)) =
      C * (∫ s in (0 : ℝ)..k * R, f s) := by
    refine rescale_radial_integral hk.ne' hiTrace hf ?_
    intro r hr
    rw [Set.uIcc_of_le hR] at hr
    have hkr : k * r = p * r / ℏ := div_mul_eq_mul_div p ℏ r
    rw [hkr]
    exact clean_radialTrace_x e v m E ℏ P p r hv hh hE hP hp hr.1 hpsq
  rw [← heq]
  exact h

private theorem radialTrace_psi (r : ℝ) (A : InternalSpace.PauliMatrix) (E m g z a u w : ℂ) :
    let t := 8 * Complex.I * E * m * g * w * (a * z - g * u)
    radialTrace .psi r
      ((E * g) • (1 : InternalSpace.PauliMatrix) + z • InternalSpace.pauliX + (m * g) • InternalSpace.pauliZ) A
      ((a * E) • (1 : InternalSpace.PauliMatrix) + u • InternalSpace.pauliX + (a * m) • InternalSpace.pauliZ) (w • InternalSpace.pauliY) =
    (r : ℂ) * ((t + conj t) / 2) := by
  intro t
  let G := (E * g) • (1 : InternalSpace.PauliMatrix) + z • InternalSpace.pauliX + (m * g) • InternalSpace.pauliZ
  let X := (a * E) • (1 : InternalSpace.PauliMatrix) + u • InternalSpace.pauliX + (a * m) • InternalSpace.pauliZ
  let Y := w • InternalSpace.pauliY
  have he : Matrix.trace (X * (InternalSpace.pauliZ * G * InternalSpace.pauliZ) * G * (-(InternalSpace.pauliZ * Y * InternalSpace.pauliZ)) -
      Y * (InternalSpace.pauliZ * G * InternalSpace.pauliZ) * G * (-(InternalSpace.pauliZ * X * InternalSpace.pauliZ))) = t := by
    simp only [G, X, Y, t, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    simp [InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ]
    ring
  rw [← he]
  rfl

private theorem psi_real_part (E m b c D u w t g h : ℂ) (_hD : D ≠ 0)
    (hE : conj E = E) (hm : conj m = m) (hb : conj b = b) (hc : conj c = c)
    (hD : conj D = D) (hu : conj u = u) (hw : conj w = w) (ht : conj t = t)
    (hg : conj g = g) (hh : conj h = h) :
    let G := c * (g - Complex.I * Real.pi / 2 * u)
    let Z := Complex.I * b * c * (h - Complex.I * Real.pi / 2 * w)
    let T := 8 * Complex.I * E * m * G * (b ^ 2 * (u + t) / D) *
      (2 * Complex.I * b * w / D * Z - G * (b ^ 2 * (u - t) / D))
    (T + conj T) / 2 =
      -8 * Real.pi * E * m * c ^ 2 * b ^ 4 / D ^ 2 * (u + t) *
        ((w ^ 2 + u * (u - t)) * g + u * w * h) := by
  intro G Z T
  let K := 8 * E * m * c ^ 2 * b ^ 4 / D ^ 2 * (u + t)
  let P := (g - Complex.I * Real.pi / 2 * u) *
    (2 * w * (h - Complex.I * Real.pi / 2 * w) + (g - Complex.I * Real.pi / 2 * u) * (u - t))
  have he : T = -Complex.I * K * P := by
    have hi : 2 * Complex.I * b * w / D * Z =
        -2 * b ^ 2 * c / D * w * (h - Complex.I * Real.pi / 2 * w) := by
      unfold Z
      rw [show 2 * Complex.I * b * w / D * (Complex.I * b * c *
        (h - Complex.I * Real.pi / 2 * w)) = Complex.I ^ 2 *
          (2 * b ^ 2 * c / D * w * (h - Complex.I * Real.pi / 2 * w)) by ring,
        Complex.I_sq]
      ring
    unfold T
    rw [hi]
    unfold G K P
    ring
  have hK : conj K = K := by
    simp only [K, map_mul, map_pow, map_add, map_div₀, map_ofNat, hE, hm, hc, hb, hD, hu, ht]
  have hp : P - conj P = -2 * Complex.I * Real.pi *
      ((w ^ 2 + u * (u - t)) * g + u * w * h) := by
    simp only [P, map_mul, map_add, map_sub, map_div₀, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, hu, hw, ht, hg, hh]
    ring
  rw [he, map_mul, map_mul, map_neg, Complex.conj_I, neg_neg, hK,
    show -Complex.I * K * P + Complex.I * K * conj P =
      -Complex.I * K * (P - conj P) by ring, hp]
  unfold K
  linear_combination (Real.pi * E * m * c ^ 2 * b ^ 4 * (u + t) * (8 : ℂ) / D ^ 2 *
    ((w ^ 2 + u * (u - t)) * g + u * w * h)) * Complex.I_sq

private theorem normalize_psi (e v m E ℏ p r : ℝ) [NeZero ℏ] (hv : v ≠ 0) (hh : 0 < ℏ)
    (hE : 0 < E) (ha : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2)
    (w T F : ℂ) (hw : 2 * w = ((p * r / ℏ : ℝ) : ℂ) * T) :
    let D := (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2
    let b := ((v * p : ℝ) : ℂ)
    let c := ((2 * Real.pi : ℝ) : ℂ) * momentumMeasurePrefactor ℏ / (v : ℂ) ^ 2
    ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * (r * (-8 * Real.pi * E * m * c ^ 2 * b ^ 4 / D ^ 2 * T * F)) =
      (-2 * (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) *
          (((p / ℏ : ℝ) : ℂ) * (w * F)) := by
  intro D b c
  have hD : (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show E ^ 2 + 3 * m ^ 2 ≠ 0 by positivity)
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hv' := Complex.ofReal_ne_zero.mpr hv
  have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
  rw [← ha, show w = ((p * r / ℏ : ℝ) : ℂ) * T / 2 by linear_combination hw / 2]
  unfold c b D momentumMeasurePrefactor planckConstantFromReduced
  push_cast
  generalize (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2 = d at hD ⊢
  field_simp
  ring

private theorem mixed_moment (s L : ℝ) (hL : 1 < L) :
    let u := Complex.besselJ 0 s
    let w := Complex.besselJ 1 s
    let t := Complex.besselJ 2 s
    let g := radialPV L (fun x => Complex.besselJ 0 (↑(x*s) : ℂ)) hL (intervalIntegrable_shellJ₀ s hL)
    let h := radialPV L (fun x => (x : ℂ) * Complex.besselJ 1 (↑(x*s) : ℂ)) hL (intervalIntegrable_shellJ₁ s hL)
    radialPV L (mixedBesselKernel s) hL (intervalIntegrable_shellMixed s hL) = w * ((w ^ 2 + u * (u - t)) * g + u * w * h) := by
  intro u w t g h
  let f (x : ℝ) := Complex.besselJ 0 (↑(x*s) : ℂ)
  let j (x : ℝ) := (x : ℂ) * Complex.besselJ 1 (↑(x*s) : ℂ)
  have hf : Differentiable ℝ f := by
    intro x
    simpa only [mul_comm s, f] using (hasDerivAt_scaled_besselJ_zero s x).differentiableAt
  have hj : Differentiable ℝ j := by
    intro x
    simpa only [mul_comm s, j] using (hasDerivAt_mul_scaled_besselJ_one s x).differentiableAt
  have he := radialPV_linear L hL hf.continuous (hf 1) hj.continuous (hj 1)
    (w * (w ^ 2 + u * (u - t))) (u * w ^ 2)
  refine he.trans ?_
  change w * (w ^ 2 + u * (u - t)) * g + u * w ^ 2 * h = _
  ring

private theorem clean_radialTrace_psi (e v m E ℏ P p r : ℝ)
    (hv : v ≠ 0) (hh : 0 < ℏ) (hE : 0 < E) (hP : p < P) (hp : 0 < p)
    (ha : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2) :
    let G s := finiteCutoffBornDysonRadialGreenCleanBoundary
      (_hv_ne := ⟨hv⟩) (_hbar_ne := ⟨hh.ne'⟩) s v m E ℏ P
        (by rw [← ha]; exact radialShell_interior hv hp hP) r
    let s := p * r / ℏ
    let J := onShellRadialCurrent m E (v * p) s hE
    ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * radialTrace .psi r (G .retarded) (G .advanced) (J 0) (J 1) =
      (-2 * (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) *
        (((p / ℏ : ℝ) : ℂ) * radialPV (P / p) (mixedBesselKernel s)
          ((one_lt_div hp).mpr hP) (intervalIntegrable_shellMixed s ((one_lt_div hp).mpr hP))) := by
  letI : NeZero ℏ := ⟨hh.ne'⟩
  intro G s J
  let b := ((v * p : ℝ) : ℂ)
  let D := (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2
  have _hD : D ≠ 0 := by
    unfold D
    exact_mod_cast (show E ^ 2 + 3 * m ^ 2 ≠ 0 by positivity)
  let u := Complex.besselJ 0 s
  let w := Complex.besselJ 1 s
  let t := Complex.besselJ 2 s
  let a := 2 * Complex.I * b * w / D
  let U := b ^ 2 * (u - t) / D
  let Y := b ^ 2 * (u + t) / D
  have hX : J 0 = (a * E) • (1 : InternalSpace.PauliMatrix) + U • InternalSpace.pauliX + (a * m) • InternalSpace.pauliZ := by
    simp only [J, onShellRadialCurrent, ite_true, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    dsimp only [a, b, U, D, u, w, t]
    congr 3 <;> rw [div_mul_eq_mul_div, mul_right_comm]
  have hY : J 1 = Y • InternalSpace.pauliY := by
    simp only [J, onShellRadialCurrent, one_ne_zero, ite_false, Nat.cast_zero, Nat.cast_ofNat]
    rfl
  let L := P / p
  have hL : 1 < L := (one_lt_div hp).mpr hP
  let g := radialPV L (fun x => Complex.besselJ 0 (↑(x*s) : ℂ)) hL (intervalIntegrable_shellJ₀ s hL)
  let h := radialPV L (fun x => (x : ℂ) * Complex.besselJ 1 (↑(x*s) : ℂ)) hL (intervalIntegrable_shellJ₁ s hL)
  let c := ((2 * Real.pi : ℝ) : ℂ) * momentumMeasurePrefactor ℏ / (v : ℂ) ^ 2
  have hshell : E ^ 2 - m ^ 2 ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2) := by
    rw [← ha]
    exact radialShell_interior hv hp hP
  let M := finiteCutoffRetardedRadialShellMoment v ℏ P (E ^ 2 - m ^ 2) hv hshell
  let M₀ := M _ (radialShellZeroth_regular v ℏ r hv hshell.1)
  let M₁ := M _ (radialShellFirst_regular v ℏ r hv hshell.1)
  have hM := finiteCutoffRetardedRadialShellMoment_pv v ℏ P p r hv hp hP (E ^ 2 - m ^ 2) ha
  have h₀ : M₀ = c * (g - Complex.I * Real.pi / 2 * u) := hM.1
  have h₁ : -Complex.I * ((ℏ * v : ℝ) : ℂ) * M₁ =
      Complex.I * b * c * (h - Complex.I * Real.pi / 2 * w) := by
    rw [show M₁ = -((p / ℏ : ℝ) : ℂ) * c * (h - Complex.I * Real.pi / 2 * w) from hM.2]
    unfold b
    push_cast
    have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp
  have j (n : ℕ) (x : ℝ) : conj (Complex.besselJ n x) = Complex.besselJ n x :=
    Complex.conj_eq_iff_re.mpr (besselJ_nat_ofReal_re n x)
  have hu : conj u = u := by simpa [u] using j 0 s
  have hw : conj w = w := by simpa [w] using j 1 s
  have ht : conj t = t := by simpa [t] using j 2 s
  have hg : conj g = g :=
    conj_radialPV hL (intervalIntegrable_shellJ₀ s hL) (fun x => by simpa using j 0 (x*s))
  have hh' : conj h = h := conj_radialPV hL (intervalIntegrable_shellJ₁ s hL) (fun x => by
    rw [map_mul, Complex.conj_ofReal]
    exact congrArg ((x : ℂ) * ·) (by simpa using j 1 (x*s)))
  have hreal := psi_real_part E m b c D u w t g h _hD (Complex.conj_ofReal _)
    (Complex.conj_ofReal _) (Complex.conj_ofReal _) (by simp [c, map_ofNat]) (by simp [D, map_ofNat]) hu hw ht hg hh'
  have hr : 2 * w = (s : ℂ) * (u + t) := by
    simpa [w, u, t] using besselJ_nat_recurrence 0 (s : ℂ)
  have htr := radialTrace_psi r (G .advanced) E m M₀
    (-Complex.I * ((ℏ * v : ℝ) : ℂ) * M₁) a U Y
  rw [hX, hY, show radialTrace .psi r (G .retarded) (G .advanced) _ _ = _ from htr]
  dsimp only at hreal ⊢
  rw [h₀, h₁, hreal, mixed_moment s L hL]
  exact normalize_psi e v m E ℏ p r hv hh hE ha w (u + t)
    ((w ^ 2 + u * (u - t)) * g + u * w * h) hr

/-- The Ψ conductivity of the Gaussian white-noise model vanishes in the same
order as X, as in [Ado et al., Eq. (17)](https://arxiv.org/pdf/1504.03658#page=5).
The real part of the retarded moment is retained throughout the finite-radius
calculation. No asymptotic boundary condition on a second-kind solution is needed. -/
theorem tendsto_gaussianCrossedPsi_ordered (e v m E ℏ : ℝ) [NeZero ℏ] (hv : v ≠ 0)
    (hh : 0 < ℏ) (hmetal : |m| < E) :
    Tendsto (fun q : ℝ × Ici (0 : ℝ) × Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .psi e v m E q.2.2.2 q.2.2.1 ℏ q.2.1 q.1
          (Set.mem_Ioi.mp q.2.2.2.property).ne' (Set.mem_Ioi.mp q.2.2.1.property).le q.2.1.property)
      (atTop.curry (atTop.curry (atBot.curry atBot))) (𝓝 0) := by
  letI : NeZero v := ⟨hv⟩
  letI : NeZero ℏ := ⟨hh.ne'⟩
  let p := √((E ^ 2 - m ^ 2) / v ^ 2)
  let k := p / ℏ
  let C : ℂ := -2 * (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
    (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)
  have hE := (abs_nonneg m).trans_lt hmetal
  have ha : 0 < E ^ 2 - m ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hp : 0 < p := Real.sqrt_pos.mpr (div_pos ha (sq_pos_of_ne_zero hv))
  let f (P s : ℝ) := radialPV (max 2 (P / p)) (mixedBesselKernel s)
    (one_lt_shellCutoff _) (intervalIntegrable_shellMixed s (one_lt_shellCutoff _))
  have _hi (R P : ℝ) : IntervalIntegrable (f P) volume 0 (k * R) :=
    intervalIntegrable_radialPV_mixed _ _ (one_lt_shellCutoff _)
  let F (R P : ℝ) := C * ∫ s in (0 : ℝ)..k * R, f P s
  have hk : 0 < k := div_pos hp hh
  have hpsq : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg ha.le (sq_nonneg v)), mul_div_cancel₀ _ (pow_ne_zero 2 hv)]
  have hR' : Tendsto (fun R : ℝ => k * R) atTop atTop := tendsto_id.const_mul_atTop hk
  have hP' : Tendsto (fun P => P / p) atTop atTop := by
    simpa only [id_eq, div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have hrescale : Tendsto (fun q : ℝ × ℝ => (k * q.1, q.2 / p))
      (atTop.curry atTop) (atTop.curry atTop) := by
    rw [tendsto_def]
    intro S hS
    rw [mem_curry_iff] at hS ⊢
    exact (hR'.eventually hS).mono fun _ h => hP'.eventually h
  have hlarge : Tendsto (fun q : ℝ × ℝ => F q.1 q.2) (atTop.curry atTop) (𝓝 0) := by
    have h := (tendsto_integral_mixedBesselKernel_pv.comp hrescale).const_mul C
    rwa [mul_zero] at h
  have hinner (R P : ℝ) (hR : 0 ≤ R) (hP : p < P) (hcut : 2 ≤ P / p) :
      Tendsto (fun q : Ioi (0 : ℝ) × Ioi (0 : ℝ) =>
        finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .psi e v m E q.2 q.1 ℏ P R
          (Set.mem_Ioi.mp q.2.property).ne' (Set.mem_Ioi.mp q.1.property).le (hp.trans hP).le)
        (atBot.curry atBot) (𝓝 (F R P)) := by
    have hinside : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2 := by
      rw [← hpsq]
      exact mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_ne_zero hv)
    obtain ⟨hiTrace, h⟩ := tendsto_crossed_radial .psi e v m E ℏ P R hv hh.ne' (hp.trans hP).le hR hmetal hinside
    have hcutEq (s : ℝ) : f P s = radialPV (P / p) (mixedBesselKernel s)
        ((one_lt_div hp).mpr hP) (intervalIntegrable_shellMixed s ((one_lt_div hp).mpr hP)) := by
      have he (a b : ℝ) (ha : 1 < a) (hb : 1 < b) (hab : a = b) :
          radialPV a (mixedBesselKernel s) ha (intervalIntegrable_shellMixed s ha) =
            radialPV b (mixedBesselKernel s) hb (intervalIntegrable_shellMixed s hb) := by
        subst b
        rfl
      exact he _ _ (one_lt_shellCutoff _) ((one_lt_div hp).mpr hP) (max_eq_right hcut)
    unfold F
    let G s := finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P
      ⟨radialShell_metallic hmetal, hinside⟩
    let J r := onShellRadialCurrent m E (v * p) (p * r / ℏ) ((abs_nonneg m).trans_lt hmetal)
    have heq : ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * (∫ r in (0 : ℝ)..R,
          radialTrace .psi r (G .retarded r) (G .advanced r) (J r 0) (J r 1)) =
        C * (∫ s in (0 : ℝ)..k * R, f P s) := by
      refine rescale_radial_integral hk.ne' hiTrace (_hi R P) ?_
      intro r _
      rw [show k * r = p * r / ℏ from div_mul_eq_mul_div p ℏ r]
      rw [hcutEq]
      exact clean_radialTrace_psi e v m E ℏ P p r hv hh hE hP hp hpsq
    rw [← heq]
    exact h
  rw [tendsto_def]
  intro S hS
  obtain ⟨U, hUS, hu, h0⟩ := mem_nhds_iff.mp hS
  have h := hlarge.eventually (hu.mem_nhds h0)
  rw [eventually_curry_iff] at h
  rw [mem_curry_iff]
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with R hr hR
  rw [eventually_curry_iff]
  have hc : Tendsto (Subtype.val : Ici (0 : ℝ) → ℝ) atTop atTop :=
    tendsto_Ici_atTop.mp tendsto_id
  filter_upwards [hc.eventually hr, hc.eventually (eventually_gt_atTop p),
    (hP'.comp hc).eventually (eventually_ge_atTop (2 : ℝ))] with P hf hP hcut
  exact (hinner R P hR hP hcut).eventually (mem_of_superset (hu.mem_nhds hf) hUS)

end
end QuantumTheory.Models.MassiveDirac
