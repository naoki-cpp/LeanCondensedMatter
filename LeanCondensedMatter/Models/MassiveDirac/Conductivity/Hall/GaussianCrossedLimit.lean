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
open Filter MeasureTheory QuantumTheory.Transport PolarRadialKernels
open scoped Topology ComplexConjugate Matrix.Norms.Elementwise

private def radialTrace (d : GaussianCrossedDiagram) (r : ℝ) (G A X Y : Matrix2) : ℂ :=
  let R := sigmaZ * G * sigmaZ
  let T := match d with
    | .x => Matrix.trace ((X * R * Y - Y * R * X) * (sigmaZ * A * sigmaZ))
    | .psi =>
      let a := Matrix.trace (X * R * G * (-(sigmaZ * Y * sigmaZ)) -
        Y * R * G * (-(sigmaZ * X * sigmaZ)))
      a + conj a
  (r : ℂ) * (T / 2)

private theorem continuous_radialTrace (d : GaussianCrossedDiagram) :
    Continuous (fun z : ℝ × Matrix2 × Matrix2 × Matrix2 × Matrix2 =>
      radialTrace d z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let Z := ℝ × Matrix2 × Matrix2 × Matrix2 × Matrix2
  have hG : Continuous (fun z : Z => z.2.1) := continuous_snd.fst
  have hA : Continuous (fun z : Z => z.2.2.1) := continuous_snd.snd.fst
  have hX : Continuous (fun z : Z => z.2.2.2.1) := continuous_snd.snd.snd.fst
  have hY : Continuous (fun z : Z => z.2.2.2.2) := continuous_snd.snd.snd.snd
  have hz {F : Z → Matrix2} (h : Continuous F) :
      Continuous (fun z => sigmaZ * F z * sigmaZ) :=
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
    (v m E η W ℏ P r : ℝ) :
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

private theorem continuous_shell_current (m E b k : ℝ) (i : Fin 2) :
    Continuous fun r => onShellRadialCurrent m E b (k * r) i := by
  have hJ (n : ℕ) : Continuous fun r : ℝ => Complex.besselJ n (↑(k * r) : ℂ) := by
    have hc : Continuous (fun x : ℝ => Complex.besselJ n x) :=
      continuous_iff_continuousAt.mpr fun x =>
        (BesselHypergeometric.besselJ_nat_hasDerivAt n (x : ℂ)).comp_ofReal.continuousAt
    exact hc.comp (continuous_const.mul continuous_id)
  have term (c : ℂ) (A : Matrix2) {f : ℝ → ℂ} (hf : Continuous f) :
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
      (term ((b : ℂ)^2) sigmaX ((hJ 0).sub (hJ 2)))).add
      (term (2 * Complex.I * b * m) sigmaZ (hJ 1))
  · exact term ((b : ℂ)^2) sigmaY ((hJ 0).add (hJ 2))

set_option maxHeartbeats 600000 in
-- Keep the compact bound and both ordered matrix limits in one dominated-convergence proof.
/-- Ordered clean limit of the canonical conductivity at fixed cutoffs, for both
topologies. Each of the two disorder correlators has been absorbed into a current. -/
private theorem tendsto_crossed_radial (d : GaussianCrossedDiagram) (e v m E ℏ P R : ℝ)
    (hv : v ≠ 0) (hh : ℏ ≠ 0) (hP : 0 ≤ P) (hR : 0 ≤ R) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let p := √((E ^ 2 - m ^ 2) / v ^ 2)
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G s := finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P
    let J r := onShellRadialCurrent m E (v * p) (p * r / ℏ)
    Tendsto (fun q : ℝ × ℝ =>
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        d e v m E q.2 q.1 ℏ P R) (l.curry l)
      (𝓝 (((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * ∫ r in (0 : ℝ)..R,
        radialTrace d r (G .retarded r) (G .advanced r) (J r 0) (J r 1))) := by
  intro p l G J
  let g (q : ℝ × ℝ) s := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix s v m E q.2 q.1 ℏ P
  let j (q : ℝ × ℝ) i r := (q.1 : ℂ) •
    finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock i v m E q.2 q.1 ℏ P r
  let U (q : ℝ × ℝ) (r : ℝ) := (r, g q .retarded r, g q .advanced r, j q 0 r, j q 1 r)
  let V (r : ℝ) := (r, G .retarded r, G .advanced r, J r 0, J r 1)
  let T (z : ℝ × Matrix2 × Matrix2 × Matrix2 × Matrix2) :=
    radialTrace d z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  have hT : Continuous T := continuous_radialTrace d
  have hG (s : SpectralSide) : Continuous (G s) := by
    apply continuous_iff_continuousAt.mpr
    intro r
    exact ((bounded_finiteCutoffBornDysonRadialGreen_ordered v m E ℏ P (|r| + 1)
      hv hh hP hmetal hcut).2 s).continuousAt
      (Icc_mem_nhds (by linarith [neg_abs_le r]) (by linarith [le_abs_self r]))
  have hJ (i : Fin 2) : Continuous fun r => J r i := by
    simpa only [J, div_mul_eq_mul_div] using continuous_shell_current m E (v * p) (p / ℏ) i
  have hV : Continuous V :=
    continuous_id.prodMk ((hG _).prodMk ((hG _).prodMk ((hJ 0).prodMk (hJ 1))))
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have hp : ∀ᶠ x : ℝ in l, 0 < x := self_mem_nhdsWithin
    exact (hp.prod_mk hp).filter_mono curry_le_prod
  have hc : ∀ᶠ q in l.curry l, Continuous (U q) := by
    filter_upwards [hpos] with q hq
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
  have hlim : Tendsto (fun q => ∫ r in (0 : ℝ)..R, T (U q r)) (l.curry l)
      (𝓝 (∫ r in (0 : ℝ)..R, T (V r))) := by
    simp only [intervalIntegral.integral_of_le hR]
    apply tendsto_integral_curry_of_norm_le_const l l _ _ (hT.comp hV).measurable C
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
  apply (hlim.const_mul ((ℏ * (e * v) ^ 2 : ℝ) : ℂ)).congr'
  filter_upwards [hpos] with q hq
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    d e v m E q.2 q.1 ℏ P R hq.2.ne' hq.1.le hP]
  have he (r : ℝ) : T (U q r) = _ := (weighted_trace_eq_radialTrace d v m E q.2 q.1 ℏ P r).symm
  simp_rw [he, intervalIntegral.integral_const_mul]
  unfold bastinStredaTraceConductivityPrefactor
  push_cast
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

private theorem radialTrace_x (r : ℝ) (E m g h z t a u w : ℂ) :
    radialTrace .x r
      ((E * g) • (1 : Matrix2) + z • sigmaX + (m * g) • sigmaZ)
      ((E * h) • (1 : Matrix2) + t • sigmaX + (m * h) • sigmaZ)
      ((a * E) • (1 : Matrix2) + u • sigmaX + (a * m) • sigmaZ)
      (w • sigmaY) =
    4 * Complex.I * E * m * a * w * (r * (g * t - h * z)) := by
  simp only [radialTrace, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp [sigmaX, sigmaY, sigmaZ, InternalSpace.pauliX, InternalSpace.pauliY, InternalSpace.pauliZ]
  ring

open BesselRadialMoments BesselHypergeometric

private theorem normalize_x (e v m E ℏ p : ℝ) (hv : v ≠ 0) (hh : 0 < ℏ)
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
  field_simp
  ring_nf
  simp [show Complex.I ^ 4 = 1 by norm_num [show (4 : ℕ) = 2 * 2 from rfl,
    pow_mul, Complex.I_sq]]

private theorem clean_radialTrace_x (e v m E ℏ P p r : ℝ)
    (hv : v ≠ 0) (hh : 0 < ℏ) (hE : 0 < E) (hP : 0 ≤ P) (hp : 0 < p) (hr : 0 ≤ r)
    (ha : v ^ 2 * p ^ 2 = E ^ 2 - m ^ 2) :
    let G s := finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P r
    let s := p * r / ℏ
    let J := onShellRadialCurrent m E (v * p) s
    ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * radialTrace .x r (G .retarded) (G .advanced) (J 0) (J 1) =
      (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) *
        (((p / ℏ : ℝ) : ℂ) * (Complex.besselJ 1 s * (Complex.besselJ 0 s + Complex.besselJ 2 s) *
          hankelShellProjection (P / p) s)) := by
  intro G s J
  let b := ((v * p : ℝ) : ℂ)
  let D := (E : ℂ) ^ 2 + 3 * (m : ℂ) ^ 2
  let a := 2 * Complex.I * b * Complex.besselJ 1 s / D
  let t := Complex.besselJ 0 s + Complex.besselJ 2 s
  let u := b ^ 2 * (Complex.besselJ 0 s - Complex.besselJ 2 s) / D
  let w := b ^ 2 * t / D
  have hX : J 0 = (a * E) • (1 : Matrix2) + u • sigmaX + (a * m) • sigmaZ := by
    simp only [J, onShellRadialCurrent, ite_true, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]
    dsimp only [a, b, u, D]
    congr 3 <;> ring
  have hY : J 1 = w • sigmaY := by
    simp only [J, onShellRadialCurrent, one_ne_zero, ite_false, Nat.cast_zero, Nat.cast_ofNat]
    rfl
  have hm := finiteCutoffRetardedRadialShellMoment_minor v ℏ P p r hv hh.ne' hP hp (by positivity)
  rw [ha] at hm
  let M := finiteCutoffRetardedRadialShellMoment v ℏ P (E ^ 2 - m ^ 2)
  let g := M (fun x => polarFourierAngularKernel 0 (√x / |v| * r / ℏ))
  let z := M (fun x => Complex.I * ((√x / |v| / ℏ : ℝ) : ℂ) *
    polarFourierAngularKernel 1 (√x / |v| * r / ℏ))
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
theorem tendsto_gaussianCrossedX_ordered (e v m E ℏ : ℝ) (hv : v ≠ 0)
    (hh : 0 < ℏ) (hmetal : |m| < E) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ × ℝ × ℝ =>
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m E q.2.2.2 q.2.2.1 ℏ q.2.1 q.1)
      (atTop.curry (atTop.curry (l.curry l)))
      (𝓝 (((4 * e ^ 2 / planckConstantFromReduced ℏ) *
        (E * m * (E ^ 2 - m ^ 2) / (E ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
  intro l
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
  have hlarge : Tendsto (fun R => C * ∫ s in (0 : ℝ)..k * R, g s) atTop (𝓝 C) := by
    have h := (tendsto_integral_besselJ_one_sq_div.comp (tendsto_id.const_mul_atTop hk)).const_mul
      (2 * C)
    rw [show 2 * C * (1 / 2) = C by ring] at h
    apply h.congr
    intro R
    simp only [Function.comp_apply, id_eq, besselJ_one_sq_div_eq_half_product, g,
      intervalIntegral.integral_div]
    ring
  apply hlarge.curry_nhds
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  have hg : Continuous g := by
    have hj (n : ℕ) : Continuous fun s : ℝ => Complex.besselJ n s :=
      continuous_iff_continuousAt.mpr fun x => (besselJ_nat_hasDerivAt n (x : ℂ)).comp_ofReal.continuousAt
    have hc := (hj 1).mul ((hj 0).add (hj 2))
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat] at hc
    exact hc
  have hL : Tendsto (fun P => P / p) atTop atTop := by
    simpa only [id_eq, div_eq_mul_inv] using tendsto_id.atTop_mul_const (inv_pos.mpr hp)
  have hcut := (tendsto_integral_mul_hankelShellProjection (k * R) (mul_nonneg hk.le hR)
    g (hg.intervalIntegrable _ _)).comp hL
  apply (hcut.const_mul C).curry_nhds
  filter_upwards [eventually_gt_atTop p] with P hP
  have hP' := hp.trans hP
  have hinside : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2 := by
    rw [← hpsq]
    exact mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_ne_zero hv)
  have h := tendsto_crossed_radial .x e v m E ℏ P R hv hh.ne' hP'.le hR hmetal hinside
  let f (s : ℝ) := g s * hankelShellProjection (P / p) s
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := R) f k
  rw [mul_zero, Complex.real_smul] at hs
  change Tendsto _ _ (𝓝 (C * ∫ s in (0 : ℝ)..k * R, f s))
  rw [← hs, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  let G s := finiteCutoffBornDysonRadialGreenCleanBoundary s v m E ℏ P
  let J r := onShellRadialCurrent m E (v * p) (p * r / ℏ)
  have heq : ((ℏ * (e * v) ^ 2 : ℝ) : ℂ) * (∫ r in (0 : ℝ)..R,
        radialTrace .x r (G .retarded r) (G .advanced r) (J r 0) (J r 1)) =
      (∫ r in (0 : ℝ)..R, C * ((k : ℂ) * f (k * r))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hR] at hr
    have hkr : k * r = p * r / ℏ := div_mul_eq_mul_div p ℏ r
    dsimp only
    rw [hkr]
    exact clean_radialTrace_x e v m E ℏ P p r hv hh hE hP'.le hp hr.1 hpsq
  rw [← heq]
  exact h

end
end QuantumTheory.Models.MassiveDirac
