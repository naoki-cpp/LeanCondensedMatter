import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.ShellSubtraction
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Conjugation
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Green
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryWeakDisorder
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option linter.style.header false

/-!
# Spectral boundary of the hard-cutoff radial Green generator

For each fixed real separation, take the external broadening to zero before the
disorder strength. The shell term carries the retarded or advanced imaginary sign; the
subtracted radial integral is regular, and retains its finite momentum cutoff.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section
open Filter MeasureTheory QuantumTheory.Transport PolarRadialKernels
open scoped ComplexConjugate

private theorem quadratic_pole_shift (e t j μ w : ℂ) :
    (e - w * μ * (e * j)) ^ 2 - (t + w * μ * (t * j)) ^ 2 - (e ^ 2 - t ^ 2) =
      w * (-2 * μ * j * (e ^ 2 + t ^ 2) + w * (μ * j) ^ 2 * (e ^ 2 - t ^ 2)) := by
  ring

private theorem eventually_pole_drift_le_sqrt
    (v m E hbar P : ℝ) (hv : v ≠ 0) (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l,
      ‖finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P -
        ((E ^ 2 - m ^ 2 : ℝ) : ℂ)‖ ≤ √q.1 := by
  intro l
  let μ := fullAngleMomentumMeasurePrefactor hbar
  let j := finiteCutoffContinuumBornDenominatorIntegralBoundaryValue .retarded v m E P
  let b (W : ℝ) : ℂ := -2 * (μ : ℂ) * j * ((E : ℂ) ^ 2 + (m : ℂ) ^ 2) +
    (W : ℂ) * ((μ : ℂ) * j) ^ 2 * ((E : ℂ) ^ 2 - (m : ℂ) ^ 2)
  let Db (W : ℝ) := finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    .retarded v m 0 E W hbar P
  have hDb (W : ℝ) : Db W - ((E ^ 2 - m ^ 2 : ℝ) : ℂ) = (W : ℂ) * b W := by
    simp only [Db, finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary, zero_pow (by decide : 2 ≠ 0),
      mul_zero, Complex.ofReal_zero, sub_zero, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_mul]
    exact quadratic_pole_shift E m j μ W
  have hcont : Continuous (fun W => √W * ‖b W‖) := Real.continuous_sqrt.mul
    (continuous_const.add ((Complex.continuous_ofReal.mul_const _).mul_const _)).norm
  have hlim : Tendsto (fun W => √W * ‖b W‖) l (nhds 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (show l ≤ nhds 0 from inf_le_left)
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds zero_lt_one)] with W hW hh
  have hpos : 0 < W := hW
  have hb : ‖Db W - ((E ^ 2 - m ^ 2 : ℝ) : ℂ)‖ < √W := by
    rw [hDb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    calc
      W * ‖b W‖ = √W * (√W * ‖b W‖) := by rw [← mul_assoc, Real.mul_self_sqrt hpos.le]
      _ < √W * 1 := mul_lt_mul_of_pos_left hh (Real.sqrt_pos.mpr hpos)
      _ = _ := mul_one _
  have h := tendsto_finiteCutoffContinuumBornDysonDenominator_broadening_zero
    .retarded v m 0 E W hbar P hv hmetal hcut
  exact ((h.sub_const ((E ^ 2 - m ^ 2 : ℝ) : ℂ)).norm.eventually (Iio_mem_nhds hb)).mono
    fun _ hη => le_of_lt hη

/-- The physical retarded radial moment of a test function of squared momentum, evaluated on the
clean shell. The regular integral uses the continuous divided difference at an interior shell. -/
def finiteCutoffRetardedRadialShellMoment (v hbar P a : ℝ) (F : ℝ → ℂ) : ℂ :=
  (momentumMeasurePrefactor hbar : ℂ) *
    (F a * (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
      Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a) Real.pi) -
    ∫ p in (0 : ℝ)..P, (p : ℂ) * dslope F a (v ^ 2 * p ^ 2))

private theorem tendsto_retarded_radial_moment
    (v m E hbar P : ℝ) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2)
    (F : ℝ → ℂ) (hF : Continuous F) (hdF : DifferentiableAt ℝ F (E ^ 2 - m ^ 2)) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => (momentumMeasurePrefactor hbar : ℂ) *
      ∫ p in (0 : ℝ)..P, (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ *
        F (v ^ 2 * p ^ 2)) (l.curry l)
      (nhds (finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2) F)) := by
  intro l
  let a := E ^ 2 - m ^ 2
  let z (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P
  let D (q : ℝ × ℝ) (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have heq (q : ℝ × ℝ) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator .retarded
      v m p 0 E q.2 q.1 hbar P = D q p := by simp [D, z, finiteCutoffContinuumBornDysonDenominator]
  have ha : 0 < a := by dsimp [a]; rw [← sq_abs m]; nlinarith [abs_nonneg m]
  obtain ⟨_, hd⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hv hh hP hmetal hcut
  have hz : Tendsto z (l.curry l) (nhds (a : ℂ)) := by
    simpa [z, finiteCutoffContinuumBornDysonDenominator, a] using
      (((hd .retarded).1.pow 2).sub ((hd .retarded).2.pow 2))
  have hs : ∀ᶠ q in l.curry l, 0 < (z q).im := by
    rw [eventually_curry_iff]
    have hshell := tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
      v m E hbar P hv hh hmetal hcut
    filter_upwards [tendsto_nhdsWithin_iff.mp hshell.2.1 |>.2] with W hW
    have h := tendsto_finiteCutoffContinuumBornDysonDenominator_broadening_zero
      .retarded v m 0 E W hbar P hv hmetal hcut
    exact (Complex.continuous_im.continuousAt.tendsto.comp h).eventually (Ioi_mem_nhds hW)
  let μ := fullAngleMomentumMeasurePrefactor hbar
  have hμ : 0 < μ := fullAngleMomentumMeasurePrefactor_pos hbar hh
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E hbar P hv hh hP hmetal hcut
  have hmass (q : ℝ × ℝ) : (finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 hbar P) / μ =
      q.1 * ∫ p in (0 : ℝ)..P, p / Complex.normSq (D q p) := by
    unfold finiteCutoffBornDysonWeightedShellMass weightedMomentumMeasurePrefactor
    simp_rw [heq]
    apply (div_eq_iff hμ.ne').mpr
    dsimp [μ, fullAngleMomentumMeasurePrefactor]
    ring
  have hM := ((hm.div_const μ).congr (fun q => hmass q)).isBoundedUnder_le
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l := tendsto_fst.mono_left curry_le_prod
  have hc : ∀ᶠ q in l.curry l, ‖z q - a‖ ≤ 1 * √q.1 := by
    simpa only [one_mul] using eventually_pole_drift_le_sqrt v m E hbar P hv hmetal hcut
  have hdsl : Continuous (dslope F a) := continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr ⟨hF.continuousOn, hdF⟩)
  let H (p : ℝ) := dslope F a (v ^ 2 * p ^ 2)
  have hH : Continuous H := hdsl.comp (by fun_prop)
  have hlim := RadialResolvent.tendsto_integral_radial_subtracted v P a z _ hv hP ha hcut hz
    true hs hw 1 hc hM (F a) H hH
  apply (hlim.const_mul (momentumMeasurePrefactor hbar : ℂ)).congr
  intro q
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p _
  have hsub := sub_smul_dslope F a (v ^ 2 * p ^ 2)
  rw [Complex.real_smul, Complex.ofReal_sub] at hsub
  change (p : ℂ) * (F a + _ * H p) * (D q p)⁻¹ = _
  rw [← heq, show (↑(v ^ 2 * p ^ 2 : ℝ) - (a : ℂ)) * H p = F (v ^ 2 * p ^ 2) - F a from hsub]
  ring

private theorem sqrt_squared_momentum (v p : ℝ) (hv : v ≠ 0) (hp : 0 ≤ p) :
    √(v ^ 2 * p ^ 2) / |v| = p := by
  rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq_eq_abs, Real.sqrt_sq hp,
    mul_div_cancel_left₀ p (abs_ne_zero.mpr hv)]

private theorem eventually_ordered_regulators_pos :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.2 ∧ 0 ≤ q.1 := by
  intro l
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact ⟨hη, hW.le⟩

/-- The fixed-radius retarded scalar generator in the ordered clean limit, at a finite
momentum cutoff. The subtracted kernel is the zeroth angular harmonic. -/
theorem tendsto_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
    (v m E hbar P r : ℝ) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
      .retarded v m E q.2 q.1 hbar P r) (l.curry l)
      (nhds (finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2)
        (fun x => polarFourierZerothAngularKernel (√x / |v| * r / hbar)))) := by
  intro l
  have ha : 0 < E ^ 2 - m ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hF := continuous_polarFourierZerothAngularKernel.comp
    (((Real.continuous_sqrt.div_const |v|).mul_const r).div_const hbar)
  have hdF :=
    (polarFourierZerothAngularKernel_hasDerivAt _).differentiableAt.comp (E ^ 2 - m ^ 2)
      ((((Real.hasDerivAt_sqrt ha.ne').differentiableAt.div_const |v|).mul_const r).div_const hbar)
  apply (tendsto_retarded_radial_moment v m E hbar P hv hh hP hmetal hcut _ hF hdF).congr
  intro q
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only [Function.comp_apply]
  rw [sqrt_squared_momentum v p hv ((Set.uIcc_of_le hP ▸ hp).1)]

/-- The ordered boundary of the radial derivative at fixed radius. Its numerator
is the first cosine harmonic with the Fourier chain-rule factor `i p/ℏ`; convergence
of the derivative is proved on its own, not inferred from pointwise convergence. -/
theorem tendsto_deriv_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
    (v m E hbar P r : ℝ) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let F := fun x : ℝ =>
      Complex.I * ((√x / |v| / hbar : ℝ) : ℂ) *
        polarFourierFirstCosineAngularKernel (√x / |v| * r / hbar)
    Tendsto (fun q : ℝ × ℝ => deriv
      (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator .retarded v m E q.2 q.1 hbar P) r)
        (l.curry l) (nhds (finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2) F)) := by
  intro l F
  have ha : 0 < E ^ 2 - m ^ 2 := by rw [← sq_abs m]; nlinarith [abs_nonneg m]
  have hcos : Differentiable ℝ polarFourierFirstCosineAngularKernel := fun x =>
    (polarFourierFirstCosineAngularKernel_hasDerivAt x).differentiableAt
  have hu : Continuous (fun x : ℝ => √x / |v|) := Real.continuous_sqrt.div_const _
  have hdu : DifferentiableAt ℝ (fun x : ℝ => √x / |v|) (E ^ 2 - m ^ 2) :=
    (Real.hasDerivAt_sqrt ha.ne').differentiableAt.div_const _
  have hF : Continuous F := (continuous_const.mul
      (Complex.continuous_ofReal.comp (hu.div_const hbar))).mul
    (hcos.continuous.comp ((hu.mul_const r).div_const hbar))
  have hdF : DifferentiableAt ℝ F (E ^ 2 - m ^ 2) :=
    ((Complex.ofRealCLM.differentiableAt.comp _ (hdu.div_const hbar)).const_mul Complex.I).mul ((hcos _).comp _ ((hdu.mul_const r).div_const hbar))
  apply (tendsto_retarded_radial_moment v m E hbar P hv hh hP hmetal hcut F hF hdF).congr'
  filter_upwards [eventually_ordered_regulators_pos] with q hq
  rw [(finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
      .retarded v m E q.2 q.1 hbar P r hq.1.ne' hq.2 hP).deriv]
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only [F]
  rw [sqrt_squared_momentum v p hv ((Set.uIcc_of_le hP ▸ hp).1)]

/-- The full radial clean boundary uses two physical Fourier moments. The advanced
moments conjugate the retarded moments, but the first Pauli component keeps its own
factor `-i ℏ v` and hence is **anti**-conjugate at the same signed radius. -/
def finiteCutoffBornDysonRadialGreenCleanBoundary
    (side : SpectralSide) (v m E hbar P r : ℝ) : Matrix2 :=
  let moment := finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2)
  let select (z : ℂ) := match side with
    | .retarded => z
    | .advanced => conj z
  let M₀ := select (moment (fun x => polarFourierZerothAngularKernel (√x / |v| * r / hbar)))
  let M₁ := select (moment (fun x =>
    Complex.I * ((√x / |v| / hbar : ℝ) : ℂ) *
      polarFourierFirstCosineAngularKernel (√x / |v| * r / hbar)))
  ((E : ℂ) * M₀) • (1 : Matrix2) +
    ((-Complex.I * (((hbar * v : ℝ) : ℂ))) * M₁) • InternalSpace.pauliX +
    ((m : ℂ) * M₀) • InternalSpace.pauliZ

/-- The actual two-by-two Green matrix on the signed radial axis converges for both
causal sides, with external broadening removed before disorder. Neither cutoff removal
nor an exchange of the radial derivative with a limit is assumed. -/
theorem tendsto_finiteCutoffBornDysonRadialRealSpaceGreenMatrix_ordered
    (side : SpectralSide) (v m E hbar P r : ℝ) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
      side v m E q.2 q.1 hbar P r) (l.curry l)
      (nhds (finiteCutoffBornDysonRadialGreenCleanBoundary side v m E hbar P r)) := by
  intro l
  let moment := finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2)
  let M₀ := moment (fun x => polarFourierZerothAngularKernel (√x / |v| * r / hbar))
  let M₁ := moment (fun x =>
    Complex.I * ((√x / |v| / hbar : ℝ) : ℂ) *
      polarFourierFirstCosineAngularKernel (√x / |v| * r / hbar))
  let select (z : ℂ) := match side with
    | .retarded => z
    | .advanced => conj z
  let G (s : SpectralSide) (q : ℝ × ℝ) :=
    finiteCutoffContinuumBornDysonRadialScalarGreenGenerator s v m E q.2 q.1 hbar P
  have hs : Tendsto (fun q => G side q r) (l.curry l) (nhds (select M₀)) := by
    have h : Tendsto (fun q => G .retarded q r) (l.curry l) (nhds M₀) :=
      tendsto_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered v m E hbar P r hv hh hP hmetal hcut
    cases side with
    | retarded => exact h
    | advanced =>
      apply (Complex.continuous_conj.continuousAt.tendsto.comp h).congr'
      filter_upwards [eventually_ordered_regulators_pos] with q hq
      exact finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_conj v m E q.2 q.1 hbar P r hq.1.ne'
  have hd : Tendsto (fun q => deriv (G side q) r) (l.curry l) (nhds (select M₁)) := by
    have h : Tendsto (fun q => deriv (G .retarded q) r) (l.curry l) (nhds M₁) :=
      tendsto_deriv_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered v m E hbar P r hv hh hP hmetal hcut
    cases side with
    | retarded => exact h
    | advanced =>
      apply (Complex.continuous_conj.continuousAt.tendsto.comp h).congr'
      filter_upwards [eventually_ordered_regulators_pos] with q hq
      exact (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_deriv_conj
        v m E q.2 q.1 hbar P r hq.1.ne').symm
  obtain ⟨_, heff⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hv hh hP hmetal hcut
  have h0 := ((heff side).1.mul hs).smul (tendsto_const_nhds (x := (1 : Matrix2)))
  have hx := (hd.const_mul (-Complex.I * (((hbar * v : ℝ) : ℂ)))).smul
    (tendsto_const_nhds (x := InternalSpace.pauliX))
  have hz := ((heff side).2.mul hs).smul (tendsto_const_nhds (x := InternalSpace.pauliZ))
  apply ((h0.add hx).add hz).congr'
  filter_upwards [eventually_ordered_regulators_pos] with q hq
  exact (finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_eq_scalarGenerator
    side v m E q.2 q.1 hbar P r hh hq.1.ne' hq.2 hP).symm

/-- The same ordered clean boundary at any fixed polar displacement, using the actual
two-dimensional Fourier Green function. The spin rotation is independent of both regulators. -/
theorem tendsto_finiteCutoffBornDysonRealSpaceGreenMatrix_polarPoint2D_ordered
    (side : SpectralSide) (v m E hbar P r θ : ℝ) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
      side v m E q.2 q.1 hbar P (polarPoint2D r θ)) (l.curry l)
      (nhds (InternalSpace.inPlaneSpinRotation θ *
        finiteCutoffBornDysonRadialGreenCleanBoundary side v m E hbar P r *
        InternalSpace.inPlaneSpinRotation (-θ))) := by
  intro l
  have h := tendsto_finiteCutoffBornDysonRadialRealSpaceGreenMatrix_ordered
    side v m E hbar P r hv hh hP hmetal hcut
  apply ((h.const_mul (InternalSpace.inPlaneSpinRotation θ)).mul_const
    (InternalSpace.inPlaneSpinRotation (-θ))).congr
  intro q
  exact (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_radial_spinRotation
    side v m E q.2 q.1 hbar P r θ).symm

end
end QuantumTheory.Models.MassiveDirac
