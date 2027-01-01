import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.ShellSubtraction
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Conjugation
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Green
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryWeakDisorder
import Mathlib.Analysis.Calculus.Deriv.Abs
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

open scoped NNReal

noncomputable section
open Filter MeasureTheory QuantumTheory.Transport PolarRadialKernels
open scoped ComplexConjugate Matrix.Norms.Operator

private theorem quadratic_pole_shift (e t j μ w : ℂ) :
    (e - w * μ * (e * j)) ^ 2 - (t + w * μ * (t * j)) ^ 2 - (e ^ 2 - t ^ 2) =
      w * (-2 * μ * j * (e ^ 2 + t ^ 2) + w * (μ * j) ^ 2 * (e ^ 2 - t ^ 2)) := by
  ring

private theorem eventually_pole_drift_le_sqrt
    (v m E hbar P : ℝ) [NeZero hbar] (hmetal : |m| < E)
    (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l,
      ‖finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P -
        ((E ^ 2 - m ^ 2 : ℝ) : ℂ)‖ ≤ √|q.1| := by
  have hv := velocity_ne_zero_of_cutoff hmetal hcut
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
  have hcont : Continuous (fun W => √|W| * ‖b W‖) := ((continuous_abs : Continuous (fun x : ℝ => |x|)).sqrt).mul
    (continuous_const.add ((Complex.continuous_ofReal.mul_const _).mul_const _)).norm
  have hlim : Tendsto (fun W => √|W| * ‖b W‖) l (nhds 0) := by
    simpa only [abs_zero, Real.sqrt_zero, zero_mul] using (hcont.continuousAt (x := 0)).tendsto.mono_left
      (show l ≤ nhds 0 from inf_le_left)
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (Iio_mem_nhds zero_lt_one)] with W hW hh
  have hpos : 0 < W := hW
  change √|W| * ‖b W‖ < 1 at hh
  rw [abs_of_pos hpos] at hh
  simp only [abs_of_pos hpos]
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

/-- Even extension of the radial square root from nonnegative squared momenta.
It gives continuous real-line test functions and agrees with the positive root near the shell. -/
def radialShellRoot (x : ℝ) : ℝ := √|x|

theorem continuous_radialShellRoot : Continuous radialShellRoot :=
  (continuous_abs : Continuous (fun x : ℝ => |x|)).sqrt

theorem differentiableAt_radialShellRoot {a : ℝ} (ha : 0 < a) :
    DifferentiableAt ℝ radialShellRoot a :=
  (hasDerivAt_abs_pos ha).differentiableAt.sqrt (abs_ne_zero.mpr ha.ne')

theorem radialShellRoot_sq (v x : ℝ) (hv : v ≠ 0) (hx : 0 ≤ x) :
    radialShellRoot (v ^ 2 * x ^ 2) / |v| = x := by
  rw [radialShellRoot, abs_of_nonneg (by positivity), Real.sqrt_mul (sq_nonneg v),
    Real.sqrt_sq_eq_abs, Real.sqrt_sq hx, mul_div_cancel_left₀ _ (abs_ne_zero.mpr hv)]

theorem radialShell_interior {v p P : ℝ} (hv : v ≠ 0) (hp : 0 < p) (hP : p < P) :
    v ^ 2 * p ^ 2 ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2) :=
  ⟨mul_pos (sq_pos_of_ne_zero hv) (sq_pos_of_pos hp),
    mul_lt_mul_of_pos_left (by nlinarith) (sq_pos_of_ne_zero hv)⟩

theorem radialShell_metallic {m E : ℝ} (h : |m| < E) : 0 < E ^ 2 - m ^ 2 := by
  rw [← sq_abs m]
  nlinarith [abs_nonneg m]

theorem radialShellZeroth_regular (v hbar r : ℝ) [_hbar : NeZero hbar] (hv : v ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    let F := fun x => polarFourierAngularKernel 0 (radialShellRoot x / |v| * r / hbar)
    Continuous F ∧ DifferentiableAt ℝ F a := by
  have _hne := abs_ne_zero.mpr hv
  exact ⟨(continuous_polarFourierAngularKernel 0).comp
    (((continuous_radialShellRoot.div_const |v|).mul_const r).div_const hbar),
    (polarFourierZerothAngularKernel_hasDerivAt _).differentiableAt.comp a
      ((((differentiableAt_radialShellRoot ha).div_const |v|).mul_const r).div_const hbar)⟩

theorem radialShellFirst_regular (v hbar r : ℝ) [_hbar : NeZero hbar] (hv : v ≠ 0)
    {a : ℝ} (ha : 0 < a) :
    let F := fun x => Complex.I * ((radialShellRoot x / |v| / hbar : ℝ) : ℂ) *
      polarFourierAngularKernel 1 (radialShellRoot x / |v| * r / hbar)
    Continuous F ∧ DifferentiableAt ℝ F a := by
  have _hne := abs_ne_zero.mpr hv
  have hu := continuous_radialShellRoot.div_const |v|
  have hdu := (differentiableAt_radialShellRoot ha).div_const |v|
  exact ⟨(continuous_const.mul (Complex.continuous_ofReal.comp (hu.div_const hbar))).mul
      ((continuous_polarFourierAngularKernel 1).comp ((hu.mul_const r).div_const hbar)),
    ((Complex.ofRealCLM.differentiableAt.comp _ (hdu.div_const hbar)).const_mul Complex.I).mul
      ((polarFourierFirstCosineAngularKernel_hasDerivAt _).differentiableAt.comp a
        ((hdu.mul_const r).div_const hbar))⟩

theorem intervalIntegrable_radialShellDifference (v a P : ℝ) (F : ℝ → ℂ)
    (hc : Continuous F) (hd : DifferentiableAt ℝ F a) :
    IntervalIntegrable (fun x => (x : ℂ) * dslope F a (v ^ 2 * x ^ 2)) volume 0 P := by
  have h : Continuous (dslope F a) := continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr ⟨hc.continuousOn, hd⟩)
  exact (Complex.continuous_ofReal.mul (h.comp (by fun_prop))).intervalIntegrable _ _

/-- The physical retarded radial moment of a test function of squared momentum, evaluated on the
clean shell. The regular integral uses the continuous divided difference at an interior shell. -/
def finiteCutoffRetardedRadialShellMoment (v hbar P a : ℝ) [NeZero hbar]
    (hv : v ≠ 0) (ha : a ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2))
    (F : ℝ → ℂ) (hF : Continuous F ∧ DifferentiableAt ℝ F a) : ℂ :=
  have _hv := mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv))
  have _ha := ha.1
  have _hb := sub_pos.mpr ha.2
  have _hi := intervalIntegrable_radialShellDifference v a P F hF.1 hF.2
  (momentumMeasurePrefactor hbar : ℂ) *
    (F a * (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
      Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a) Real.pi) -
    ∫ p in (0 : ℝ)..P, (p : ℂ) * dslope F a (v ^ 2 * p ^ 2))

private theorem eventually_ordered_regulators_pos :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.2 ∧ 0 ≤ q.1 := by
  intro l
  rw [eventually_curry_iff]
  filter_upwards [self_mem_nhdsWithin] with W (hW : 0 < W)
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact ⟨hη, hW.le⟩

private theorem eventually_retarded_denominator_ne_zero (v m E hbar P : ℝ) [NeZero hbar] (hP : 0 ≤ P) :
    ∀ᶠ q : ℝ × ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin (0 : ℝ) (Set.Ioi 0)),
      ∀ p : ℝ, finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P ≠ 0 :=
  eventually_ordered_regulators_pos.mono fun q hq p =>
    finiteCutoffContinuumBornDysonDenominator_ne_zero .retarded
      v m p 0 E q.2 q.1 hbar P hq.1.ne' hq.2 hP

private theorem eventually_integrable_retarded_moment (v m E hbar P : ℝ) [NeZero hbar]
    (hP : 0 ≤ P) (F : ℝ → ℂ) (hF : Continuous F) :
    have _hne := eventually_retarded_denominator_ne_zero v m E hbar P hP
    ∀ᶠ q : ℝ × ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin (0 : ℝ) (Set.Ioi 0)),
      IntervalIntegrable (fun p : ℝ => (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ * F p)
        volume 0 P := by
  intro hne
  refine eventually_ordered_regulators_pos.mono ?_
  intro q hq
  have hη : q.2 ≠ 0 := hq.1.ne'
  have hW : 0 ≤ q.1 := hq.2
  have hi := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial .retarded
    v m E q.2 q.1 hbar P hη hW hP
  exact ((Complex.continuous_ofReal.mul hi).mul hF).intervalIntegrable _ _

private theorem eventually_retarded_shift_ne_zero (v m E hbar P : ℝ) [NeZero hbar] (hP : 0 ≤ P) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ p : ℝ,
      finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P -
        ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 := by
  intro l
  have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
  filter_upwards [(h.prod_mk h).filter_mono curry_le_prod] with q hq p
  simpa [finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator] using
    finiteCutoffContinuumBornDysonDenominator_ne_zero .retarded v m p 0 E q.2 q.1 hbar P hq.2.ne' hq.1.le hP

private theorem radial_mass_regular (v P : ℝ) (z : ℂ)
    (hne : ∀ p : ℝ, z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    IntervalIntegrable (fun p : ℝ => p / Complex.normSq (z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)))
      volume 0 P := by
  have hc : Continuous (fun p : ℝ => z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact (continuous_id.div (Complex.continuous_normSq.comp hc)
    (fun p => (Complex.normSq_pos.mpr (hne p)).ne')).intervalIntegrable _ _

private theorem eventually_radial_mass_regular {Q : Type*} {l : Filter Q}
    (v P : ℝ) (z : Q → ℂ) (hne : ∀ᶠ q in l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    ∀ᶠ q in l, IntervalIntegrable
      (fun p : ℝ => p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) volume 0 P :=
  hne.mono fun q hq => radial_mass_regular v P (z q) hq

private theorem retarded_radial_uniform_shell_data (v m E hbar : ℝ) (P : ℝ≥0) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let a := E ^ 2 - m ^ 2
    let z (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P
    have _hne : ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
      eventually_retarded_shift_ne_zero v m E hbar P P.property
    have _hi := eventually_radial_mass_regular v P z _hne
    0 < a ∧ Tendsto z (l.curry l) (nhds (a : ℂ)) ∧
      (∀ᶠ q in l.curry l, 0 < (z q).im) ∧ Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l ∧
      (∀ᶠ q in l.curry l, ‖z q - a‖ ≤ 1 * √|q.1|) ∧
      (l.curry l).IsBoundedUnder (· ≤ ·) (fun q => q.1 *
        ∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) := by
  have hv := velocity_ne_zero_of_cutoff hmetal hcut
  letI : NeZero v := ⟨hv⟩
  intro l a z hneShift hiShift
  let D (q : ℝ × ℝ) (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have heq (q : ℝ × ℝ) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator .retarded
      v m p 0 E q.2 q.1 hbar P = D q p := by
        simp [D, z, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator]
  have ha : 0 < a := radialShell_metallic hmetal
  obtain ⟨_, hd⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hmetal hcut
  have hz : Tendsto z (l.curry l) (nhds (a : ℂ)) := by
    simpa [z, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator, a] using
      (((hd .retarded).1.pow 2).sub ((hd .retarded).2.pow 2))
  have hs : ∀ᶠ q in l.curry l, 0 < (z q).im := by
    rw [eventually_curry_iff]
    have hshell := tendsto_finiteCutoffContinuumBornDysonBoundarySpectralShell_disorder_zero
      v m E hbar P hv hmetal hcut
    filter_upwards [tendsto_nhdsWithin_iff.mp hshell.2.1 |>.2] with W hW
    have h := tendsto_finiteCutoffContinuumBornDysonDenominator_broadening_zero
      .retarded v m 0 E W hbar P hv hmetal hcut
    exact (Complex.continuous_im.continuousAt.tendsto.comp h).eventually (Ioi_mem_nhds hW)
  let μ := fullAngleMomentumMeasurePrefactor hbar
  have hμ : 0 < μ := fullAngleMomentumMeasurePrefactor_pos hbar
  have hm := tendsto_finiteCutoffBornDysonWeightedShellMass_ordered v m E hbar P hmetal hcut
  have hmass (q : ℝ × ℝ) (hq : 0 < q.1 ∧ 0 < q.2) (hd : ∀ p, D q p ≠ 0)
      (_hi : IntervalIntegrable (fun p => p / Complex.normSq (D q p)) volume 0 P) :
      (finiteCutoffBornDysonWeightedShellMass v m E q.2 q.1 hbar P) / μ =
      q.1 * ∫ p in (0 : ℝ)..P, p / Complex.normSq (D q p) := by
    have _hn (p : ℝ) := (Complex.normSq_pos.mpr (hd p)).ne'
    have _hd (p : ℝ) : Complex.normSq (finiteCutoffContinuumBornDysonDenominator
        .retarded v m p 0 E q.2 q.1 hbar P) ≠ 0 := by rw [heq]; exact _hn p
    have _hi' : IntervalIntegrable (fun p : ℝ => p / Complex.normSq
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)) volume 0 P := by
      simpa only [heq] using _hi
    rw [finiteCutoffBornDysonWeightedShellMass, ite_eq_left hq.2.ne', ite_eq_left hq.1.le, ite_eq_left (show 0 ≤ (P : ℝ) from P.property)]
    unfold weightedMomentumMeasurePrefactor
    simp_rw [heq]
    apply (div_eq_iff hμ.ne').mpr
    dsimp [μ, fullAngleMomentumMeasurePrefactor]
    ring
  have hpos : ∀ᶠ q : ℝ × ℝ in l.curry l, 0 < q.1 ∧ 0 < q.2 := by
    have h : ∀ᶠ t : ℝ in l, 0 < t := self_mem_nhdsWithin
    exact (h.prod_mk h).filter_mono curry_le_prod
  have hM := ((hm.div_const μ).congr' ((hpos.and hneShift).mono fun q hq =>
    hmass q hq.1 hq.2 (radial_mass_regular v P (z q) hq.2))).isBoundedUnder_le
  have hw : Tendsto (fun q : ℝ × ℝ => q.1) (l.curry l) l := tendsto_fst.mono_left curry_le_prod
  have hc : ∀ᶠ q in l.curry l, ‖z q - a‖ ≤ 1 * √|q.1| := by
    simpa only [one_mul] using eventually_pole_drift_le_sqrt v m E hbar P hmetal hcut
  exact ⟨ha, hz, hs, hw, hc, hM⟩

private theorem intervalIntegrable_radial_subtracted (v P a : ℝ) (z c : ℂ) (H : ℝ → ℂ)
    (hne : ∀ p : ℝ, z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) (hH : Continuous H) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (c + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) *
      H p) * (z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) volume 0 P := by
  have hc : Continuous (fun p : ℝ => z - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  exact ((Complex.continuous_ofReal.mul (continuous_const.add
    (Continuous.mul (by fun_prop) hH))).mul (hc.inv₀ hne)).intervalIntegrable _ _

private theorem tendsto_retarded_radial_moment
    (v m E hbar : ℝ) (P : ℝ≥0) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2)
    (F : ℝ → ℂ) (hF : Continuous F) (hdF : DifferentiableAt ℝ F (E ^ 2 - m ^ 2)) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    have _hreg := eventually_retarded_denominator_ne_zero v m E hbar P P.property
    have _hfc : Continuous (fun p : ℝ => F (v ^ 2 * p ^ 2)) := hF.comp (by fun_prop)
    have _hint := eventually_integrable_retarded_moment v m E hbar P P.property _ _hfc
    Tendsto (fun q : ℝ × ℝ => (momentumMeasurePrefactor hbar : ℂ) *
      ∫ p in (0 : ℝ)..P, (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ *
        F (v ^ 2 * p ^ 2)) (l.curry l)
      (nhds (finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2) hv
        ⟨radialShell_metallic hmetal, hcut⟩ F ⟨hF, hdF⟩)) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l hreg hfc hint
  let a := E ^ 2 - m ^ 2
  let z (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P
  let D (q : ℝ × ℝ) (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have heq (q : ℝ × ℝ) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator .retarded
      v m p 0 E q.2 q.1 hbar P = D q p := by
        simp [D, z, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator]
  have hne : ∀ᶠ q in l.curry l, ∀ p, D q p ≠ 0 :=
    eventually_retarded_shift_ne_zero v m E hbar P P.property
  have _hmi := eventually_radial_mass_regular v P z hne
  obtain ⟨ha, hz, hs, hw, hbound, hM⟩ :=
    retarded_radial_uniform_shell_data v m E hbar P hmetal hcut
  have hc : ∀ᶠ q in l.curry l, ‖z q - a‖ ≤ 1 * √q.1 := by
    refine (hbound.and (tendsto_nhdsWithin_iff.mp hw).2).mono ?_
    intro q hq
    have hpos : 0 < q.1 := hq.2
    simpa only [abs_of_pos hpos] using hq.1
  have hdsl : Continuous (dslope F a) := continuousOn_univ.mp
    ((continuousOn_dslope Filter.univ_mem).mpr ⟨hF.continuousOn, hdF⟩)
  let H (p : ℝ) := dslope F a (v ^ 2 * p ^ 2)
  have hH : Continuous H := hdsl.comp (by fun_prop)
  have _hsub := hne.mono fun q hq =>
    intervalIntegrable_radial_subtracted v P a (z q) (F a) H hq hH
  have hlim := RadialResolvent.tendsto_integral_radial_subtracted v P a z _ hv P.property ha hcut hz
    true hs hw 1 hc hM (F a) H hH
  apply (hlim.const_mul (momentumMeasurePrefactor hbar : ℂ)).congr'
  refine hne.mono ?_
  intro q hq
  have _hn (p : ℝ) : finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 E q.2 q.1 hbar P ≠ 0 := by rw [heq]; exact hq p
  have _hleft := intervalIntegrable_radial_subtracted v P a (z q) (F a) H hq hH
  have hcD : Continuous (fun p : ℝ => D q p) := by unfold D; fun_prop
  have _hright : IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ *
        F (v ^ 2 * p ^ 2)) volume 0 P := by
    simp_rw [heq]
    exact ((Complex.continuous_ofReal.mul (hcD.inv₀ hq)).mul hfc).intervalIntegrable _ _
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p _
  have hsub := sub_smul_dslope F a (v ^ 2 * p ^ 2)
  rw [Complex.real_smul, Complex.ofReal_sub] at hsub
  change (p : ℂ) * (F a + _ * H p) * (D q p)⁻¹ = _
  rw [← heq, show (↑(v ^ 2 * p ^ 2 : ℝ) - (a : ℂ)) * H p = F (v ^ 2 * p ^ 2) - F a from hsub]
  ring

private theorem eventually_differentiable_radial_generator (v m E hbar P : ℝ) [_hbar_ne : NeZero hbar] (hP : 0 ≤ P) :
    ∀ᶠ q : ℝ × ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin (0 : ℝ) (Set.Ioi 0)), ∀ (s : SpectralSide) (r : ℝ), DifferentiableAt ℝ
      (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator s v m E q.2 q.1 hbar P) r := by
  filter_upwards [eventually_ordered_regulators_pos] with q hq s r
  exact differentiableAt_bornDysonRadialGenerator s v m E q.2 q.1 hbar P r hq.1.ne' hq.2 hP

/-- The fixed-radius retarded scalar generator in the ordered clean limit, at a finite
momentum cutoff. The subtracted kernel is the zeroth angular harmonic. -/
theorem tendsto_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
    (v m E hbar : ℝ) (P : ℝ≥0) (r : ℝ) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
      .retarded v m E q.2 q.1 hbar P r) (l.curry l)
      (nhds (finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2) hv
        ⟨radialShell_metallic hmetal, hcut⟩ _
        (radialShellZeroth_regular v hbar r hv (radialShell_metallic hmetal)))) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l
  have ha := radialShell_metallic hmetal
  let F := fun x => polarFourierAngularKernel 0 (radialShellRoot x / |v| * r / hbar)
  obtain ⟨hF, hdF⟩ := radialShellZeroth_regular v hbar r hv ha
  have _hne := eventually_retarded_denominator_ne_zero v m E hbar P P.property
  have _hi := eventually_integrable_retarded_moment v m E hbar P P.property
    (fun p => F (v ^ 2 * p ^ 2)) (hF.comp (by fun_prop))
  apply (tendsto_retarded_radial_moment v m E hbar P hmetal hcut _ hF hdF).congr'
  refine eventually_ordered_regulators_pos.mono ?_
  intro q hq
  have _hn (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    .retarded v m p 0 E q.2 q.1 hbar P hq.1.ne' hq.2 P.property
  have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    .retarded v m E q.2 q.1 hbar P hq.1.ne' hq.2 P.property
  have hf : Continuous (fun p : ℝ => F (v ^ 2 * p ^ 2)) := hF.comp (by fun_prop)
  have _hint := ((Complex.continuous_ofReal.mul hc).mul hf).intervalIntegrable (μ := volume) 0 P
  have _hgen := (continuous_bornDysonRadialGeneratorIntegrand
    .retarded v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property).intervalIntegrable (μ := volume) 0 P
  simp only [finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
    bornDysonRadialGenerator, radialGreenGenerator,
    dite_eq_left hq.1.ne', dite_eq_left hq.2, dite_eq_left (show 0 ≤ (P : ℝ) from P.property)]
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only [Function.comp_apply]
  rw [radialShellRoot_sq v p hv ((Set.uIcc_of_le P.property ▸ hp).1)]

/-- The ordered boundary of the radial derivative at fixed radius. Its numerator
is the first cosine harmonic with the Fourier chain-rule factor `i p/ℏ`; convergence
of the derivative is proved on its own, not inferred from pointwise convergence. -/
theorem tendsto_deriv_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
    (v m E hbar : ℝ) (P : ℝ≥0) (r : ℝ) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let F := fun x : ℝ =>
      Complex.I * ((radialShellRoot x / |v| / hbar : ℝ) : ℂ) *
        polarFourierAngularKernel 1 (radialShellRoot x / |v| * r / hbar)
    have _hd := eventually_differentiable_radial_generator v m E hbar P P.property
    Tendsto (fun q : ℝ × ℝ => deriv
      (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator .retarded v m E q.2 q.1 hbar P) r)
        (l.curry l) (nhds (finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2) hv
          ⟨radialShell_metallic hmetal, hcut⟩ F
          (radialShellFirst_regular v hbar r hv (radialShell_metallic hmetal)))) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l F hreg
  have ha := radialShell_metallic hmetal
  obtain ⟨hF, hdF⟩ := radialShellFirst_regular v hbar r hv ha
  have _hne := eventually_retarded_denominator_ne_zero v m E hbar P P.property
  have _hi := eventually_integrable_retarded_moment v m E hbar P P.property
    (fun p => F (v ^ 2 * p ^ 2)) (hF.comp (by fun_prop))
  apply (tendsto_retarded_radial_moment v m E hbar P hmetal hcut F hF hdF).congr'
  refine eventually_ordered_regulators_pos.mono ?_
  intro q hq
  have _hn (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    .retarded v m p 0 E q.2 q.1 hbar P hq.1.ne' hq.2 P.property
  have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
    .retarded v m E q.2 q.1 hbar P hq.1.ne' hq.2 P.property
  have hf : Continuous (fun p : ℝ => F (v ^ 2 * p ^ 2)) := hF.comp (by fun_prop)
  have _hint := ((Complex.continuous_ofReal.mul hc).mul hf).intervalIntegrable (μ := volume) 0 P
  have _hd := differentiableAt_bornDysonRadialGenerator
    .retarded v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property
  have _hi' := intervalIntegrable_bornDysonRadialGeneratorDeriv
    .retarded v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property
  dsimp only
  rw [(finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt
      .retarded v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property).deriv]
  apply congrArg (_ * ·)
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only [F]
  rw [radialShellRoot_sq v p hv ((Set.uIcc_of_le P.property ▸ hp).1)]

/-- The full radial clean boundary uses two physical Fourier moments. The advanced
moments conjugate the retarded moments, but the first Pauli component keeps its own
factor `-i ℏ v` and hence is **anti**-conjugate at the same signed radius. -/
def finiteCutoffBornDysonRadialGreenCleanBoundary
    (side : SpectralSide) (v m E hbar : ℝ) [_hv_ne : NeZero v] [_hbar_ne : NeZero hbar]
    (P : ℝ) (hshell : E ^ 2 - m ^ 2 ∈ Set.Ioo (0 : ℝ) (v ^ 2 * P ^ 2))
    (r : ℝ) : InternalSpace.PauliMatrix :=
  let moment := finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2)
    (NeZero.ne v) hshell
  let select (z : ℂ) := match side with
    | .retarded => z
    | .advanced => conj z
  let M₀ := select (moment _ (radialShellZeroth_regular v hbar r (NeZero.ne v) hshell.1))
  let M₁ := select (moment _ (radialShellFirst_regular v hbar r (NeZero.ne v) hshell.1))
  ((E : ℂ) * M₀) • (1 : InternalSpace.PauliMatrix) +
    ((-Complex.I * (((hbar * v : ℝ) : ℂ))) * M₁) • InternalSpace.pauliX +
    ((m : ℂ) * M₀) • InternalSpace.pauliZ

/-- The actual two-by-two Green matrix on the signed radial axis converges for both
causal sides, with external broadening removed before disorder. Neither cutoff removal
nor an exchange of the radial derivative with a limit is assumed. -/
theorem tendsto_finiteCutoffBornDysonRadialRealSpaceGreenMatrix_ordered
    (side : SpectralSide) (v m E hbar : ℝ) (P : ℝ≥0) (r : ℝ) (hh : hbar ≠ 0)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix (_hbar_ne := ⟨hh⟩)
      side v m E q.2 q.1 hbar P r) (l.curry l)
      (nhds (finiteCutoffBornDysonRadialGreenCleanBoundary
        (_hv_ne := ⟨hv⟩) (_hbar_ne := ⟨hh⟩) side v m E hbar P ⟨radialShell_metallic hmetal, hcut⟩ r)) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  letI : NeZero hbar := ⟨hh⟩
  intro l
  let moment := finiteCutoffRetardedRadialShellMoment v hbar P (E ^ 2 - m ^ 2)
    hv ⟨radialShell_metallic hmetal, hcut⟩
  let M₀ := moment _ (radialShellZeroth_regular v hbar r hv (radialShell_metallic hmetal))
  let M₁ := moment _ (radialShellFirst_regular v hbar r hv (radialShell_metallic hmetal))
  let select (z : ℂ) := match side with
    | .retarded => z
    | .advanced => conj z
  let G (s : SpectralSide) (q : ℝ × ℝ) :=
    finiteCutoffContinuumBornDysonRadialScalarGreenGenerator s v m E q.2 q.1 hbar P
  have hs : Tendsto (fun q => G side q r) (l.curry l) (nhds (select M₀)) := by
    have h : Tendsto (fun q => G .retarded q r) (l.curry l) (nhds M₀) :=
      tendsto_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered v m E hbar P r hmetal hcut
    cases side with
    | retarded => exact h
    | advanced =>
      apply (Complex.continuous_conj.continuousAt.tendsto.comp h).congr'
      refine eventually_ordered_regulators_pos.mono ?_
      intro q hq
      exact finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_conj v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property
  have _hd : ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ s r, DifferentiableAt ℝ (G s q) r :=
    eventually_differentiable_radial_generator v m E hbar P P.property
  have hd : Tendsto (fun q => deriv (G side q) r) (l.curry l) (nhds (select M₁)) := by
    have h : Tendsto (fun q => deriv (G .retarded q) r) (l.curry l) (nhds M₁) :=
      tendsto_deriv_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered v m E hbar P r hmetal hcut
    cases side with
    | retarded => exact h
    | advanced =>
      apply (Complex.continuous_conj.continuousAt.tendsto.comp h).congr'
      refine eventually_ordered_regulators_pos.mono ?_
      intro q hq
      have _hdq (s : SpectralSide) := differentiableAt_bornDysonRadialGenerator
        s v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property
      exact (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_deriv_conj
        v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property).symm
  obtain ⟨_, heff⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hmetal hcut
  have h0 := ((heff side).1.mul hs).smul (tendsto_const_nhds (x := (1 : InternalSpace.PauliMatrix)))
  have hx := (hd.const_mul (-Complex.I * (((hbar * v : ℝ) : ℂ)))).smul
    (tendsto_const_nhds (x := InternalSpace.pauliX))
  have hz := ((heff side).2.mul hs).smul (tendsto_const_nhds (x := InternalSpace.pauliZ))
  apply ((h0.add hx).add hz).congr'
  refine eventually_ordered_regulators_pos.mono ?_
  intro q hq
  exact (finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_eq_scalarGenerator
    side v m E q.2 q.1 hbar P r hq.1.ne' hq.2 P.property).symm

/-- The same ordered clean boundary at any fixed polar displacement, using the actual
two-dimensional Fourier Green function. The spin rotation is independent of both regulators. -/
theorem tendsto_finiteCutoffBornDysonRealSpaceGreenMatrix_polarPoint2D_ordered
    (side : SpectralSide) (v m E hbar : ℝ) (P : ℝ≥0) (r θ : ℝ) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRealSpaceGreenMatrix
      side v m E q.2 q.1 hbar P (polarPoint2D r θ)) (l.curry l)
      (nhds (InternalSpace.inPlaneSpinRotation θ *
        finiteCutoffBornDysonRadialGreenCleanBoundary
          (_hv_ne := ⟨hv⟩) side v m E hbar P ⟨radialShell_metallic hmetal, hcut⟩ r *
        InternalSpace.inPlaneSpinRotation (-θ))) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  intro l
  have h := tendsto_finiteCutoffBornDysonRadialRealSpaceGreenMatrix_ordered
    side v m E hbar P r (NeZero.ne hbar) hmetal hcut
  apply ((h.const_mul (InternalSpace.inPlaneSpinRotation θ)).mul_const
    (InternalSpace.inPlaneSpinRotation (-θ))).congr
  intro q
  exact (finiteCutoffContinuumBornDysonRealSpaceGreenMatrix_polarPoint2D_eq_radial_spinRotation
    side v m E q.2 q.1 hbar P r θ).symm

/-- Removing the simple pole leaves a continuous quotient in the actual momentum variable.
The integral of the momentum derivative supplies its value on the shell. -/
private def radialShellDifference (v p₀ : ℝ) (_hv : v ≠ 0) (_hp₀ : 0 < p₀) (dF : ℝ × ℝ → ℂ)
    (hdF : Continuous dF) (r p : ℝ) : ℂ :=
  have hc : Continuous (fun t : ℝ => dF (r, p₀ + t * (p - p₀))) := hdF.comp (by fun_prop)
  have _hi := hc.intervalIntegrable (μ := volume) 0 1
  have _hn := mul_ne_zero (pow_ne_zero 2 _hv) (add_pos_of_nonneg_of_pos (abs_nonneg p) _hp₀).ne'
  (∫ t in (0 : ℝ)..1, dF (r, p₀ + t * (p - p₀))) / ((v ^ 2 * (|p| + p₀) : ℝ) : ℂ)

private theorem continuous_radialShellDifference (v p₀ : ℝ) (hv : v ≠ 0) (hp₀ : 0 < p₀)
    (dF : ℝ × ℝ → ℂ) (hdF : Continuous dF) :
    Continuous (fun z : ℝ × ℝ => radialShellDifference v p₀ hv hp₀ dF hdF z.1 z.2) := by
  have hc : Continuous (fun z : (ℝ × ℝ) × ℝ =>
      dF (z.1.1, p₀ + z.2 * (z.1.2 - p₀))) := hdF.comp (by fun_prop)
  have hn := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun z : ℝ × ℝ => fun t : ℝ => dF (z.1, p₀ + t * (z.2 - p₀))) hc 0 1
  have hd : Continuous (fun z : ℝ × ℝ => ((v ^ 2 * (|z.2| + p₀) : ℝ) : ℂ)) := by fun_prop
  exact hn.div hd (fun z => Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hv)
    (add_pos_of_nonneg_of_pos (abs_nonneg _) hp₀).ne'))

private theorem radialShellDifference_eq (v a p₀ : ℝ) (hv : v ≠ 0) (hp₀ : 0 < p₀)
    (ha : v ^ 2 * p₀ ^ 2 = a) (F dF : ℝ × ℝ → ℂ) (hdF : Continuous dF)
    (hd : ∀ r p, HasDerivAt (fun t => F (r, t)) (dF (r, p)) p)
    (r p : ℝ) (hp : 0 ≤ p) :
    F (r, p) = F (r, p₀) +
      ((((v ^ 2 * p ^ 2 : ℝ) : ℂ)) - a) * radialShellDifference v p₀ hv hp₀ dF hdF r p := by
  have hder (t : ℝ) : HasDerivAt (fun u => F (r, p₀ + u * (p - p₀)))
      ((p - p₀) • dF (r, p₀ + t * (p - p₀))) t := by
    have h := (hd r (p₀ + t * (p - p₀))).scomp t
      (((hasDerivAt_id' t).mul_const (p - p₀)).const_add p₀)
    simpa only [id, one_mul, Function.comp_def] using h
  have hh : Continuous (fun t : ℝ => dF (r, p₀ + t * (p - p₀))) := hdF.comp (by fun_prop)
  have hin : Continuous (fun t : ℝ => (p - p₀) • dF (r, p₀ + t * (p - p₀))) := hh.const_smul (p - p₀)
  have hint := hin.intervalIntegrable (μ := volume) 0 1
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t) hint
  have hp1 : p₀ + (p - p₀) = p := by ring
  simp only [zero_mul, add_zero, one_mul, hp1, Complex.real_smul] at h
  rw [intervalIntegral.integral_const_mul] at h
  have hg : (v ^ 2 * (p + p₀) : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hv) (add_pos_of_nonneg_of_pos hp hp₀).ne'
  have hpoly : ((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a =
      ((p - p₀ : ℝ) : ℂ) * ((v ^ 2 * (p + p₀) : ℝ) : ℂ) := by
    rw [← ha]
    push_cast
    ring
  have _hden := mul_ne_zero (pow_ne_zero 2 hv) (add_pos_of_nonneg_of_pos (abs_nonneg p) hp₀).ne'
  rw [radialShellDifference, abs_of_nonneg hp, hpoly, mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hg)]
  exact (eq_add_of_sub_eq h.symm).trans (add_comm _ _)

private def retardedLogMoment (v P a : ℝ) (hv : v ≠ 0) (_ha : 0 < a)
    (hcut : a < v ^ 2 * P ^ 2) : ℂ :=
  have _hv := mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hv))
  have _hb := sub_pos.mpr hcut
  (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹)) * Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a) Real.pi

private theorem continuous_radial_family_slice (H : ℝ → ℝ → ℂ)
    (hH : Continuous (Function.uncurry H)) (r : ℝ) : Continuous (H r) := by
  have hpair : Continuous (fun p : ℝ => (r, p)) := continuous_const.prodMk continuous_id
  change Continuous ((Function.uncurry H) ∘ (fun p : ℝ => (r, p)))
  exact hH.comp hpair

private def subtractedRadialBoundary (v P a : ℝ) (hv : v ≠ 0) (ha : 0 < a)
    (hcut : a < v ^ 2 * P ^ 2) (f₀ : ℝ → ℂ) (H : ℝ → ℝ → ℂ)
    (hH : Continuous (Function.uncurry H)) (r : ℝ) : ℂ :=
  have hc : Continuous (fun p : ℝ => (p : ℂ) * H r p) :=
    Complex.continuous_ofReal.mul (continuous_radial_family_slice H hH r)
  have _hi := hc.intervalIntegrable (μ := volume) 0 P
  f₀ r * retardedLogMoment v P a hv ha hcut - ∫ p in (0 : ℝ)..P, (p : ℂ) * H r p

private theorem continuous_subtractedRadialBoundary (v P a : ℝ) (hv : v ≠ 0)
    (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2) (f₀ : ℝ → ℂ) (H : ℝ → ℝ → ℂ)
    (hf₀ : Continuous f₀) (hH : Continuous (Function.uncurry H)) :
    Continuous (subtractedRadialBoundary v P a hv ha hcut f₀ H hH) := by
  have ht : Continuous (Function.uncurry fun r : ℝ => fun p : ℝ => (p : ℂ) * H r p) :=
    (Complex.continuous_ofReal.comp continuous_snd).mul hH
  exact (hf₀.mul_const _).sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) ht 0 P)

private theorem compact_subtractedRadialMoment_data (P R : ℝ) (f₀ : ℝ → ℂ) (H : ℝ → ℝ → ℂ)
    (hf₀ : Continuous f₀) (hH : Continuous (Function.uncurry H)) :
    ∃ L K : ℝ, (∀ r ∈ Set.Icc (-R) R, ‖f₀ r‖ ≤ L) ∧
      ∀ r ∈ Set.Icc (-R) R, ∀ p ∈ Set.Icc 0 P, ‖H r p‖ ≤ K := by
  have hS : IsCompact (Set.Icc (-R) R) := isCompact_Icc
  obtain ⟨L, hL⟩ := hS.bddAbove_image hf₀.norm.continuousOn
  obtain ⟨K, hK⟩ := (hS.prod (isCompact_Icc (a := 0) (b := P))).bddAbove_image hH.norm.continuousOn
  refine ⟨L, K, fun r hr => hL (Set.mem_image_of_mem (fun x : ℝ => ‖f₀ x‖) hr), ?_⟩
  intro r hr p hp
  have hrp : (r, p) ∈ (Set.Icc (-R) R).prod (Set.Icc 0 P) := Set.mem_prod.mpr ⟨hr, hp⟩
  exact hK (Set.mem_image_of_mem (fun x : ℝ × ℝ => ‖H x.1 x.2‖) hrp)

private theorem subtractedRadialMoment_eq_of_derivative {Q : Type*} (v P a p₀ : ℝ) (z : Q → ℂ)
    (hv : v ≠ 0) (hP : 0 ≤ P) (hp₀ : 0 < p₀) (ha : v ^ 2 * p₀ ^ 2 = a)
    (F dF : ℝ × ℝ → ℂ) (hF : Continuous F) (hdF : Continuous dF)
    (hdF' : ∀ r p, HasDerivAt (fun t => F (r, t)) (dF (r, p)) p) (q : Q) (r : ℝ)
    (hne : ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0) :
    (∫ p in (0 : ℝ)..P, (p : ℂ) * (F (r, p₀) + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) *
      radialShellDifference v p₀ hv hp₀ dF hdF r p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) =
      ∫ p in (0 : ℝ)..P, (p : ℂ) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ * F (r, p) := by
  have hc : Continuous (fun p : ℝ => z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hi := hc.inv₀ hne
  have hH := continuous_radial_family_slice (radialShellDifference v p₀ hv hp₀ dF hdF)
    (continuous_radialShellDifference v p₀ hv hp₀ dF hdF) r
  have hA : Continuous (fun p : ℝ => (p : ℂ) * (F (r, p₀) + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) *
      radialShellDifference v p₀ hv hp₀ dF hdF r p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹) :=
    (Complex.continuous_ofReal.mul (continuous_const.add (Continuous.mul (by fun_prop) hH))).mul hi
  have hB : Continuous (fun p : ℝ => (p : ℂ) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ * F (r, p)) :=
    (Complex.continuous_ofReal.mul hi).mul (hF.comp (by fun_prop))
  have _hA := hA.intervalIntegrable (μ := volume) 0 P
  have _hB := hB.intervalIntegrable (μ := volume) 0 P
  apply intervalIntegral.integral_congr
  intro p hp
  have hp' : 0 ≤ p := (Set.uIcc_of_le hP ▸ hp).1
  have e := radialShellDifference_eq v a p₀ hv hp₀ ha F dF hdF hdF' r p hp'
  change (p : ℂ) * (F (r, p₀) + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) *
    radialShellDifference v p₀ hv hp₀ dF hdF r p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ =
      (p : ℂ) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ * F (r, p)
  rw [← e, mul_right_comm]


private theorem eventually_shifted_radial_integrable {Q : Type*} {l : Filter Q}
    (v P : ℝ) (z : Q → ℂ) (hne : ∀ᶠ q in l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0)
    (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    ∀ᶠ q in l, ∀ r : ℝ, IntervalIntegrable (fun p : ℝ => (p : ℂ) *
      (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ * F (r, p)) volume 0 P := by
  refine hne.mono ?_
  intro q hq r
  have hc : Continuous (fun p : ℝ => z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) := by fun_prop
  have hfr : Continuous (fun p : ℝ => F (r, p)) := hF.comp (by fun_prop)
  exact ((Complex.continuous_ofReal.mul (hc.inv₀ hq)).mul hfr).intervalIntegrable _ _

private theorem exists_uniform_radial_moment_of_derivative
    {Q : Type*} (l : Filter Q) (v P a R : ℝ) (z : Q → ℂ) (w : Q → ℝ)
    (hv : v ≠ 0) (hP : 0 ≤ P) (ha : 0 < a) (hcut : a < v ^ 2 * P ^ 2)
    (hz : Tendsto z l (nhds (a : ℂ))) (hs : ∀ᶠ q in l, 0 < (z q).im)
    (hw : Tendsto w l (nhdsWithin 0 (Set.Ioi 0))) (C : ℝ)
    (hc : ∀ᶠ q in l, ‖z q - a‖ ≤ C * √|w q|)
    (hne : ∀ᶠ q in l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0)
    (_hn : ∀ᶠ q in l, ∀ p : ℝ, Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)) ≠ 0)
    (_hmi : ∀ᶠ q in l, IntervalIntegrable
      (fun p : ℝ => p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))) volume 0 P)
    (hM : l.IsBoundedUnder (· ≤ ·) (fun q => w q *
      ∫ p in (0 : ℝ)..P, p / Complex.normSq (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))))
    (F dF : ℝ × ℝ → ℂ) (hF : Continuous F) (hdF : Continuous dF)
    (hdF' : ∀ r p, HasDerivAt (fun t => F (r, t)) (dF (r, p)) p) :
    have _hi := eventually_shifted_radial_integrable v P z hne F hF
    ∃ L : ℝ → ℂ, Continuous L ∧
      TendstoUniformlyOn (fun q r => ∫ p in (0 : ℝ)..P, (p : ℂ) *
        (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹ * F (r, p))
        L l (Set.Icc (-R) R) := by
  intro hi
  let p₀ := √(a / v ^ 2)
  have hp₀ : 0 < p₀ := Real.sqrt_pos.mpr (div_pos ha (sq_pos_of_ne_zero hv))
  have ha₀ : v ^ 2 * p₀ ^ 2 = a := by
    dsimp only [p₀]
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ (pow_ne_zero _ hv)]
  let H := radialShellDifference v p₀ hv hp₀ dF hdF
  let f₀ (r : ℝ) := F (r, p₀)
  have hH : Continuous (Function.uncurry H) := continuous_radialShellDifference v p₀ hv hp₀ dF hdF
  have hpair : Continuous (fun r : ℝ => (r, p₀)) := continuous_id.prodMk continuous_const
  have hf₀ : Continuous f₀ := hF.comp hpair
  obtain ⟨L, K, hL, hK⟩ := compact_subtractedRadialMoment_data P R f₀ H hf₀ hH
  have hHr := continuous_radial_family_slice H hH
  have hc' : ∀ᶠ q in l, ‖z q - a‖ ≤ C * √(w q) := by
    refine (hc.and (tendsto_nhdsWithin_iff.mp hw).2).mono ?_
    intro q hq
    have hpos : 0 < w q := hq.2
    simpa only [abs_of_pos hpos] using hq.1
  have _hsub := hne.mono fun q hq r =>
    intervalIntegrable_radial_subtracted v P a (z q) (f₀ r) (H r) hq (hHr r)
  have h : TendstoUniformlyOn (fun q r => ∫ p in (0 : ℝ)..P, (p : ℂ) *
      (f₀ r + (((v ^ 2 * p ^ 2 : ℝ) : ℂ) - a) * H r p) * (z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))⁻¹)
      (subtractedRadialBoundary v P a hv ha hcut f₀ H hH) l (Set.Icc (-R) R) :=
    RadialResolvent.tendstoUniformlyOn_integral_radial_subtracted (Set.Icc (-R) R)
      v P a z w hv hP ha hcut hz true hs hw C hc' hM f₀ H (fun r _ => hHr r) L K hL hK
  refine ⟨subtractedRadialBoundary v P a hv ha hcut f₀ H hH,
    continuous_subtractedRadialBoundary v P a hv ha hcut f₀ H hf₀ hH, h.congr ?_⟩
  refine hne.mono ?_
  intro q hq r _
  exact subtractedRadialMoment_eq_of_derivative v P a p₀ z hv hP hp₀ ha₀ F dF hF hdF hdF' q r hq

private theorem eventually_integrable_retarded_family (v m E hbar P : ℝ) [NeZero hbar]
    (hP : 0 ≤ P) (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
    ∀ᶠ q : ℝ × ℝ in (nhdsWithin (0 : ℝ) (Set.Ioi 0)).curry (nhdsWithin (0 : ℝ) (Set.Ioi 0)),
      ∀ r : ℝ, IntervalIntegrable (fun p : ℝ => (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ * F (r, p))
        volume 0 P := by
  have _hne := eventually_retarded_denominator_ne_zero v m E hbar P hP
  refine eventually_ordered_regulators_pos.mono ?_
  intro q hq r
  have hη : q.2 ≠ 0 := hq.1.ne'
  have hW : 0 ≤ q.1 := hq.2
  have hi := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial .retarded
    v m E q.2 q.1 hbar P hη hW hP
  exact ((Complex.continuous_ofReal.mul hi).mul (hF.comp (by fun_prop))).intervalIntegrable _ _

/-- The actual fixed-cutoff retarded Fourier moment has a uniform bounded-window
limit when its numerator and momentum derivative are jointly continuous. -/
private theorem exists_uniform_retarded_radial_moment
    (v m E hbar : ℝ) (P : ℝ≥0) (R : ℝ) [NeZero hbar]
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2)
    (F dF : ℝ × ℝ → ℂ) (hF : Continuous F) (hdF : Continuous dF)
    (hdF' : ∀ r p, HasDerivAt (fun t => F (r, t)) (dF (r, p)) p) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    have _hreg := eventually_retarded_denominator_ne_zero v m E hbar P P.property
    have _hint := eventually_integrable_retarded_family v m E hbar P P.property F hF
    ∃ L : ℝ → ℂ, Continuous L ∧
      TendstoUniformlyOn (fun (q : ℝ × ℝ) r =>
        ∫ p in (0 : ℝ)..P, (p : ℂ) *
          (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ * F (r, p))
        L (l.curry l) (Set.Icc (-R) R) := by
  have hv := velocity_ne_zero_of_cutoff hmetal hcut
  letI : NeZero v := ⟨hv⟩
  intro l hreg hint
  let a := E ^ 2 - m ^ 2
  let z (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonDenominator .retarded v m 0 0 E q.2 q.1 hbar P
  let D (q : ℝ × ℝ) (p : ℝ) := z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ)
  have heq (q : ℝ × ℝ) (p : ℝ) : finiteCutoffContinuumBornDysonDenominator .retarded
      v m p 0 E q.2 q.1 hbar P = D q p := by
        simp [D, z, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator]
  have _hne : ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ p : ℝ, z q - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) ≠ 0 :=
      eventually_retarded_shift_ne_zero v m E hbar P P.property
  have hn := _hne.mono fun _ hq p => (Complex.normSq_pos.mpr (hq p)).ne'
  have hmi := eventually_radial_mass_regular v P z _hne
  obtain ⟨ha, hz, hs, hw, hc, hM⟩ :=
    retarded_radial_uniform_shell_data v m E hbar P hmetal hcut
  have _hi := eventually_shifted_radial_integrable v P z _hne F hF
  obtain ⟨L, hL, hlim⟩ := exists_uniform_radial_moment_of_derivative (l.curry l) v P a R z
    (fun q => q.1) hv P.property ha hcut hz hs hw 1 hc _hne hn hmi hM F dF hF hdF hdF'
  refine ⟨L, hL, hlim.congr ?_⟩
  refine _hne.mono ?_
  intro q hq r _
  have _hn (p : ℝ) : finiteCutoffContinuumBornDysonDenominator
      .retarded v m p 0 E q.2 q.1 hbar P ≠ 0 := by rw [heq]; exact hq p
  apply intervalIntegral.integral_congr
  intro p _
  change (p : ℂ) * (D q p)⁻¹ * F (r, p) =
    (p : ℂ) * (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ * F (r, p)
  rw [heq]

private def zerothRadialTest (hbar : ℝ) (_hh : hbar ≠ 0) (x : ℝ × ℝ) : ℂ :=
  polarFourierAngularKernel 0 (x.2 * x.1 / hbar)

private def firstRadialTest (hbar : ℝ) (_hh : hbar ≠ 0) (x : ℝ × ℝ) : ℂ :=
  Complex.I * ((x.2 / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (x.2 * x.1 / hbar)

private theorem continuous_radial_test_data (hbar : ℝ) (hh : hbar ≠ 0) :
    ∃ d₀ d₁ : ℝ × ℝ → ℂ, Continuous (zerothRadialTest hbar hh) ∧
      Continuous (firstRadialTest hbar hh) ∧ Continuous d₀ ∧ Continuous d₁ ∧
      (∀ r p, HasDerivAt (fun t => zerothRadialTest hbar hh (r, t)) (d₀ (r, p)) p) ∧
      (∀ r p, HasDerivAt (fun t => firstRadialTest hbar hh (r, t)) (d₁ (r, p)) p) := by
  let z (x : ℝ × ℝ) := x.2 * x.1 / hbar
  let d₀ (x : ℝ × ℝ) := ((x.1 / hbar : ℝ) : ℂ) * (Complex.I * polarFourierAngularKernel 1 (z x))
  let d₁ (x : ℝ × ℝ) :=
    ((x.1 / hbar : ℝ) : ℂ) * ((Complex.I / 2) *
      (polarFourierAngularKernel 0 (z x) + polarFourierAngularKernel 2 (z x))) *
        (Complex.I * ((x.2 / hbar : ℝ) : ℂ)) +
      (Complex.I * (((hbar⁻¹ : ℝ) : ℂ))) * polarFourierAngularKernel 1 (z x)
  have h0 : Continuous (polarFourierAngularKernel 0) := (continuous_polarFourierAngularKernel 0)
  have h1 : Continuous (polarFourierAngularKernel 1) := continuous_iff_continuousAt.mpr
    (fun x => (polarFourierFirstCosineAngularKernel_hasDerivAt x).continuousAt)
  have h2 : Continuous (polarFourierAngularKernel 2) :=
    (continuous_polarFourierAngularKernel 2)
  refine ⟨d₀, d₁, h0.comp (by fun_prop), ?_, ?_, ?_, ?_, ?_⟩
  · unfold firstRadialTest; fun_prop
  · unfold d₀ z; fun_prop
  · unfold d₁ z; fun_prop
  · intro r p
    have h := (polarFourierZerothAngularKernel_hasDerivAt (p * r / hbar )).scomp p
      (((hasDerivAt_id' p).mul_const r).div_const hbar)
    simpa only [zerothRadialTest, d₀, z, Function.comp_def, id, one_mul, Complex.real_smul] using h
  · intro r p
    have h := ((((hasDerivAt_id' p).div_const hbar).ofReal_comp).const_mul Complex.I).mul
      ((polarFourierFirstCosineAngularKernel_hasDerivAt (p * r / hbar )).scomp p
        (((hasDerivAt_id' p).mul_const r).div_const hbar))
    have e : d₁ (r, p) =
      Complex.I * ((1 / hbar : ℝ) : ℂ) * polarFourierAngularKernel 1 (p * r / hbar) +
        Complex.I * ((p / hbar : ℝ) : ℂ) * ((1 * r / hbar) •
          ((Complex.I / 2) * (polarFourierAngularKernel 0 (p * r / hbar) +
            polarFourierAngularKernel 2 (p * r / hbar)))) := by
      simp only [d₁, z, Complex.real_smul, one_mul, one_div]
      ring
    rw [e]
    exact h

private theorem exists_uniform_retarded_generator_and_deriv (v m E hbar : ℝ) (P : ℝ≥0) (R : ℝ)
    (hh : hbar ≠ 0)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    let G (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRadialScalarGreenGenerator (_hbar_ne := ⟨hh⟩)
      .retarded v m E q.2 q.1 hbar P
    have _hd := eventually_differentiable_radial_generator (_hbar_ne := ⟨hh⟩) v m E hbar P P.property
    ∃ L₀ L₁ : ℝ → ℂ, Continuous L₀ ∧ Continuous L₁ ∧
      TendstoUniformlyOn G L₀ (l.curry l) (Set.Icc (-R) R) ∧
      TendstoUniformlyOn (fun q r => deriv (G q) r) L₁ (l.curry l) (Set.Icc (-R) R) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcut⟩
  letI : NeZero hbar := ⟨hh⟩
  intro l G hreg
  obtain ⟨d₀, d₁, hF₀, hF₁, hd₀, hd₁, h₀, h₁⟩ := continuous_radial_test_data hbar hh
  have _hreg := eventually_retarded_denominator_ne_zero v m E hbar P P.property
  have _hi₀ := eventually_integrable_retarded_family v m E hbar P P.property _ hF₀
  have _hi₁ := eventually_integrable_retarded_family v m E hbar P P.property _ hF₁
  obtain ⟨L₀, hL₀, hU₀⟩ := exists_uniform_retarded_radial_moment
    v m E hbar P R hmetal hcut _ _ hF₀ hd₀ h₀
  obtain ⟨L₁, hL₁, hU₁⟩ := exists_uniform_retarded_radial_moment
    v m E hbar P R hmetal hcut _ _ hF₁ hd₁ h₁
  have hi (q : ℝ × ℝ) (hη : q.2 ≠ 0) (hW : 0 ≤ q.1) (r : ℝ)
      (F : ℝ × ℝ → ℂ) (hF : Continuous F) :
      IntervalIntegrable (fun p : ℝ => (p : ℂ) *
        (finiteCutoffContinuumBornDysonDenominator .retarded v m p 0 E q.2 q.1 hbar P)⁻¹ * F (r, p))
        volume 0 P := by
    have _hne (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E q.2 q.1 hbar P hη hW P.property
    have hc := continuous_finiteCutoffContinuumBornDysonDenominator_inv_radial
      .retarded v m E q.2 q.1 hbar P hη hW P.property
    exact ((Complex.continuous_ofReal.mul hc).mul (hF.comp (by fun_prop))).intervalIntegrable _ _
  let μ : ℂ := momentumMeasurePrefactor hbar
  refine ⟨fun r => μ * L₀ r, fun r => μ * L₁ r, hL₀.const_mul μ, hL₁.const_mul μ, ?_, ?_⟩
  · refine (((uniformContinuous_id : UniformContinuous (id : ℂ → ℂ)).const_mul' μ).comp_tendstoUniformlyOn hU₀).congr ?_
    refine eventually_ordered_regulators_pos.mono ?_
    intro q hpos r _
    have _hn (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E q.2 q.1 hbar P hpos.1.ne' hpos.2 P.property
    have _hint := hi q hpos.1.ne' hpos.2 r _ hF₀
    have _hgen := (continuous_bornDysonRadialGeneratorIntegrand
      .retarded v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property).intervalIntegrable (μ := volume) 0 P
    simp only [G, finiteCutoffContinuumBornDysonRadialScalarGreenGenerator,
      dite_eq_left hpos.1.ne', dite_eq_left hpos.2, dite_eq_left (show 0 ≤ (P : ℝ) from P.property)]
    rfl
  · refine (((uniformContinuous_id : UniformContinuous (id : ℂ → ℂ)).const_mul' μ).comp_tendstoUniformlyOn hU₁).congr ?_
    refine eventually_ordered_regulators_pos.mono ?_
    intro q hpos r _
    have _hn (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 E q.2 q.1 hbar P hpos.1.ne' hpos.2 P.property
    have _hint := hi q hpos.1.ne' hpos.2 r _ hF₁
    have _hd := differentiableAt_bornDysonRadialGenerator
      .retarded v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property
    have _hgen := intervalIntegrable_bornDysonRadialGeneratorDeriv
      .retarded v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property
    exact (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_hasDerivAt .retarded
      v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property).deriv.symm

/-- On every bounded radius interval the unweighted, regulated radial Green
matrices stay bounded in the ordered clean limit. Their clean boundary is
continuous on this interval. Neither assertion is an all-space estimate. -/
theorem bounded_finiteCutoffBornDysonRadialGreen_ordered
    (v m E hbar : ℝ) (P : ℝ≥0) (R : ℝ) (hh : hbar ≠ 0)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * (P : ℝ) ^ 2) :
    let hv := velocity_ne_zero_of_cutoff hmetal hcut
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    (∃ C : ℝ, ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ s r, r ∈ Set.Icc (-R) R →
      ‖finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix (_hbar_ne := ⟨hh⟩) s v m E q.2 q.1 hbar P r‖ ≤ C) ∧
    ∀ s, ContinuousOn (finiteCutoffBornDysonRadialGreenCleanBoundary
      (_hv_ne := ⟨hv⟩) (_hbar_ne := ⟨hh⟩) s v m E hbar P ⟨radialShell_metallic hmetal, hcut⟩) (Set.Icc (-R) R) := by
  intro hv
  letI : NeZero v := ⟨hv⟩
  letI : NeZero hbar := ⟨hh⟩
  intro l
  have _hd := eventually_differentiable_radial_generator v m E hbar P P.property
  obtain ⟨L₀, L₁, hL₀, hL₁, hU₀, hU₁⟩ := exists_uniform_retarded_generator_and_deriv
    v m E hbar P R hh hmetal hcut
  let G (s : SpectralSide) (q : ℝ × ℝ) := finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
    s v m E q.2 q.1 hbar P
  have hdreg : ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ s r, DifferentiableAt ℝ (G s q) r :=
    eventually_differentiable_radial_generator v m E hbar P P.property
  let E' (s : SpectralSide) (q : ℝ × ℝ) := finiteCutoffContinuumBornEffectiveEnergy
    s v m E q.2 q.1 hbar P
  let m' (s : SpectralSide) (q : ℝ × ℝ) := finiteCutoffContinuumBornEffectiveMass
    s v m E q.2 q.1 hbar P
  let k := -Complex.I * (((hbar * v : ℝ) : ℂ))
  obtain ⟨_, hd⟩ := finiteCutoffBornDyson_ordered_fourierData v m E hbar P hmetal hcut
  have hall : ∀ᶠ q : ℝ × ℝ in l.curry l, ∀ s, ‖E' s q‖ ≤ ‖(E : ℂ)‖ + 1 ∧
      ‖m' s q‖ ≤ ‖(m : ℂ)‖ + 1 := by
    have hb (s : SpectralSide) : ∀ᶠ q : ℝ × ℝ in l.curry l,
        ‖E' s q‖ ≤ ‖(E : ℂ)‖ + 1 ∧ ‖m' s q‖ ≤ ‖(m : ℂ)‖ + 1 := by
      filter_upwards [((hd s).1.norm.eventually (Iio_mem_nhds (lt_add_one _))),
        ((hd s).2.norm.eventually (Iio_mem_nhds (lt_add_one _)))] with q hq hq'
      exact ⟨hq.le, hq'.le⟩
    filter_upwards [hb .retarded, hb .advanced] with q hR hA s
    cases s
    · exact hR
    · exact hA
  let select (s : SpectralSide) (u : ℂ) := match s with
    | .retarded => u
    | .advanced => conj u
  have hselect (s) : Continuous (select s) := by cases s <;> first | exact continuous_id | exact Complex.continuous_conj
  constructor
  · obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hL₀.norm.continuousOn
    obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hL₁.norm.continuousOn
    let b₀ := max 0 C₀ + 1
    let b₁ := max 0 C₁ + 1
    let C := ((‖(E : ℂ)‖ + 1) * b₀) * ‖(1 : InternalSpace.PauliMatrix)‖ +
      (‖k‖ * b₁) * ‖InternalSpace.pauliX‖ + ((‖(m : ℂ)‖ + 1) * b₀) * ‖InternalSpace.pauliZ‖
    refine ⟨C, ?_⟩
    refine (Metric.tendstoUniformlyOn_iff.mp hU₁ 1 zero_lt_one).mp ?_
    refine ((hall.and (Metric.tendstoUniformlyOn_iff.mp hU₀ 1 zero_lt_one)).and
      (eventually_ordered_regulators_pos.and hdreg)).mono ?_
    intro q hq'
    have hq := hq'.1.1
    have h0 := hq'.1.2
    have hpos := hq'.2.1
    have hreg : ∀ s r, DifferentiableAt ℝ (G s q) r := hq'.2.2
    intro h1 s r hr
    have hnorm : ∀ s, ‖G s q r‖ ≤ b₀ ∧ ‖deriv (G s q) r‖ ≤ b₁ := by
      have hG₀ := (norm_le_of_mem_closedBall (show G .retarded q r ∈ Metric.closedBall (L₀ r) 1 from
        (by simpa only [Metric.mem_closedBall, dist_comm] using (h0 r hr).le)))
      have hG₁ := (norm_le_of_mem_closedBall (show deriv (G .retarded q) r ∈ Metric.closedBall (L₁ r) 1 from
        (by simpa only [Metric.mem_closedBall, dist_comm] using (h1 r hr).le)))
      have h0' : ‖G .retarded q r‖ ≤ b₀ := by dsimp [b₀]; linarith [hC₀ (Set.mem_image_of_mem _ hr), le_max_right 0 C₀]
      have h1' : ‖deriv (G .retarded q) r‖ ≤ b₁ := by dsimp [b₁]; linarith [hC₁ (Set.mem_image_of_mem _ hr), le_max_right 0 C₁]
      intro s
      cases s with
      | retarded => exact ⟨h0', h1'⟩
      | advanced =>
        rw [show G .advanced q r = conj (G .retarded q r) from
          (finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_conj v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property).symm,
          show deriv (G .advanced q) r = conj (deriv (G .retarded q) r) from
          finiteCutoffContinuumBornDysonRadialScalarGreenGenerator_deriv_conj v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property,
          Complex.norm_conj, Complex.norm_conj]
        exact ⟨h0', h1'⟩
    rw [finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix_eq_scalarGenerator
      s v m E q.2 q.1 hbar P r hpos.1.ne' hpos.2 P.property]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · simp only [norm_smul, norm_mul, k]
      gcongr
      · exact (hq s).1
      · exact (hnorm s).1
      · exact (hnorm s).2
    · simp only [norm_smul, norm_mul]
      gcongr
      · exact (hq s).2
      · exact (hnorm s).1
  · intro s
    let C (r : ℝ) := ((E : ℂ) * select s (L₀ r)) • (1 : InternalSpace.PauliMatrix) +
      (k * select s (L₁ r)) • InternalSpace.pauliX + ((m : ℂ) * select s (L₀ r)) • InternalSpace.pauliZ
    have hc : Continuous C := by
      have h₀ := (hselect s).comp hL₀
      have h₁ := (hselect s).comp hL₁
      exact (((h₀.const_mul _).smul continuous_const).add
        ((h₁.const_mul _).smul continuous_const)).add ((h₀.const_mul _).smul continuous_const)
    apply hc.continuousOn.congr
    intro r hr
    letI : NeBot (l.curry l) := by
      refine ⟨fun hbot => ?_⟩
      have hf : ∀ᶠ _ in l.curry l, False := eventually_false_iff_eq_bot.mpr hbot
      rw [eventually_curry_iff] at hf
      haveI : NeBot l := nhdsWithin_Ioi_neBot le_rfl
      exact hf.exists.choose_spec.exists.choose_spec
    have h₀ := tendsto_nhds_unique
      (tendsto_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
        v m E hbar P r hmetal hcut) (hU₀.tendsto_at hr)
    have h₁ := tendsto_nhds_unique
      (tendsto_deriv_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
        v m E hbar P r hmetal hcut) (hU₁.tendsto_at hr)
    dsimp only [finiteCutoffBornDysonRadialGreenCleanBoundary, C]
    rw [h₀, h₁]

end
end QuantumTheory.Models.MassiveDirac
