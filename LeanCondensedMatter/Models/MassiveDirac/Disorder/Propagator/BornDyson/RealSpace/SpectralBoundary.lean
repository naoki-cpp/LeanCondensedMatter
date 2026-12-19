import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.ShellSubtraction
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.Conjugation
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryWeakDisorder
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option linter.style.header false

/-!
# Spectral boundary of the hard-cutoff radial Green generator

For each fixed real separation, take the external broadening to zero before the
disorder strength. The shell term carries the retarded imaginary sign; the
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

/-- Finite-cutoff retarded scalar Green generator at every fixed radius in the
ordered `η→0⁺`, then `W→0⁺` limit. The real-axis divided difference is continuously
extended at the interior shell and the last integral is an ordinary integral.
This is not the full-space Hankel transform. -/
theorem tendsto_finiteCutoffBornDysonRadialScalarGreenGenerator_ordered
    (v m E hbar P r : ℝ) (hv : v ≠ 0) (hh : hbar ≠ 0) (hP : 0 ≤ P)
    (hmetal : |m| < E) (hcut : E ^ 2 - m ^ 2 < v ^ 2 * P ^ 2) :
    let a := E ^ 2 - m ^ 2
    let F := fun x : ℝ => polarFourierZerothAngularKernel (√x / |v| * r / hbar)
    let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
    Tendsto (fun q : ℝ × ℝ => finiteCutoffContinuumBornDysonRadialScalarGreenGenerator
      .retarded v m E q.2 q.1 hbar P r) (l.curry l)
      (nhds ((momentumMeasurePrefactor hbar : ℂ) *
        (F a * (-(((2 : ℂ) * (v : ℂ) ^ 2)⁻¹) *
          Complex.mk (Real.log (v ^ 2 * P ^ 2 - a) - Real.log a) Real.pi) -
        ∫ p in (0 : ℝ)..P, (p : ℂ) * dslope F a (v ^ 2 * p ^ 2)))) := by
  intro a F l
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
  have hF : Continuous F := continuous_polarFourierZerothAngularKernel.comp
    (((Real.continuous_sqrt.div_const _).mul_const _).div_const _)
  have hdF : DifferentiableAt ℝ F a :=
    (polarFourierZerothAngularKernel_hasDerivAt _).differentiableAt.comp a
      ((((Real.hasDerivAt_sqrt ha.ne').differentiableAt.div_const _).mul_const _).div_const _)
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
  intro p hp
  have hp' : 0 ≤ p := (Set.uIcc_of_le hP ▸ hp).1
  have hval : F (v ^ 2 * p ^ 2) = polarFourierZerothAngularKernel (p * r / hbar) := by
    dsimp [F]
    rw [Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq_eq_abs, Real.sqrt_sq hp',
      mul_div_cancel_left₀ p (abs_ne_zero.mpr hv)]
  have hsub := sub_smul_dslope F a (v ^ 2 * p ^ 2)
  rw [Complex.real_smul, Complex.ofReal_sub] at hsub
  change (p : ℂ) * (F a + _ * H p) * (D q p)⁻¹ = _
  rw [← heq, show (↑(v ^ 2 * p ^ 2 : ℝ) - (a : ℂ)) * H p = F (v ^ 2 * p ^ 2) - F a from hsub,
    hval]
  ring

end
end QuantumTheory.Models.MassiveDirac
