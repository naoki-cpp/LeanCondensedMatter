import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialIntegral
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RegulatorBoundary
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.Invertibility
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Massive-Dirac longitudinal same-side Středa remainder

This module owns the bare-source `RR/AA` same-side radial remainder used by the longitudinal
Massive-Dirac Středa response. It evaluates the finite-broadening radial integral, exposes its
fixed-disorder `η → 0⁺` endpoint, and records the separate weak-disorder behavior of that endpoint.
General single-pole Born–Dyson logarithmic integration is owned upstream by
`Disorder.Propagator.BornDyson.RadialMoments`.

The same-side remainder stays separate from the singular retarded-advanced ladder action. The cutoff
remains fixed throughout, and no physical conductivity normalization is attached here.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open Filter MeasureTheory QuantumTheory.Transport
open scoped Interval

private theorem integral_radialQuadraticInverseSquare
    (v pMax : ℝ) (A : ℂ) (D : ℝ → ℂ)
    (hD : ∀ p : ℝ, D p = A - ((v ^ 2 * p ^ 2 : ℝ) : ℂ))
    (hden : ∀ p : ℝ, D p ≠ 0) :
    IntervalIntegrable (fun p : ℝ => (p : ℂ) * (D p)⁻¹ ^ 2 * A) volume 0 pMax ∧
      (∫ p in (0 : ℝ)..pMax, (p : ℂ) * (D p)⁻¹ ^ 2 * A) =
        Complex.simplePoleFinitePart ((pMax : ℂ) ^ 2 / 2) (D pMax) := by
  have hd (p : ℝ) : HasDerivAt D (-((v ^ 2 * (2 * p) : ℝ) : ℂ)) p := by
    rw [show D = (fun x : ℝ => A - ((v ^ 2 * x ^ 2 : ℝ) : ℂ)) from funext hD]
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (((hasDerivAt_pow 2 p).const_mul (v ^ 2)).ofReal_comp.const_sub A)
  let F := fun p : ℝ => (p : ℂ) ^ 2 / 2 / D p
  have hF (p : ℝ) : HasDerivAt F ((p : ℂ) * (D p)⁻¹ ^ 2 * A) p := by
    apply ((((hasDerivAt_id' p).ofReal_comp.pow 2).div_const 2).fun_div
      (hd p) (hden p)).congr_deriv
    rw [div_eq_mul_inv _ (D p ^ 2), ← inv_pow, mul_right_comm (p : ℂ)]
    congr 1
    rw [hD, Pi.pow_apply]
    push_cast
    ring
  have hint : IntervalIntegrable (fun p : ℝ => (p : ℂ) * (D p)⁻¹ ^ 2 * A)
      volume 0 pMax := by
    have hcont : Continuous D := continuous_iff_continuousAt.mpr fun p => (hd p).continuousAt
    exact ((Complex.continuous_ofReal.mul ((hcont.inv₀ hden).pow 2)).mul
      continuous_const).intervalIntegrable 0 pMax
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun p _ => hF p) hint]
  change F pMax - F 0 = Complex.simplePoleFinitePart _ (D pMax)
  rw [Complex.simplePoleFinitePart_eq_div _ _ (hden pMax)]
  simp [F]

/-- Finite-broadening radial endpoint. As a function of the squared energy minus the
squared mass, this is a single pole with residue `pMax² / 2`. We take its Laurent
constant term at the pole. The integral evaluation below uses only regular points. -/
def sameSideEndpoint
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  Complex.simplePoleFinitePart ((pMax : ℂ) ^ 2 / 2)
    (finiteCutoffContinuumBornDysonDenominator
      side v m pMax 0 probeEnergy broadening disorderStrength hbar pMax)

/-- Zero-broadening radial endpoint with the same finite part convention in the squared
energy minus the squared mass. The limit theorem requires a nonzero cutoff denominator. -/
def sameSideBoundary
    (side : SpectralSide)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar] : ℂ :=
  Complex.simplePoleFinitePart ((pMax : ℂ) ^ 2 / 2)
    (finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      side v m pMax probeEnergy disorderStrength hbar pMax)

/-- The finite-broadening bare-source same-side radial integrand is integrable and evaluates to the
canonical endpoint. -/
theorem sameSide_integrable_and_integral_eq_endpoint
    (side : SpectralSide)
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    IntervalIntegrable
        (fun p : ℝ =>
          (p : ℂ) *
            (finiteCutoffContinuumBornDysonDenominator
              side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ ^ 2 *
            (finiteCutoffContinuumBornEffectiveEnergy
                side v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
              finiteCutoffContinuumBornEffectiveMass
                side v m probeEnergy broadening disorderStrength hbar pMax ^ 2)) volume 0 pMax ∧
      (∫ p in (0 : ℝ)..pMax,
        (p : ℂ) *
          (finiteCutoffContinuumBornDysonDenominator
            side v m p 0 probeEnergy broadening disorderStrength hbar pMax)⁻¹ ^ 2 *
          (finiteCutoffContinuumBornEffectiveEnergy
              side v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
            finiteCutoffContinuumBornEffectiveMass
              side v m probeEnergy broadening disorderStrength hbar pMax ^ 2)) =
        sameSideEndpoint
          side v m probeEnergy broadening disorderStrength hbar pMax := by
  let A : ℂ :=
    finiteCutoffContinuumBornEffectiveEnergy
        side v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
      finiteCutoffContinuumBornEffectiveMass
        side v m probeEnergy broadening disorderStrength hbar pMax ^ 2
  let D := fun p : ℝ => finiteCutoffContinuumBornDysonDenominator
    side v m p 0 probeEnergy broadening disorderStrength hbar pMax
  have hden (p : ℝ) : D p ≠ 0 :=
    finiteCutoffContinuumBornDysonDenominator_ne_zero
      side v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hD (p : ℝ) : D p = A - ((v ^ 2 * p ^ 2 : ℝ) : ℂ) := by
    simp [D, A, finiteCutoffContinuumBornDysonDenominator, massiveDiracDenominator]
  exact integral_radialQuadraticInverseSquare v pMax A D hD hden

private theorem continuousAt_simplePoleFinitePart (a d : ℂ) (hd : d ≠ 0) :
    ContinuousAt (Complex.simplePoleFinitePart a) d := by
  refine ((continuousAt_const (y := a)).mul (continuousAt_inv₀ hd)).congr ?_
  filter_upwards [eventually_ne_nhds hd] with z hz
  simp [Complex.simplePoleFinitePart_eq_div _ _ hz, div_eq_mul_inv]

/-- At fixed disorder and cutoff, the finite-broadening same-side endpoint converges to its
zero-broadening boundary along positive broadening. -/
theorem tendsto_sameSideEndpoint
    (side : SpectralSide)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (hdenMax : finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      side v m pMax probeEnergy disorderStrength hbar pMax ≠ 0) :
    Tendsto
      (fun broadening : ℝ => sameSideEndpoint
        side v m probeEnergy broadening disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (sameSideBoundary
        side v m probeEnergy disorderStrength hbar pMax)) := by
  exact (continuousAt_simplePoleFinitePart _ _ hdenMax).tendsto.comp
    (tendsto_finiteCutoffContinuumBornDysonDenominator_broadening_zero
      side v m pMax probeEnergy disorderStrength hbar pMax hvelocity hmetal hcutoff)

private theorem continuousAt_sameSideBoundary_zero
    (side : SpectralSide) (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    ContinuousAt
      (fun disorderStrength : ℝ =>
        sameSideBoundary
          side v m probeEnergy disorderStrength hbar pMax) 0 := by
  let D := fun W : ℝ => finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
    side v m pMax probeEnergy W hbar pMax
  have hden : D 0 ≠ 0 := by
    simpa [D, finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary,
      finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary] using
      (show (((probeEnergy ^ 2 - m ^ 2 - v ^ 2 * pMax ^ 2 : ℝ) : ℂ)) ≠ 0 by
        exact_mod_cast ne_of_lt (sub_neg.mpr hcutoff))
  have hD : ContinuousAt D 0 := by
    unfold D finiteCutoffContinuumBornDysonDenominatorZeroBroadeningBoundary
      finiteCutoffContinuumBornEffectiveEnergyZeroBroadeningBoundary
      finiteCutoffContinuumBornEffectiveMassZeroBroadeningBoundary
    fun_prop
  exact (continuousAt_simplePoleFinitePart _ _ hden).comp hD

/-- The zero-broadening same-side endpoint stays finite as disorder vanishes, so multiplying it by
the disorder strength sends it to zero. -/
theorem tendsto_disorder_mul_sameSideBoundary
    (side : SpectralSide) (v m probeEnergy hbar pMax : ℝ) [NeZero hbar]
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        (disorderStrength : ℂ) *
          sameSideBoundary
            side v m probeEnergy disorderStrength hbar pMax)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hW : Tendsto (fun disorderStrength : ℝ => (disorderStrength : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_id.mono_left inf_le_left).ofReal
  simpa using hW.mul
    ((continuousAt_sameSideBoundary_zero
      side v m probeEnergy hbar pMax hcutoff).tendsto.mono_left inf_le_left)

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
