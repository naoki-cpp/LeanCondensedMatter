import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.Born.WeakDisorder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-cutoff Born retarded-advanced current rung

This module owns the Born-dressed current rung from the Cartesian propagator through angular and
radial reduction to the normalized finite-cutoff coefficient. The full polar-angle `Gᴿ σₓ Gᴬ`
product is reduced with the shared polar Pauli sandwich integral, reuses the propagator-owned
retarded-advanced denominator pair, and evaluates the longitudinal radial integral with the shared
quadratic-Lorentzian arctangent calculus.

The operator order is intentionally `Gᴿ σₓ Gᴬ`, matching `Transport.Disorder.Ladder`.
[Ado et al., Eq. (9)](https://arxiv.org/pdf/1504.03658#page=4) use `Gᴬ σₓ Gᴿ`,
which reverses the transverse `σᵧ` coefficient. The source is fixed to
`σₓ`, while the in-plane output component is indexed by `Fin 2`. The angular coefficients already
contain the full `2π` factor, while the external scalar-disorder line and physical momentum measure
remain explicit through `weightedMomentumMeasurePrefactor`. The canonical weak-disorder target
coefficient is recorded here because it is consumed independently by the fixed-cutoff and
infinite-cutoff limit routes. The fixed-radius formulas require a nonzero RA denominator
product. Nonzero resonance width ensures regularity throughout the radial integration interval.

No weak-disorder or ultraviolet limit, ladder resummation, transport-lifetime identification, Ward
claim, or conductivity theorem is introduced here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open InternalSpace MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- Nonzero width prevents radial poles at every real momentum. -/
theorem continuumBornRADenominatorProduct_ne_zero
    {v m probeEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) (p : ℝ) :
    continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0 :=
  (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hw)).ne'

/-- A nonzero disorder line broadens every nondegenerate energy–mass pair. -/
theorem continuumBornRADenominatorWidth_ne_zero
    {v m probeEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    (hdisorder : disorderStrength ≠ 0) (hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0) :
    continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0 := by
  have hgamma : continuumBornDampingScale v disorderStrength hbar ≠ 0 := by
    unfold continuumBornDampingScale
    exact div_ne_zero hdisorder (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 (NeZero.ne hbar))) (pow_ne_zero 2 (NeZero.ne v)))
  exact mul_ne_zero (mul_ne_zero two_ne_zero hgamma) hsum

private theorem continuumBornPauliGreenDenominator_ne_zero_of_product
    (side : SpectralSide) {v m p probeEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    continuumBornPauliGreenDenominator side v m p 0 probeEnergy disorderStrength hbar ≠ 0 := by
  have hn := Complex.ofReal_ne_zero.mpr hd
  rw [← continuumBornPauliGreenDenominator_retarded_mul_advanced_radial_eq] at hn
  cases side with
  | retarded => exact left_ne_zero_of_mul hn
  | advanced => exact right_ne_zero_of_mul hn

private theorem continuumBornPauliGreenDenominator_polar_eq
    (side : SpectralSide)
    (v m p θ probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] :
    continuumBornPauliGreenDenominator side v m
        (p * Real.cos θ) (p * Real.sin θ) probeEnergy disorderStrength hbar =
      continuumBornPauliGreenDenominator side v m p 0 probeEnergy disorderStrength hbar := by
  unfold continuumBornPauliGreenDenominator
  rw [mul_pow, mul_pow, ← mul_add, add_comm (Real.cos θ ^ 2), Real.sin_sq_add_cos_sq]
  simp

/-- Proof-local bounded-operator realization of the Cartesian Born-dressed Pauli coefficients. -/
private noncomputable def continuumBornPauliGreenOperator
    (side : SpectralSide)
    (v m p θ probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  let px := p * Real.cos θ
  let py := p * Real.sin θ
  have hden := ne_of_eq_of_ne
    (continuumBornPauliGreenDenominator_polar_eq side v m p θ probeEnergy disorderStrength hbar)
    (continuumBornPauliGreenDenominator_ne_zero_of_product side hd)
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    (continuumBornPauliGreenScalarCoefficient
        side v m px py probeEnergy disorderStrength hbar hden • (1 : InternalSpace.PauliMatrix) +
      continuumBornPauliGreenPauliCoefficient .x
        side v m px py probeEnergy disorderStrength hbar hden • InternalSpace.pauliX +
      continuumBornPauliGreenPauliCoefficient .y
        side v m px py probeEnergy disorderStrength hbar hden • InternalSpace.pauliY +
      continuumBornPauliGreenPauliCoefficient .z
        side v m px py probeEnergy disorderStrength hbar hden • InternalSpace.pauliZ)

/-- At a regular radius the Cartesian propagator reduces to the shared polar Pauli form. -/
private theorem continuumBornPauliGreenOperator_polar_eq
    (side : SpectralSide)
    (v m p θ probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    continuumBornPauliGreenOperator side v m p θ probeEnergy disorderStrength hbar hd =
      polarPauliOperator
        (continuumBornPauliGreenScalarCoefficient
          side v m p 0 probeEnergy disorderStrength hbar
            (continuumBornPauliGreenDenominator_ne_zero_of_product side hd))
        (continuumBornPauliGreenPauliCoefficient .x
          side v m p 0 probeEnergy disorderStrength hbar
            (continuumBornPauliGreenDenominator_ne_zero_of_product side hd))
        (continuumBornPauliGreenPauliCoefficient .z
          side v m p 0 probeEnergy disorderStrength hbar
            (continuumBornPauliGreenDenominator_ne_zero_of_product side hd)) θ := by
  have hden := continuumBornPauliGreenDenominator_polar_eq
    side v m p θ probeEnergy disorderStrength hbar
  have _hradialNe := continuumBornPauliGreenDenominator_ne_zero_of_product side hd
  have _hpolarNe := ne_of_eq_of_ne hden _hradialNe
  simpa [continuumBornPauliGreenOperator,
    continuumBornPauliGreenScalarCoefficient,
    continuumBornPauliGreenPauliCoefficient, InternalSpace.pauliAxisComponent, hden] using
    (toEuclideanCLM_eq_polarPauliOperator
      (continuumBornPauliGreenDenominator
        side v m p 0 probeEnergy disorderStrength hbar)⁻¹
      (continuumBornEffectiveEnergy side v probeEnergy disorderStrength hbar)
      (continuumBornEffectiveMass side v m disorderStrength hbar)
      v p θ)

/-- Direction-indexed coefficient vector after the full polar-angle integral of the Born-dressed
`Gᴿ σₓ Gᴬ` rung. The transverse sign is specific to this retarded/advanced ordering. -/
def continuumBornRetardedAdvancedPauliXAngularCoefficient
    (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) : Fin 2 → ℂ :=
  integratedPauliSandwichCoefficients
    (continuumBornPauliGreenScalarCoefficient
      .retarded v m p 0 probeEnergy disorderStrength hbar
        (continuumBornPauliGreenDenominator_ne_zero_of_product .retarded hd))
    (continuumBornPauliGreenScalarCoefficient
      .advanced v m p 0 probeEnergy disorderStrength hbar
        (continuumBornPauliGreenDenominator_ne_zero_of_product .advanced hd))
    (continuumBornPauliGreenPauliCoefficient .z
      .retarded v m p 0 probeEnergy disorderStrength hbar
        (continuumBornPauliGreenDenominator_ne_zero_of_product .retarded hd))
    (continuumBornPauliGreenPauliCoefficient .z
      .advanced v m p 0 probeEnergy disorderStrength hbar
        (continuumBornPauliGreenDenominator_ne_zero_of_product .advanced hd))

private theorem continuous_continuumBornPauliXSandwich
    (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    Continuous (fun θ : ℝ =>
      continuumBornPauliGreenOperator .retarded v m p θ probeEnergy disorderStrength hbar hd *
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX *
        continuumBornPauliGreenOperator .advanced v m p θ probeEnergy disorderStrength hbar hd) := by
  simp_rw [fun side θ => continuumBornPauliGreenOperator_polar_eq
    side v m p θ probeEnergy disorderStrength hbar hd]
  exact ((continuous_polarPauliOperator _ _ _).fun_mul continuous_const).fun_mul
    (continuous_polarPauliOperator _ _ _)

/-- Full polar-angle Born-dressed Green-product rung at fixed radial momentum, defined from the
Cartesian Born propagator before reducing to the shared polar form. -/
noncomputable def continuumBornAngularRetardedAdvancedPauliXIntegral
    (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    DiracHilbert →L[ℂ] DiracHilbert :=
  have _hi := (continuous_continuumBornPauliXSandwich
    v m p probeEnergy disorderStrength hbar hd).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    continuumBornPauliGreenOperator .retarded v m p θ probeEnergy disorderStrength hbar hd *
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX *
      continuumBornPauliGreenOperator .advanced v m p θ probeEnergy disorderStrength hbar hd

/-- The full Born-dressed Green-product `x`-current rung closes exactly in the in-plane Pauli span. -/
theorem continuumBornAngularRetardedAdvancedPauliXIntegral_eq
    (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    continuumBornAngularRetardedAdvancedPauliXIntegral
        v m p probeEnergy disorderStrength hbar hd =
      inPlanePauliOperator
        (continuumBornRetardedAdvancedPauliXAngularCoefficient
          v m p probeEnergy disorderStrength hbar hd) := by
  have hbare : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliX = inPlanePauliOperator (![1, 0] : Fin 2 → ℂ) := by
    rw [inPlanePauliOperator_eq_toEuclideanCLM]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc := continuous_continuumBornPauliXSandwich v m p probeEnergy disorderStrength hbar hd
  have _horig := hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  simp_rw [fun side θ => continuumBornPauliGreenOperator_polar_eq
    side v m p θ probeEnergy disorderStrength hbar hd] at hc
  have _hpolar := hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  rw [hbare] at hc
  have _hi := hc.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  unfold continuumBornAngularRetardedAdvancedPauliXIntegral
  simp_rw [fun side θ => continuumBornPauliGreenOperator_polar_eq
    side v m p θ probeEnergy disorderStrength hbar hd, hbare]
  rw [integral_polarPauliOperator_inPlane_sandwich]
  simp [continuumBornRetardedAdvancedPauliXAngularCoefficient,
    inPlanePauliOperator_apply, Matrix.cons_val_zero, Matrix.cons_val_one]

/-- Real numerator multiplying the common retarded-advanced denominator product in the selected
output direction. -/
def continuumBornRetardedAdvancedPauliXAngularNumerator
    (output : Fin 2) (v m probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] : ℝ :=
  ![
    2 * Real.pi *
      (1 + continuumBornDampingScale v disorderStrength hbar ^ 2) *
      (probeEnergy ^ 2 - m ^ 2),
    8 * Real.pi * continuumBornDampingScale v disorderStrength hbar * probeEnergy * m
  ] output

/-- Closed Born angular coefficient before replacing the inverse denominator factors by their real
product. -/
private theorem continuumBornRetardedAdvancedPauliXAngularCoefficient_eq_inverseFactors
    (output : Fin 2) (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    continuumBornRetardedAdvancedPauliXAngularCoefficient
        v m p probeEnergy disorderStrength hbar hd output =
      (continuumBornRetardedAdvancedPauliXAngularNumerator output
          v m probeEnergy disorderStrength hbar : ℂ) *
        (continuumBornPauliGreenDenominator
          .retarded v m p 0 probeEnergy disorderStrength hbar)⁻¹ *
        (continuumBornPauliGreenDenominator
          .advanced v m p 0 probeEnergy disorderStrength hbar)⁻¹ := by
  have _hne (side : SpectralSide) := continuumBornPauliGreenDenominator_ne_zero_of_product side hd
  fin_cases output <;>
    simp [continuumBornRetardedAdvancedPauliXAngularCoefficient,
      continuumBornRetardedAdvancedPauliXAngularNumerator, integratedPauliSandwichCoefficients,
      pauliSandwichInPlaneCoefficients, continuumBornPauliGreenScalarCoefficient,
      continuumBornPauliGreenPauliCoefficient, InternalSpace.pauliAxisComponent,
      continuumBornEffectiveEnergy, continuumBornEffectiveMass] <;>
    ring_nf <;> simp [Complex.I_sq]
  ring

/-- Radial Green-product integrand in the selected output direction after angular reduction,
including only the polar Jacobian `p dp`. -/
def continuumBornRetardedAdvancedPauliXRadialIntegrand
    (output : Fin 2) (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) : ℂ :=
  (p : ℂ) * continuumBornRetardedAdvancedPauliXAngularCoefficient
    v m p probeEnergy disorderStrength hbar hd output

/-- Closed real-denominator form of the direction-indexed radial Green-product integrand. -/
private theorem continuumBornRetardedAdvancedPauliXRadialIntegrand_eq_closed
    (output : Fin 2) (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    continuumBornRetardedAdvancedPauliXRadialIntegrand output
        v m p probeEnergy disorderStrength hbar hd =
      ((p * continuumBornRetardedAdvancedPauliXAngularNumerator output
          v m probeEnergy disorderStrength hbar : ℝ) : ℂ) *
        (continuumBornRADenominatorProduct
          v m p probeEnergy disorderStrength hbar : ℂ)⁻¹ := by
  have _hcast := Complex.ofReal_ne_zero.mpr hd
  rw [continuumBornRetardedAdvancedPauliXRadialIntegrand,
    continuumBornRetardedAdvancedPauliXAngularCoefficient_eq_inverseFactors
      output v m p probeEnergy disorderStrength hbar hd,
    ← continuumBornPauliGreenDenominator_retarded_mul_advanced_radial_eq]
  simp [mul_inv_rev, mul_assoc, mul_comm, mul_left_comm]

/-- Real-valued form of the normalized radial current-rung integrand in either output direction. -/
def continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    (output : Fin 2) (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (_hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) : ℝ :=
  weightedMomentumMeasurePrefactor disorderStrength hbar * p *
    continuumBornRetardedAdvancedPauliXAngularNumerator output
      v m probeEnergy disorderStrength hbar *
    (continuumBornRADenominatorProduct
      v m p probeEnergy disorderStrength hbar)⁻¹

/-- The real normalized integrand agrees with the weighted complex Green-product kernel. -/
private theorem continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrand_eq_closed
    (output : Fin 2) (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar ≠ 0) :
    (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ) *
        continuumBornRetardedAdvancedPauliXRadialIntegrand output
          v m p probeEnergy disorderStrength hbar hd =
      (continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal output
        v m p probeEnergy disorderStrength hbar hd : ℂ) := by
  have _hcast := Complex.ofReal_ne_zero.mpr hd
  rw [continuumBornRetardedAdvancedPauliXRadialIntegrand_eq_closed
      output v m p probeEnergy disorderStrength hbar hd,
    continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal]
  simp [mul_assoc]

/-- The real radial Jacobian divided by the RA product is continuous at nonzero width. -/
theorem continuous_continuumBornRARadialQuotient
    {v m probeEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) :
    Continuous (fun p : ℝ => p / continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar) := by
  have hc : Continuous (fun p : ℝ => continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar) := by
    unfold continuumBornRADenominatorProduct continuumBornRADenominatorCenter
    fun_prop
  exact Continuous.div (f := fun p : ℝ => p)
    (g := fun p => continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar)
    continuous_id hc (continuumBornRADenominatorProduct_ne_zero hw)

private theorem continuous_continuumBornPauliXRadialIntegrand
    (output : Fin 2) {v m probeEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) :
    Continuous (fun p : ℝ => continuumBornRetardedAdvancedPauliXRadialIntegrand
      output v m p probeEnergy disorderStrength hbar (continuumBornRADenominatorProduct_ne_zero hw p)) := by
  have hden := continuumBornRADenominatorProduct_ne_zero hw
  have _hcast (p : ℝ) := Complex.ofReal_ne_zero.mpr (hden p)
  apply ((Complex.continuous_ofReal.comp (continuous_continuumBornRARadialQuotient hw)).mul_const
    (continuumBornRetardedAdvancedPauliXAngularNumerator output
      v m probeEnergy disorderStrength hbar : ℂ)).congr
  intro p
  rw [continuumBornRetardedAdvancedPauliXRadialIntegrand_eq_closed
    output v m p probeEnergy disorderStrength hbar (hden p)]
  simp only [Function.comp_apply, Complex.ofReal_inv, Complex.ofReal_mul, div_eq_mul_inv]
  ring

/-- The external disorder and measure prefactors preserve continuity of the normalized rung. -/
theorem continuous_continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    (output : Fin 2) {v m probeEnergy disorderStrength hbar : ℝ} [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) :
    Continuous (fun p : ℝ => continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
      output v m p probeEnergy disorderStrength hbar (continuumBornRADenominatorProduct_ne_zero hw p)) := by
  have hd := continuumBornRADenominatorProduct_ne_zero hw
  have hc := continuous_continuumBornPauliXRadialIntegrand output hw
  apply (Complex.continuous_re.comp
    (hc.const_mul (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ))).congr
  intro p
  simp only [Function.comp_apply, continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrand_eq_closed
    output v m p probeEnergy disorderStrength hbar (hd p), Complex.ofReal_re]

/-- Finite-cutoff radial Green-product coefficient in the selected in-plane output direction. -/
noncomputable def finiteCutoffContinuumBornRetardedAdvancedPauliXRadialCoefficient
    (output : Fin 2) (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) : ℂ :=
  have _hi := (continuous_continuumBornPauliXRadialIntegrand
    output hw).intervalIntegrable (μ := volume) 0 pMax
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRetardedAdvancedPauliXRadialIntegrand output
      v m p probeEnergy disorderStrength hbar (continuumBornRADenominatorProduct_ne_zero hw p)

/-- Finite-cutoff real coefficient of the fully normalized Born RA current rung in the selected
output direction. -/
noncomputable def finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient
    (output : Fin 2) (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) : ℝ :=
  have _hi := (continuous_continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    output hw).intervalIntegrable (μ := volume) 0 pMax
  ∫ p in (0 : ℝ)..pMax,
    continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal output
      v m p probeEnergy disorderStrength hbar (continuumBornRADenominatorProduct_ne_zero hw p)

/-- The orientation-sensitive transverse Green-product kernel vanishes in the massless model. -/
@[simp] theorem continuumBornRetardedAdvancedPauliXRadialIntegrand_y_massless
    (v p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hd : continuumBornRADenominatorProduct v 0 p probeEnergy disorderStrength hbar ≠ 0) :
    continuumBornRetardedAdvancedPauliXRadialIntegrand 1
      v 0 p probeEnergy disorderStrength hbar hd = 0 := by
  have _hcast := Complex.ofReal_ne_zero.mpr hd
  rw [continuumBornRetardedAdvancedPauliXRadialIntegrand_eq_closed
    1 v 0 p probeEnergy disorderStrength hbar hd]
  simp [continuumBornRetardedAdvancedPauliXAngularNumerator]

/-- The finite-cutoff orientation-sensitive transverse coefficient vanishes in the massless model. -/
@[simp] theorem finiteCutoffContinuumBornRetardedAdvancedPauliXRadialCoefficient_y_massless
    (v probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v 0 probeEnergy disorderStrength hbar ≠ 0) :
    finiteCutoffContinuumBornRetardedAdvancedPauliXRadialCoefficient 1
      v 0 probeEnergy disorderStrength hbar pMax hw = 0 := by
  have _hc := continuous_continuumBornPauliXRadialIntegrand 1 hw
  simp only [finiteCutoffContinuumBornRetardedAdvancedPauliXRadialCoefficient]
  simp_rw [fun p => continuumBornRetardedAdvancedPauliXRadialIntegrand_y_massless
    v p probeEnergy disorderStrength hbar (continuumBornRADenominatorProduct_ne_zero hw p)]
  simp

/-- The external disorder-line / physical-measure prefactor is one power of the Born damping scale:
`W /(2πℏ)² = γ v² / π²`. -/
theorem continuumBornDisorderMeasurePrefactor_eq_dampingScale
    (v disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] :
    weightedMomentumMeasurePrefactor disorderStrength hbar =
      continuumBornDampingScale v disorderStrength hbar * v ^ 2 / Real.pi ^ 2 := by
  unfold weightedMomentumMeasurePrefactor continuumBornDampingScale momentumMeasurePrefactor
  field_simp [(NeZero.ne v), (NeZero.ne hbar), Real.pi_ne_zero]
  ring

/-- Arctangent phase for a pair with nonzero resonance width. -/
def continuumBornRetardedAdvancedCurrentRungArctanPhase
    (v m p probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (_hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) : ℝ :=
  Real.arctan
    (continuumBornRADenominatorCenter v m p probeEnergy disorderStrength hbar /
      continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar)

/-- Exact longitudinal endpoint formula with the disorder normalization already cancelled against
the resonance width. This is the form adapted to the `disorderStrength → 0⁺` limit. -/
theorem finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_x_eq_arctan_normalized
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar]
    (hdisorder : disorderStrength ≠ 0)
    (hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0) :
    finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient 0
        v m probeEnergy disorderStrength hbar pMax
        (continuumBornRADenominatorWidth_ne_zero hdisorder hsum) =
      ((1 + continuumBornDampingScale v disorderStrength hbar ^ 2) *
          (probeEnergy ^ 2 - m ^ 2) /
          (2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))) *
        (continuumBornRetardedAdvancedCurrentRungArctanPhase
            v m 0 probeEnergy disorderStrength hbar
              (continuumBornRADenominatorWidth_ne_zero hdisorder hsum) -
          continuumBornRetardedAdvancedCurrentRungArctanPhase
            v m pMax probeEnergy disorderStrength hbar
              (continuumBornRADenominatorWidth_ne_zero hdisorder hsum)) := by
  have hhbar := NeZero.ne hbar
  have hv := NeZero.ne v
  have hgamma : continuumBornDampingScale v disorderStrength hbar ≠ 0 := by
    unfold continuumBornDampingScale
    exact div_ne_zero hdisorder
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hhbar)) (pow_ne_zero 2 hv))
  have hwidth : continuumBornRADenominatorWidth
      v m probeEnergy disorderStrength hbar ≠ 0 := continuumBornRADenominatorWidth_ne_zero hdisorder hsum
  have _hden := continuumBornRADenominatorProduct_ne_zero hwidth
  have _hq := continuous_continuumBornRARadialQuotient hwidth
  have _hc := continuous_continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    0 hwidth
  have _hi := _hc.intervalIntegrable (μ := volume) 0 pMax
  unfold continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    continuumBornRetardedAdvancedPauliXAngularNumerator at _hc
  simp only [Matrix.cons_val_zero] at _hc
  have _hclosed := _hc.intervalIntegrable (μ := volume) 0 pMax
  let A : ℝ :=
    (1 - continuumBornDampingScale v disorderStrength hbar ^ 2) *
      (probeEnergy ^ 2 - m ^ 2)
  let B : ℝ :=
    continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar
  have _hb (p : ℝ) : ((probeEnergy ^ 2 - m ^ 2) *
      (1 - continuumBornDampingScale v disorderStrength hbar ^ 2) - v ^ 2 * p ^ 2) ^ 2 +
      continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hwidth)).ne'
  have _hr (p : ℝ) : (A - v ^ 2 * p ^ 2) ^ 2 + B ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (show B ≠ 0 from hwidth))).ne'
  have hradial := Real.integral_radialQuadraticLorentzian_eq_arctan
    v A B pMax hv hwidth
  unfold finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient
    continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    continuumBornRetardedAdvancedPauliXAngularNumerator
  simp only [Matrix.cons_val_zero]
  let C := weightedMomentumMeasurePrefactor disorderStrength hbar *
    (2 * Real.pi * (1 + continuumBornDampingScale v disorderStrength hbar ^ 2) *
      (probeEnergy ^ 2 - m ^ 2))
  trans C * ∫ p in (0 : ℝ)..pMax,
    p / continuumBornRADenominatorProduct v m p probeEnergy disorderStrength hbar
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro p _
    dsimp [C]
    ring
  dsimp [C]
  rw [show
      (∫ p in (0 : ℝ)..pMax,
        p / continuumBornRADenominatorProduct
          v m p probeEnergy disorderStrength hbar) =
        (2 * v ^ 2 * B)⁻¹ *
          (Real.arctan ((v ^ 2 * pMax ^ 2 - A) / B) +
            Real.arctan (A / B)) by
    simpa [A, B, continuumBornRADenominatorProduct,
      continuumBornRADenominatorCenter, mul_comm] using hradial]
  unfold continuumBornRetardedAdvancedCurrentRungArctanPhase
  simp only [continuumBornRADenominatorCenter, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  rw [show (v ^ 2 * pMax ^ 2 - A) / B = -((A - v ^ 2 * pMax ^ 2) / B) by
    rw [← neg_div, neg_sub], Real.arctan_neg]
  generalize Real.arctan ((A - v ^ 2 * pMax ^ 2) / B) = θ
  generalize Real.arctan (A / B) = φ
  rw [continuumBornDisorderMeasurePrefactor_eq_dampingScale
    v disorderStrength hbar]
  dsimp [B, continuumBornRADenominatorWidth]
  field_simp [hv, hhbar, hgamma, hsum, Real.pi_ne_zero]
  ring

theorem sq_add_sq_ne_zero_of_metallic {m E : ℝ} (h : |m| < E) : E ^ 2 + m ^ 2 ≠ 0 :=
  (add_pos_of_pos_of_nonneg (sq_pos_of_pos ((abs_nonneg m).trans_lt h)) (sq_nonneg m)).ne'

/-- The weak-disorder metallic target coefficient before solving the ladder equation. -/
def continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    (m probeEnergy : ℝ) (_hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0) : ℝ :=
  (probeEnergy ^ 2 - m ^ 2) / (2 * (probeEnergy ^ 2 + m ^ 2))

end

end QuantumTheory.Models.MassiveDirac
