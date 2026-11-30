import LeanCondensedMatter.Analysis.Operator.Spectral.Resolvent
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Denominator
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.DysonShift
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Born-Dyson invertibility at nonzero external regulator

For nonzero external broadening, nonnegative scalar-disorder strength, and a nonnegative radial
cutoff, the finite-cutoff continuum Born self-energy is dissipative with the sign selected by the
spectral regulator. Consequently the corresponding Born-Dyson shift has trivial kernel. Since the
massive-Dirac Hilbert space is finite-dimensional, the shift is a unit, and its explicit Pauli
quadratic denominator is nonzero at every momentum.

This closes the invertibility boundary of the finite-`η` Born-Dyson propagator. No equality with the
exact disorder average, SCBA closure, Ward identity, or broadening/disorder limit is asserted here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

private theorem im_inner_self_pauliGreenOperatorOfRegulator_apply
    (v m px py probeEnergy regulator : ℝ) (hregulator : regulator ≠ 0)
    (ψ : DiracHilbert) :
    (inner ℂ ψ
      (pauliGreenOperatorOfRegulator v m px py probeEnergy regulator ψ)).im =
      -(regulator *
        ‖pauliGreenOperatorOfRegulator v m px py probeEnergy regulator ψ‖ ^ 2) := by
  rw [← resolvent_spectralParameterOfRegulator_eq_pauliGreenOperatorOfRegulator
    v m px py probeEnergy regulator hregulator]
  let w := resolvent (hamiltonianOperator v m px py)
    (spectralParameterOfRegulator probeEnergy regulator) ψ
  change (inner ℂ ψ w).im = -(regulator * ‖w‖ ^ 2)
  have hsymm : (inner ℂ ψ w).im = -(inner ℂ w ψ).im :=
    inner_im_symm (𝕜 := ℂ) ψ w
  rw [hsymm]
  exact congrArg Neg.neg
    (im_inner_resolvent_spectralParameterOfRegulator_apply_self
      (hamiltonianOperator v m px py) (hamiltonianOperator_isSelfAdjoint v m px py)
      probeEnergy regulator hregulator ψ)

/-- The arbitrary-regulator finite-cutoff continuum Born self-energy is dissipative: in the
physicists' quadratic-form orientation `⟪ψ,Σψ⟫`, its imaginary part has sign opposite to the signed
spectral regulator. -/
theorem finiteCutoffContinuumBornSelfEnergyOfRegulator_dissipative
    (v m probeEnergy regulator disorderStrength hbar pMax : ℝ)
    (hregulator : regulator ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) (ψ : DiracHilbert) :
    regulator *
      (inner ℂ ψ
        (finiteCutoffContinuumBornSelfEnergyOfRegulator
          v m probeEnergy regulator disorderStrength hbar pMax ψ)).im ≤ 0 := by
  have hpoint (p : ℝ) :
      regulator * (inner ℂ ψ (pauliGreenOperatorOfRegulator
        v m p 0 probeEnergy regulator ψ)).im ≤ 0 := by
    rw [im_inner_self_pauliGreenOperatorOfRegulator_apply
      v m p 0 probeEnergy regulator hregulator ψ, mul_neg, ← mul_assoc, ← pow_two]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  unfold finiteCutoffContinuumBornSelfEnergyOfRegulator
  apply QuantumTheory.signed_im_inner_smul_nonpos
  · exact mul_nonneg hdisorder (by
      unfold fullAngleMomentumMeasurePrefactor momentumMeasurePrefactor
      positivity)
  unfold finiteCutoffContinuumBornGreenIntegralOfRegulator
  apply QuantumTheory.signed_im_inner_intervalIntegral_nonpos _ _ _ _ _ hpMax
  · exact (continuous_continuumBornRadialGreenKernelOfRegulator
      v m probeEnergy regulator hregulator).intervalIntegrable 0 pMax
  intro p hp
  rw [continuumBornRadialGreenKernelOfRegulator,
    inversionSymmetrizedPauliGreenOperatorOfRegulator,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, neg_zero]
  apply QuantumTheory.signed_im_inner_smul_nonpos _ _ _ _ hp.1
  apply QuantumTheory.signed_im_inner_smul_nonpos _ _ _ _ (by norm_num)
  exact QuantumTheory.signed_im_inner_add_nonpos _ _ _ _ (hpoint p) (hpoint (-p))

private theorem finiteCutoffContinuumBornDysonShiftOperator_isUnit
    (side : SpectralSide)
    (v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    IsUnit
      (finiteCutoffContinuumBornDysonShiftOperator
        side v m px py probeEnergy broadening disorderStrength hbar pMax) := by
  have hreg : (spectralParameter side probeEnergy broadening).im ≠ 0 := by
    rw [spectralParameter_im]
    exact side.regulator_ne_zero hbroadening
  have hdiss : ∀ ψ : DiracHilbert,
      (spectralParameter side probeEnergy broadening).im *
        (inner ℂ ψ (finiteCutoffContinuumBornSelfEnergy
          side v m probeEnergy broadening disorderStrength hbar pMax ψ)).im ≤ 0 := by
    intro ψ
    simpa [spectralParameter_im, finiteCutoffContinuumBornSelfEnergy] using
      finiteCutoffContinuumBornSelfEnergyOfRegulator_dissipative
        v m probeEnergy (side.regulator broadening) disorderStrength hbar pMax
        (side.regulator_ne_zero hbroadening) hdisorder hpMax ψ
  simpa only [finiteCutoffContinuumBornDysonShiftOperator] using
    QuantumTheory.dissipativeSpectralShift_isUnit
      (hamiltonianOperator v m px py)
      (finiteCutoffContinuumBornSelfEnergy
        side v m probeEnergy broadening disorderStrength hbar pMax)
      (hamiltonianOperator_isSelfAdjoint v m px py)
      (spectralParameter side probeEnergy broadening) hreg hdiss

/-- In the finite-broadening regime with nonnegative scalar disorder and radial cutoff, the
finite-cutoff Born-Dyson quadratic denominator is nonzero at every momentum. -/
theorem finiteCutoffContinuumBornDysonDenominator_ne_zero
    (side : SpectralSide)
    (v m px py probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonDenominator
      side v m px py probeEnergy broadening disorderStrength hbar pMax ≠ 0 := by
  let M := finiteCutoffContinuumBornDysonShiftMatrix
    side v m px py probeEnergy broadening disorderStrength hbar pMax
  let φ : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert) := Matrix.toEuclideanCLM
  have hmatrixUnit : IsUnit M := by
    apply (isUnit_map_iff φ M).mp
    change IsUnit (matrixOperator M)
    rw [← finiteCutoffContinuumBornDysonShiftOperator_eq_matrix
      side v m px py probeEnergy broadening disorderStrength hbar pMax hbroadening]
    exact finiteCutoffContinuumBornDysonShiftOperator_isUnit
      side v m px py probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have hdet : M.det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det M).mp hmatrixUnit)
  simpa only [M, finiteCutoffContinuumBornDysonShiftMatrix_det] using hdet


/-- The finite-broadening retarded and advanced massive-Dirac Dyson spectral
centers are distinct in the metallic-center region. The real part of the
retarded center is positive, so if its imaginary part vanished there would
be a pole at real momentum. Dyson invertibility excludes that pole; spectral
conjugation then makes the advanced-minus-retarded center gap nonzero.
No zero-broadening, disorder, or cutoff limit is taken. -/
theorem finiteCutoffContinuumBornDysonRadial_center_gap_ne_zero_of_re_pos
    (v m probeEnergy broadening disorderStrength hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax)
    (hcenterR : 0 <
      (finiteCutoffContinuumBornEffectiveEnergy
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
        finiteCutoffContinuumBornEffectiveMass
          .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2).re) :
    (finiteCutoffContinuumBornEffectiveEnergy
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
      finiteCutoffContinuumBornEffectiveMass
        .advanced v m probeEnergy broadening disorderStrength hbar pMax ^ 2) -
    (finiteCutoffContinuumBornEffectiveEnergy
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2 -
      finiteCutoffContinuumBornEffectiveMass
        .retarded v m probeEnergy broadening disorderStrength hbar pMax ^ 2) ≠ 0 := by
  let energyR := finiteCutoffContinuumBornEffectiveEnergy
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let energyA := finiteCutoffContinuumBornEffectiveEnergy
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  let massR := finiteCutoffContinuumBornEffectiveMass
    .retarded v m probeEnergy broadening disorderStrength hbar pMax
  let massA := finiteCutoffContinuumBornEffectiveMass
    .advanced v m probeEnergy broadening disorderStrength hbar pMax
  have hden (p : ℝ) : massiveDiracRadialDenominator v p energyR massR ≠ 0 := by
    rw [finiteCutoffContinuumBornDysonDenominator_eq_radial]
    exact finiteCutoffContinuumBornDysonDenominator_ne_zero
      .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax
  have him : (energyR ^ 2 - massR ^ 2).im ≠ 0 :=
    massiveDiracRadialCenter_im_ne_zero_of_re_pos
      v (energyR ^ 2 - massR ^ 2) hvelocity hcenterR
      (fun p => by simpa only [massiveDiracRadialDenominator] using hden p)
  have hstar : star (energyR ^ 2 - massR ^ 2) = energyA ^ 2 - massA ^ 2 := by
    have hx := star_finiteCutoffContinuumBornDysonDenominator
      .retarded v m 0 0 probeEnergy broadening disorderStrength hbar pMax hbroadening
    simpa [finiteCutoffContinuumBornDysonDenominator, SpectralSide.opposite,
      energyR, energyA, massR, massA] using hx
  intro hgap
  apply him
  apply Complex.conj_eq_iff_im.mp
  exact hstar.trans (sub_eq_zero.mp hgap)

end

end QuantumTheory.Models.MassiveDirac
