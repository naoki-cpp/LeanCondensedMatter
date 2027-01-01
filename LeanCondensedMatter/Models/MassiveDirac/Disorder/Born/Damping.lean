import LeanCondensedMatter.Models.MassiveDirac.TransportDomain
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Boundary
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.RadialKernel
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Continuum Born damping

This module consumes the complex finite-cutoff Born boundary values, projects the scalar and `σ_z`
channels to their damping-generating imaginary parts, then carries them through the physical
continuum prefactor and the upper-band Fermi-surface projection. The projected half-width is

```text
Γ_Born = disorderStrength / (4 ℏ² v²) * (ε_F + m² / ε_F).
```

For white noise, Ado et al., arXiv:1710.09354, Eqs. (6)–(9), use `Γ` for the imaginary
part of the *quadratic* retarded denominator. Dividing by `2ε_F` gives the half-width
above, not a transport rate. All broadening limits here are at fixed cutoff.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

open Filter
open ContinuousLinearMap

/-- Physical momentum measure times the magnitude of the imaginary radial limit. -/
theorem continuumBornDampingScale_eq_selfEnergyPrefactor
    (v disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] :
    continuumBornDampingScale v disorderStrength hbar =
      (disorderStrength * fullAngleMomentumMeasurePrefactor hbar) *
        (((2 : ℝ) * v ^ 2)⁻¹ * Real.pi) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold continuumBornDampingScale fullAngleMomentumMeasurePrefactor momentumMeasurePrefactor
  field_simp [(NeZero.ne hbar), (NeZero.ne v), hpi]
  ring

/-- The physical continuum prefactor rescales the metallic imaginary limit of either
surviving Pauli channel. -/
theorem tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_im_broadening_zero
    (channel : DiagonalPauliComponent) (side : SpectralSide)
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    have _hv : v ≠ 0 := velocity_ne_zero_of_cutoff hmetal hcutoff
    Tendsto
      (fun broadening : ℝ =>
        (finiteCutoffContinuumBornSelfEnergyCoefficient
          channel side v m probeEnergy broadening disorderStrength hbar pMax).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((disorderStrength * fullAngleMomentumMeasurePrefactor hbar) *
        ((match channel with | .scalar => probeEnergy | .z => m) *
          (-(((2 : ℝ) * v ^ 2)⁻¹) * (side.sign * Real.pi))))) := by
  intro hvelocity
  have h := Complex.continuous_im.continuousAt.tendsto.comp
    (tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_broadening_zero
      channel side v m probeEnergy disorderStrength hbar pMax hmetal hcutoff)
  cases channel <;>
    simpa [Function.comp_def, bornSelfEnergyChannelWeight,
      bornSelfEnergyChannelWeightOfRegulator, SpectralSide.regulator,
      spectralParameterOfRegulator, Complex.mul_im,
      finiteCutoffContinuumBornDenominatorIntegralBoundaryValue_im
        side v m probeEnergy pMax hmetal hcutoff] using h

/-- Retarded continuum Born self-energy projected onto the upper-band Fermi-surface state through
its gauge-independent rank-one projector. -/
noncomputable def finiteCutoffContinuumBornRetardedUpperBandFermiProjection
    (v m fermiEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hmF : |m| ≤ fermiEnergy) : ℂ :=
  finiteDimensionalOperatorTrace
    (bandProjectorOperator .upper v m (metallicFermiRadius v m fermiEnergy hvelocity hmF) 0 *
      finiteCutoffContinuumBornSelfEnergy .retarded
        v m fermiEnergy broadening disorderStrength hbar pMax)

/-- At nonzero broadening, the actual upper-band projector trace of the retarded Born self-energy
reduces to the scalar Pauli coefficient plus `m / ε_F` times the `σ_z` coefficient. -/
theorem finiteCutoffContinuumBornRetardedUpperBandFermiProjection_eq
    (v m fermiEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hvelocity : v ≠ 0) (hmF : |m| ≤ fermiEnergy) (hF : fermiEnergy ≠ 0)
    (hbroadening : broadening ≠ 0) :
    finiteCutoffContinuumBornRetardedUpperBandFermiProjection
        v m fermiEnergy broadening disorderStrength hbar pMax hvelocity hmF =
      finiteCutoffContinuumBornSelfEnergyCoefficient .scalar .retarded
          v m fermiEnergy broadening disorderStrength hbar pMax +
        (((m / fermiEnergy : ℝ) : ℂ) *
          finiteCutoffContinuumBornSelfEnergyCoefficient .z .retarded
            v m fermiEnergy broadening disorderStrength hbar pMax) := by
  have henergy := energy_metallicFermiRadius v m fermiEnergy hvelocity hmF
  have _hne : energy v m (metallicFermiRadius v m fermiEnergy hvelocity hmF) 0 ≠ 0 :=
    fun h => hF (henergy.symm.trans h)
  have htraceOne :
      finiteDimensionalOperatorTrace
          (bandProjectorOperator .upper v m (metallicFermiRadius v m fermiEnergy hvelocity hmF) 0) = 1 := by
    rw [bandProjectorOperator, finiteDimensionalOperatorTrace_toEuclideanCLM,
      trace_bandProjector]
  have htraceZ :
      finiteDimensionalOperatorTrace
          (bandProjectorOperator .upper v m (metallicFermiRadius v m fermiEnergy hvelocity hmF) 0 *
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) InternalSpace.pauliZ) =
        ((m / energy v m (metallicFermiRadius v m fermiEnergy hvelocity hmF) 0 : ℝ) : ℂ) := by
    unfold bandProjectorOperator
    rw [← map_mul, finiteDimensionalOperatorTrace_toEuclideanCLM,
      bandProjector_eq_pauliCombination, TwoBand.projectorCoefficient_eq _ _hne, smul_mul_assoc, add_mul, one_mul]
    rw [show InternalSpace.pauliZ = InternalSpace.pauliBasis .z by rfl]
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm]
    simp [InternalSpace.trace_pauliBasis_mul_pauliCombination,
      diracPauliCoefficients, InternalSpace.pauliAxisComponent]
    ring
  unfold finiteCutoffContinuumBornRetardedUpperBandFermiProjection
  rw [finiteCutoffContinuumBornSelfEnergy_eq .retarded
    v m fermiEnergy broadening disorderStrength hbar pMax hbroadening]
  rw [mul_add, mul_smul_comm, mul_smul_comm]
  simp only [mul_one]
  rw [map_add, map_smul, map_smul, htraceOne, htraceZ]
  rw [henergy]
  ring

/-- Upper-band pole half-width from the quadratic denominator at the Fermi energy. -/
def continuumBornUpperBandDampingEnergy
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] (_hF : fermiEnergy ≠ 0) : ℝ :=
  continuumBornRADenominatorWidth v m fermiEnergy disorderStrength hbar / (2 * fermiEnergy)

/-- The half-width has the scalar and mass contributions of the projector trace. -/
theorem continuumBornUpperBandDampingEnergy_eq
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] (hF : fermiEnergy ≠ 0) :
    continuumBornUpperBandDampingEnergy v m fermiEnergy disorderStrength hbar hF =
      continuumBornDampingScale v disorderStrength hbar *
        (fermiEnergy + m ^ 2 / fermiEnergy) := by
  unfold continuumBornUpperBandDampingEnergy continuumBornRADenominatorWidth
  field_simp [hF]

/-- Nonzero disorder gives nonzero damping at every nonzero Fermi energy. -/
theorem continuumBornUpperBandDampingEnergy_ne_zero
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hF : fermiEnergy ≠ 0) (hdisorder : disorderStrength ≠ 0) :
    continuumBornUpperBandDampingEnergy v m fermiEnergy disorderStrength hbar hF ≠ 0 :=
  div_ne_zero (continuumBornRADenominatorWidth_ne_zero hdisorder (by positivity))
    (mul_ne_zero two_ne_zero hF)

/-- The upper-band Born damping energy is strictly positive for positive disorder strength in the
strict metallic regime `|m| < εF`. -/
theorem continuumBornUpperBandDampingEnergy_pos
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    0 < continuumBornUpperBandDampingEnergy
      v m fermiEnergy disorderStrength hbar ((abs_nonneg m).trans_lt hmF).ne' := by
  have hfermi : 0 < fermiEnergy := lt_of_le_of_lt (abs_nonneg m) hmF
  have hhbarSq : 0 < hbar ^ 2 := sq_pos_of_ne_zero (NeZero.ne hbar)
  have hvelocitySq : 0 < v ^ 2 := sq_pos_of_ne_zero (NeZero.ne v)
  unfold continuumBornUpperBandDampingEnergy continuumBornRADenominatorWidth continuumBornDampingScale
  positivity

/-- At fixed finite cutoff beyond the upper-band Fermi circle, the projected retarded Born
self-energy has the metallic zero-broadening imaginary limit before simplifying the continuum
measure prefactor. -/
theorem tendsto_finiteCutoffContinuumBornRetardedUpperBandFermiProjection_im_broadening_zero
    (v m fermiEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmF : |m| < fermiEnergy)
    (hcutoff : fermiEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    have hvelocity : v ≠ 0 := velocity_ne_zero_of_cutoff hmF hcutoff
    Tendsto
      (fun broadening : ℝ =>
        (finiteCutoffContinuumBornRetardedUpperBandFermiProjection
          v m fermiEnergy broadening disorderStrength hbar pMax hvelocity hmF.le).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (-((disorderStrength * fullAngleMomentumMeasurePrefactor hbar) *
          (((2 : ℝ) * v ^ 2)⁻¹ * Real.pi) *
            (fermiEnergy + m ^ 2 / fermiEnergy)))) := by
  intro hvelocity
  have hcoeff (channel : DiagonalPauliComponent) :=
    tendsto_finiteCutoffContinuumBornSelfEnergyCoefficient_im_broadening_zero
      channel .retarded v m fermiEnergy disorderStrength hbar pMax hmF hcutoff
  have hsum := (hcoeff .scalar).add ((hcoeff .z).const_mul (m / fermiEnergy))
  convert hsum.congr' (f₂ := fun broadening =>
    (finiteCutoffContinuumBornRetardedUpperBandFermiProjection
      v m fermiEnergy broadening disorderStrength hbar pMax hvelocity hmF.le).im) ?_ using 2
  · simp only [SpectralSide.sign, one_mul]
    ring
  · filter_upwards [self_mem_nhdsWithin] with broadening hbroadening
    rw [finiteCutoffContinuumBornRetardedUpperBandFermiProjection_eq
      v m fermiEnergy broadening disorderStrength hbar pMax hvelocity hmF.le
      ((abs_nonneg m).trans_lt hmF).ne' (ne_of_gt hbroadening)]
    simp

/-- With the physical momentum measure simplified, the projected retarded self-energy approaches
minus the positive Born damping energy. -/
theorem tendsto_finiteCutoffContinuumBornRetardedUpperBandFermiProjection_im_dampingEnergy
    (v m fermiEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hmF : |m| < fermiEnergy)
    (hcutoff : fermiEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmF hcutoff⟩
    Tendsto
      (fun broadening : ℝ =>
        (finiteCutoffContinuumBornRetardedUpperBandFermiProjection
          v m fermiEnergy broadening disorderStrength hbar pMax (NeZero.ne v) hmF.le).im)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-continuumBornUpperBandDampingEnergy
        v m fermiEnergy disorderStrength hbar ((abs_nonneg m).trans_lt hmF).ne')) := by
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmF hcutoff⟩
  simpa only [continuumBornUpperBandDampingEnergy_eq v m fermiEnergy disorderStrength hbar
      (ne_of_gt ((abs_nonneg m).trans_lt hmF)),
    continuumBornDampingScale_eq_selfEnergyPrefactor v disorderStrength hbar] using
    tendsto_finiteCutoffContinuumBornRetardedUpperBandFermiProjection_im_broadening_zero
      v m fermiEnergy disorderStrength hbar pMax hmF hcutoff

end

end QuantumTheory.Models.MassiveDirac
