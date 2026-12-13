import LeanCondensedMatter.QuantumTheory.ScatteringRate
import LeanCondensedMatter.Transport.Analysis.RelaxationTime
import LeanCondensedMatter.Models.MassiveDirac.Disorder.SingleParticleRate
import LeanCondensedMatter.Transport.Analysis.FermiSurface
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Metallic upper-band Born transport scattering

The single-particle scattering rate and lifetime follow from Born damping in
`Disorder.SingleParticleRate`. This module owns the upper-band transport scattering rate and
lifetime for short-range scalar disorder, using the same Fermi-circle normalization and
the additional current-relaxing factor `1 - cos θ`.

For `|m| < ε_F`, the gauge-independent upper-band projector overlap reduces to

```text
W(θ) = [1 + m²/ε_F² + (1 - m²/ε_F²) cos θ] / 2,
```

so the unweighted and transport-weighted angular means
give the relation between `τ_sp` and `τ_tr` (Ado et al., arXiv:1710.09354,
Eqs. (18)–(20), white-noise disorder). Normalize the angular weights before
multiplying by the common rate prefactor. This avoids dividing by a vanishing
scattering rate; at zero disorder the totalized reciprocal is not a physical lifetime.
No Kubo ladder equation, Ward identity, crossed diagram, or identification with the exact disorder-
averaged conductivity is claimed here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- Write the model-specific projector overlap as an affine first cosine harmonic. -/
private theorem upperBandFermiSurfaceScalarOverlapWeight_eq_affineCosine
    (v m fermiEnergy : ℝ) :
    upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy =
      (fun θ : ℝ =>
        (1 + m ^ 2 / fermiEnergy ^ 2) / 2 +
          ((1 - m ^ 2 / fermiEnergy ^ 2) / 2) * Real.cos θ) := by
  funext θ
  unfold upperBandFermiSurfaceScalarOverlapWeight
  ring

/-- Upper-band overlap factor in the single-particle Born rate. -/
def isotropicUpperBandSingleParticleAngularWeight
    (v m fermiEnergy : ℝ) : ℝ :=
  AngularHarmonics.circleMean
    (upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy)

/-- The unweighted scalar-disorder overlap average is `(1 + m²/ε_F²)/2`. -/
theorem isotropicUpperBandSingleParticleAngularWeight_eq
    (v m fermiEnergy : ℝ) :
    isotropicUpperBandSingleParticleAngularWeight v m fermiEnergy =
      (1 + m ^ 2 / fermiEnergy ^ 2) / 2 := by
  unfold isotropicUpperBandSingleParticleAngularWeight
  rw [upperBandFermiSurfaceScalarOverlapWeight_eq_affineCosine,
    AngularHarmonics.circleMean_affineCosine]

/-- The dimensionless loss weight stays positive even when the common rate vanishes. -/
theorem isotropicUpperBandSingleParticleAngularWeight_pos (v m fermiEnergy : ℝ) :
    0 < isotropicUpperBandSingleParticleAngularWeight v m fermiEnergy := by
  rw [isotropicUpperBandSingleParticleAngularWeight_eq]
  positivity

/-- Upper-band transport mean, weighted by `1 - cos θ`. -/
def isotropicUpperBandTransportAngularWeight
    (v m fermiEnergy : ℝ) : ℝ :=
  circleTransportRate (upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy)

/-- The scalar-disorder transport angular weight is `(1 + 3 m²/ε_F²)/4`. -/
theorem isotropicUpperBandTransportAngularWeight_eq
    (v m fermiEnergy : ℝ) :
    isotropicUpperBandTransportAngularWeight v m fermiEnergy =
      (1 + 3 * (m ^ 2 / fermiEnergy ^ 2)) / 4 := by
  unfold isotropicUpperBandTransportAngularWeight circleTransportRate
  rw [upperBandFermiSurfaceScalarOverlapWeight_eq_affineCosine]
  have h (θ : ℝ) : 1 - Real.cos θ = 1 + (-1) * Real.cos θ := by ring
  simp_rw [h]
  rw [AngularHarmonics.circleMean_mul_affineCosine]
  ring

/-- Common continuum Born Fermi-circle rate prefactor after isolating the dimensionless projector
angular weight. Its normalization is checked below against the already-derived self-energy rate. -/
def continuumBornUpperBandFermiCircleRatePrefactor
    (v fermiEnergy disorderStrength hbar : ℝ) : ℝ :=
  disorderStrength * fermiEnergy / (hbar ^ 3 * v ^ 2)

/-- The microscopic single-particle rate factorizes into the common Fermi-circle prefactor and the
unweighted projector-overlap average. -/
theorem continuumBornUpperBandSingleParticleScatteringRate_eq_prefactor_mul_angularWeight
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandSingleParticleScatteringRate
        v m fermiEnergy disorderStrength hbar =
      continuumBornUpperBandFermiCircleRatePrefactor
          v fermiEnergy disorderStrength hbar *
        isotropicUpperBandSingleParticleAngularWeight v m fermiEnergy := by
  rw [continuumBornUpperBandSingleParticleScatteringRate_eq,
    isotropicUpperBandSingleParticleAngularWeight_eq]
  unfold continuumBornUpperBandFermiCircleRatePrefactor
  simp only [div_eq_mul_inv, mul_inv]
  field_simp [hfermiEnergy]

/-- Upper-band Born transport scattering rate obtained from the same microscopic scalar-disorder
normalization as `1/τ_sp`, but with the current-relaxing `1 - cos θ` angular weight. -/
def continuumBornUpperBandTransportScatteringRate
    (v m fermiEnergy disorderStrength hbar : ℝ) : ℝ :=
  continuumBornUpperBandFermiCircleRatePrefactor
      v fermiEnergy disorderStrength hbar *
    isotropicUpperBandTransportAngularWeight v m fermiEnergy

/-- The microscopic Fermi-circle collision acts on every first angular
harmonic with the negative transport scattering rate. The prefactor is the
same one checked against single-particle Born damping above. -/
theorem continuumBornUpperBandCollision_firstHarmonic
    (v m fermiEnergy disorderStrength hbar a b φ : ℝ) :
    continuumBornUpperBandFermiCircleRatePrefactor v fermiEnergy disorderStrength hbar *
      circleCollision (upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy)
        (fun θ => a * Real.cos θ + b * Real.sin θ) φ =
      -continuumBornUpperBandTransportScatteringRate v m fermiEnergy disorderStrength hbar *
        (a * Real.cos φ + b * Real.sin φ) := by
  have hW : Continuous (upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy) := by
    rw [upperBandFermiSurfaceScalarOverlapWeight_eq_affineCosine]
    exact continuous_const.add (continuous_const.mul Real.continuous_cos)
  have hsym : ∀ θ, upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy (2 * Real.pi - θ) =
      upperBandFermiSurfaceScalarOverlapWeight v m fermiEnergy θ := by
    intro θ
    simp only [upperBandFermiSurfaceScalarOverlapWeight, Real.cos_two_pi_sub]
  rw [circleCollision_firstHarmonic _ hW hsym]
  unfold continuumBornUpperBandTransportScatteringRate isotropicUpperBandTransportAngularWeight
  ring

/-- Closed physical-momentum expression for the upper-band Born transport scattering rate. -/
theorem continuumBornUpperBandTransportScatteringRate_eq
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandTransportScatteringRate
        v m fermiEnergy disorderStrength hbar =
      disorderStrength / (4 * hbar ^ 3 * v ^ 2) *
        (fermiEnergy + 3 * m ^ 2 / fermiEnergy) := by
  rw [continuumBornUpperBandTransportScatteringRate,
    isotropicUpperBandTransportAngularWeight_eq v m fermiEnergy]
  unfold continuumBornUpperBandFermiCircleRatePrefactor
  field_simp [hvelocity, hhbar, hfermiEnergy]

/-- The Born transport scattering rate is positive for positive disorder strength and positive
`ℏ` in the strict metallic regime `|m| < εF`. -/
theorem continuumBornUpperBandTransportScatteringRate_pos
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    0 < continuumBornUpperBandTransportScatteringRate
      v m fermiEnergy disorderStrength hbar := by
  have hfermiPos : 0 < fermiEnergy := lt_of_le_of_lt (abs_nonneg m) hmF
  rw [continuumBornUpperBandTransportScatteringRate_eq
    v m fermiEnergy disorderStrength hbar hvelocity (ne_of_gt hhbar)
    (ne_of_gt hfermiPos)]
  positivity

/-- The ratio of the two dimensionless collision weights, independent of the common
rate prefactor. Its reciprocal dresses the projected current in the metallic regime. -/
theorem isotropicUpperBandTransportAngularWeight_div_singleParticleAngularWeight
    (v m fermiEnergy : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    isotropicUpperBandTransportAngularWeight v m fermiEnergy /
      isotropicUpperBandSingleParticleAngularWeight v m fermiEnergy =
      (fermiEnergy ^ 2 + 3 * m ^ 2) / (2 * (fermiEnergy ^ 2 + m ^ 2)) := by
  rw [isotropicUpperBandTransportAngularWeight_eq, isotropicUpperBandSingleParticleAngularWeight_eq]
  field_simp
  ring

/-- The rate comparison in multiplicative form, without dividing by a scattering rate. -/
theorem continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate
    (v m fermiEnergy disorderStrength hbar : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandTransportScatteringRate v m fermiEnergy disorderStrength hbar =
      (fermiEnergy ^ 2 + 3 * m ^ 2) / (2 * (fermiEnergy ^ 2 + m ^ 2)) *
        continuumBornUpperBandSingleParticleScatteringRate v m fermiEnergy disorderStrength hbar := by
  rw [continuumBornUpperBandSingleParticleScatteringRate_eq_prefactor_mul_angularWeight
        _ _ _ _ _ hfermiEnergy,
    ← isotropicUpperBandTransportAngularWeight_div_singleParticleAngularWeight v _ _ hfermiEnergy,
    continuumBornUpperBandTransportScatteringRate, mul_left_comm,
    div_mul_cancel₀ _ (isotropicUpperBandSingleParticleAngularWeight_pos v m fermiEnergy).ne']

/-- Upper-band Born transport lifetime, defined as the reciprocal of the derived transport rate. -/
def continuumBornUpperBandTransportLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ) : ℝ :=
  (continuumBornUpperBandTransportScatteringRate
    v m fermiEnergy disorderStrength hbar)⁻¹

/-- The microscopic Born transport lifetime is positive in the physical metallic regime. -/
theorem continuumBornUpperBandTransportLifetime_pos
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    0 < continuumBornUpperBandTransportLifetime
      v m fermiEnergy disorderStrength hbar := by
  unfold continuumBornUpperBandTransportLifetime
  exact inv_pos.mpr
    (continuumBornUpperBandTransportScatteringRate_pos
      v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF)

/-- Transport lifetime as a vertex factor times the single-particle lifetime.
Only the angular weight is cancelled, never the common scattering rate. -/
theorem continuumBornUpperBandTransportLifetime_eq_factor_mul_singleParticleLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ) (hfermiEnergy : fermiEnergy ≠ 0) :
    continuumBornUpperBandTransportLifetime v m fermiEnergy disorderStrength hbar =
      (2 * (fermiEnergy ^ 2 + m ^ 2) / (fermiEnergy ^ 2 + 3 * m ^ 2)) *
        lifetimeOfDamping hbar (continuumBornUpperBandDampingEnergy
          v m fermiEnergy disorderStrength hbar) := by
  rw [continuumBornUpperBandTransportLifetime,
    continuumBornUpperBandTransportRate_eq_factor_mul_singleParticleRate _ _ _ _ _ hfermiEnergy,
    mul_inv, inv_div]
  rfl

/-- Package the microscopic Born transport lifetime as the generic positive current-relaxation datum
consumed by the longitudinal RTA benchmark. This bridge does not identify the derivation with a
Kubo ladder resummation; it only records the positive scalar lifetime obtained from the Born angular
transport kernel above. -/
def continuumBornUpperBandPositiveTransportLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) : PositiveTransportLifetime where
  lifetime := continuumBornUpperBandTransportLifetime
    v m fermiEnergy disorderStrength hbar
  lifetime_pos := continuumBornUpperBandTransportLifetime_pos
    v m fermiEnergy disorderStrength hbar hvelocity hhbar hdisorder hmF

end

end QuantumTheory.Models.MassiveDirac
