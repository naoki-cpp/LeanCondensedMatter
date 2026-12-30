import LeanCondensedMatter.Models.MassiveDirac.Disorder.Born.Damping
import LeanCondensedMatter.Transport.Core.ScatteringRate
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Massive-Dirac Born single-particle scattering rate and lifetime

The microscopic upper-band single-particle scattering rate follows directly from the
on-shell Born damping width, with the convention `1 / τ_sp = 2 Γ_Born / ℏ`.
The generic damping convention and reciprocal lifetime belong to
QuantumTheory.ScatteringRate. This layer does not introduce
the current-relaxing angular weight `1 - cos θ` or a transport lifetime.

The separate `Disorder.TransportRate` module uses these quantities to compare
single-particle and transport scattering in the scalar-disorder model.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- Upper-band Born single-particle scattering rate derived from the on-shell damping half-width.

This is the convention `1 / τ_sp = 2 Γ_Born / ℏ`. It is a model-specific microscopic output, not
the phenomenological current-relaxation time `τ_tr`. -/
def continuumBornUpperBandSingleParticleScatteringRate
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] (hhbar : hbar ≠ 0) (hF : fermiEnergy ≠ 0) : ℝ :=
  scatteringRateOfDamping hbar (continuumBornUpperBandDampingEnergy
    v m fermiEnergy disorderStrength hbar hF) hhbar

/-- Closed physical-momentum expression for the upper-band Born single-particle scattering rate. -/
theorem continuumBornUpperBandSingleParticleScatteringRate_eq
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (_hv : v ≠ 0) (hhbar : hbar ≠ 0) (hF : fermiEnergy ≠ 0) :
    continuumBornUpperBandSingleParticleScatteringRate
        v m fermiEnergy disorderStrength hbar hhbar hF =
      disorderStrength / (2 * hbar ^ 3 * v ^ 2) *
        (fermiEnergy + m ^ 2 / fermiEnergy) := by
  unfold continuumBornUpperBandSingleParticleScatteringRate scatteringRateOfDamping
  rw [continuumBornUpperBandDampingEnergy_eq v m fermiEnergy disorderStrength hbar hF]
  unfold continuumBornDampingScale
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The Born single-particle scattering rate is positive for positive `ℏ` and positive disorder
strength in the strict metallic regime `|m| < εF`. -/
theorem continuumBornUpperBandSingleParticleScatteringRate_pos
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar) (hdisorder : 0 < disorderStrength)
    (hmF : |m| < fermiEnergy) :
    0 < continuumBornUpperBandSingleParticleScatteringRate
      v m fermiEnergy disorderStrength hbar hhbar.ne' ((abs_nonneg m).trans_lt hmF).ne' := by
  exact (scatteringRateOfDamping_pos_iff hhbar).mpr
    (continuumBornUpperBandDampingEnergy_pos
      v m fermiEnergy disorderStrength hbar
      hvelocity (ne_of_gt hhbar) hdisorder hmF)

end

end QuantumTheory.Models.MassiveDirac
