import Mathlib.MeasureTheory.Integral.IntervalAverage
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Models.MassiveDirac.Model.Kinematics
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Massive-Dirac Fermi-surface geometry

The radial band dispersion, monotonicity, metallic Fermi radius, on-shell energy, and isotropic
Fermi-surface velocity averages and projector overlaps follow from the clean Hamiltonian and do not require a choice
of temperature or occupation law. Occupied regions and Fermi-step statements are downstream
in `Model.Occupation`; scalar-disorder relaxation rates remain downstream in
`Disorder.TransportRate`.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

/-- Massive-Dirac band energy on the radial momentum coordinate used by the isotropic transport
reduction. Downstream Fermi-surface statements restrict this coordinate to the nonnegative axis. -/
def radialBandEnergy (v m : ℝ) (band : TwoBand) (p : ℝ) : ℝ :=
  bandEnergy band v m p 0

/-- Positive radial energy is strictly increasing on the nonnegative axis when `v ≠ 0`. -/
theorem strictMonoOn_energy_radial (v m : ℝ) (hv : v ≠ 0) :
    StrictMonoOn (fun p : ℝ => energy v m p 0) (Set.Ici 0) := by
  intro p hp q hq hpq
  refine (sq_lt_sq₀ (energy_nonneg v m p 0) (energy_nonneg v m q 0)).mp ?_
  simp only [energy_sq, energySq, zero_pow (by decide : 2 ≠ 0), add_zero]
  exact add_lt_add_left
    (mul_lt_mul_of_pos_left ((sq_lt_sq₀ hp hq).mpr hpq) (sq_pos_of_ne_zero hv)) _

/-- Metallic upper-band Fermi radius for the massive-Dirac dispersion,
`p_F = sqrt(ε_F² - m²) / |v|`. -/
def metallicFermiRadius (v m fermiEnergy : ℝ) (_hv : v ≠ 0)
    (_hmF : |m| ≤ fermiEnergy) : ℝ :=
  Real.sqrt (fermiEnergy ^ 2 - m ^ 2) / |v|

/-- At or above the upper band edge the Fermi radius is nonnegative. -/
theorem metallicFermiRadius_nonneg
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    0 ≤ metallicFermiRadius v m fermiEnergy hv hmF := by
  unfold metallicFermiRadius
  exact div_nonneg (Real.sqrt_nonneg _) (abs_nonneg v)

/-- Above the upper band edge the Fermi circle has strictly positive radius. -/
theorem metallicFermiRadius_pos
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| < fermiEnergy) :
    0 < metallicFermiRadius v m fermiEnergy hv hmF.le := by
  have hgap : 0 < fermiEnergy ^ 2 - m ^ 2 :=
    sub_pos.mpr (sq_lt_sq.mpr (hmF.trans_le (le_abs_self _)))
  exact div_pos (Real.sqrt_pos.mpr hgap) (abs_pos.mpr hv)

/-- Squaring the explicit metallic Fermi radius removes the square root and absolute value whenever
the Fermi energy lies at or above the mass magnitude. -/
theorem metallicFermiRadius_sq
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    metallicFermiRadius v m fermiEnergy hv hmF ^ 2 =
      (fermiEnergy ^ 2 - m ^ 2) / v ^ 2 := by
  have hrad : 0 ≤ fermiEnergy ^ 2 - m ^ 2 :=
    sub_nonneg.mpr (sq_le_sq.mpr (hmF.trans (le_abs_self _)))
  rw [metallicFermiRadius, div_pow, Real.sq_sqrt hrad, sq_abs]

/-- The Fermi circle satisfies the squared mass-shell equation, including at the band edge. -/
theorem sq_mul_metallicFermiRadius_sq
    (v m E : ℝ) (hv : v ≠ 0) (hm : |m| ≤ E) :
    v ^ 2 * metallicFermiRadius v m E hv hm ^ 2 = E ^ 2 - m ^ 2 := by
  rw [metallicFermiRadius_sq, mul_div_cancel₀ _ (pow_ne_zero 2 hv)]

/-- The positive Dirac energy at the metallic Fermi radius is exactly `ε_F` whenever
`|m| ≤ ε_F`. -/
theorem energy_metallicFermiRadius
    (v m fermiEnergy : ℝ) (hv : v ≠ 0) (hmF : |m| ≤ fermiEnergy) :
    energy v m (metallicFermiRadius v m fermiEnergy hv hmF) 0 = fermiEnergy := by
  refine (sq_eq_sq₀ (energy_nonneg _ _ _ _) ((abs_nonneg m).trans hmF)).mp ?_
  rw [energy_sq, energySq, zero_pow (by decide : 2 ≠ 0), add_zero,
    sq_mul_metallicFermiRadius_sq, sub_add_cancel]

/-- At the metallic Fermi radius, the squared radial energy derivative has the
standard massive-Dirac Fermi-surface form
`v^2 * (1 - m^2 / epsilon_F^2)`. -/
theorem radialEnergyDerivative_sq_metallicFermiRadius
    (v m fermiEnergy : ℝ) (hv : v ≠ 0)
    (hmF : |m| ≤ fermiEnergy) (hfermi : fermiEnergy ≠ 0) :
    radialEnergyDerivative v m (metallicFermiRadius v m fermiEnergy hv hmF) ^ 2 =
      v ^ 2 * (1 - m ^ 2 / fermiEnergy ^ 2) := by
  have hE := energy_metallicFermiRadius v m fermiEnergy hv hmF
  have _hne : energy v m (metallicFermiRadius v m fermiEnergy hv hmF) 0 ≠ 0 := fun h => hfermi (hE.symm.trans h)
  rw [radialEnergyDerivative_eq _hne]
  rw [hE]
  rw [div_pow, mul_pow,
    metallicFermiRadius_sq v m fermiEnergy hv hmF]
  field_simp [hfermi, hv]

/-- Isotropic full-angle mean square of the `x` group-velocity component evaluated at the explicit
upper-band Fermi radius. -/
def isotropicFermiSurfaceMeanSquareVelocityX (v m fermiEnergy : ℝ) (hv : v ≠ 0)
    (hmF : |m| ≤ fermiEnergy) : ℝ :=
  (⨍ θ in (0 : ℝ)..(2 * Real.pi),
    (radialEnergyDerivative v m (metallicFermiRadius v m fermiEnergy hv hmF) * Real.cos θ) ^ 2)

/-- In the metallic-or-band-edge regime, the isotropic Fermi-surface factor is

`<v_x²>_FS = (v² / 2) * (1 - m² / ε_F²)`.
-/
theorem isotropicFermiSurfaceMeanSquareVelocityX_eq
    (v m fermiEnergy : ℝ) (hv : v ≠ 0)
    (hmF : |m| ≤ fermiEnergy) (hfermi : fermiEnergy ≠ 0) :
    isotropicFermiSurfaceMeanSquareVelocityX v m fermiEnergy hv hmF =
      v ^ 2 * (1 - m ^ 2 / fermiEnergy ^ 2) / 2 := by
  unfold isotropicFermiSurfaceMeanSquareVelocityX
  rw [AngularHarmonics.intervalAverage_mul_cos_sq,
    radialEnergyDerivative_sq_metallicFermiRadius v m fermiEnergy hv hmF hfermi]

/-- In the strictly metallic regime `|m| < ε_F`, the isotropic Fermi-surface `v_x²` factor is
strictly positive when `v ≠ 0`. -/
theorem isotropicFermiSurfaceMeanSquareVelocityX_pos
    (v m fermiEnergy : ℝ) (hv : v ≠ 0)
    (hmF : |m| < fermiEnergy) :
    0 < isotropicFermiSurfaceMeanSquareVelocityX v m fermiEnergy hv hmF.le := by
  unfold isotropicFermiSurfaceMeanSquareVelocityX
  rw [AngularHarmonics.intervalAverage_mul_cos_sq]
  exact div_pos (sq_pos_of_pos (radialEnergyDerivative_pos m hv
    (metallicFermiRadius_pos v m fermiEnergy hv hmF))) (by norm_num)

/-! ## Fermi-circle projector overlap -/

open QuantumTheory.TwoBand

/-- Upper-band overlap for arbitrary nondegenerate momenta, without a common
energy or a choice of polar axis. -/
theorem upperBandProjectorOverlap_eq
    (v m px py qx qy : ℝ)
    (hp : energy v m px py ≠ 0) (hq : energy v m qx qy ≠ 0) :
    Matrix.trace
        (bandProjector .upper v m px py * bandProjector .upper v m qx qy) =
      (((1 +
        (v ^ 2 * (px * qx + py * qy) + m ^ 2) /
          (energy v m px py * energy v m qx qy)) / 2 : ℝ) : ℂ) := by
  rw [bandProjector_eq_pauliCombination, bandProjector_eq_pauliCombination,
    TwoBand.projectorCoefficient_eq _ hp, TwoBand.projectorCoefficient_eq _ hq,
    smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul]
  have htrace := InternalSpace.trace_pauliAffine_mul_pauliAffine
    (1 : ℂ) (1 : ℂ)
    ((((bandSign TwoBand.upper / energy v m px py : ℝ) : ℂ)) • diracPauliCoefficients v m px py)
    ((((bandSign TwoBand.upper / energy v m qx qy : ℝ) : ℂ)) • diracPauliCoefficients v m qx qy)
  simp only [one_smul, one_mul] at htrace
  rw [htrace]
  rw [InternalSpace.dotProduct_pauliAxis]
  simp [diracPauliCoefficients, InternalSpace.pauliAxisComponent]
  field_simp [hp, hq]

/-- The Dirac factor Δ(θ) of [Ado et al., Eqs. (11)–(13)](https://arxiv.org/pdf/1710.09354#page=3),
the squared upper-band spinor overlap on the Fermi circle. At fixed energy the cone
velocity cancels; the projector identity below still needs a nonzero velocity. -/
def diracFactor (m fermiEnergy : ℝ) (_hF : fermiEnergy ≠ 0) (θ : ℝ) : ℝ :=
  (1 + m ^ 2 / fermiEnergy ^ 2) / 2 + ((1 - m ^ 2 / fermiEnergy ^ 2) / 2) * Real.cos θ

/-- The real overlap weight embeds back into `ℂ` as exactly the projector trace on the Fermi circle.
This is the reality certificate for the physical scalar API whenever the Fermi radius is real and
the Fermi energy is nonzero. -/
theorem coe_diracFactor_eq_projectorTrace
    (v m fermiEnergy θ : ℝ) (hv : v ≠ 0)
    (hmF : |m| ≤ fermiEnergy) (hfermiEnergy : fermiEnergy ≠ 0) :
    (diracFactor m fermiEnergy hfermiEnergy θ : ℂ) =
      Matrix.trace
        (bandProjector .upper v m (metallicFermiRadius v m fermiEnergy hv hmF) 0 *
          bandProjector .upper v m
            (metallicFermiRadius v m fermiEnergy hv hmF * Real.cos θ)
            (metallicFermiRadius v m fermiEnergy hv hmF * Real.sin θ)) := by
  have hE := energy_metallicFermiRadius v m fermiEnergy hv hmF
  have hp : energy v m (metallicFermiRadius v m fermiEnergy hv hmF) 0 ≠ 0 :=
    fun h => hfermiEnergy (hE.symm.trans h)
  have hq : energy v m (metallicFermiRadius v m fermiEnergy hv hmF * Real.cos θ)
      (metallicFermiRadius v m fermiEnergy hv hmF * Real.sin θ) ≠ 0 := by
    rw [energy_polar_eq_radial]
    exact hp
  rw [upperBandProjectorOverlap_eq _ _ _ _ _ _ hp hq,
    energy_polar_eq_radial, hE, zero_mul, add_zero,
    ← mul_assoc (metallicFermiRadius v m fermiEnergy hv hmF), ← sq (metallicFermiRadius v m fermiEnergy hv hmF),
    metallicFermiRadius_sq v m fermiEnergy hv hmF]
  unfold diracFactor
  push_cast
  field_simp [hfermiEnergy, hv]
  ring

end

end QuantumTheory.Models.MassiveDirac
