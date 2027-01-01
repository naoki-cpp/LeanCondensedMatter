import Mathlib.MeasureTheory.Integral.IntervalAverage
import LeanCondensedMatter.Transport.Core.ScatteringRate
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Born.Rung
import LeanCondensedMatter.Models.MassiveDirac.Disorder.TransportRate
import LeanCondensedMatter.Models.MassiveDirac.Model.FermiSurface
import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Weak-disorder longitudinal Born current-rung limit

This module consumes the longitudinal specialization of the direction-indexed normalized finite-cutoff Born
current rung and takes the one-sided `disorderStrength → 0⁺` limit at fixed radial cutoff. The cutoff
is required to lie beyond the metallic on-shell Fermi circle so the two arctangent endpoints
approach opposite sides of the resonance.

The resulting scalar rung coefficient is connected to the microscopic transport-to-single-particle
lifetime factor. Exact finite-cutoff normalization and arctangent evaluation are owned upstream by
`Disorder.Vertex.Born.Rung`; no ultraviolet limit, Kubo conductivity, or exact disorder-average
identification is made here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open MeasureTheory
open Filter
open QuantumTheory.Transport
open scoped Interval

/-- At fixed cutoff beyond the metallic on-shell circle, the longitudinal component of the fully
normalized Born RA current rung has a finite one-sided weak-disorder limit.

The cutoff condition `probeEnergy² - m² < v² pMax²` is exactly what forces the two arctangent
endpoints to lie on opposite sides of the resonance as the disorder broadening vanishes.
The filter `atBot` on positive strengths approaches zero from the right. -/
theorem tendsto_finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_x_disorder_zero
    (v m probeEnergy hbar pMax : ℝ)
    (hhbar : 0 < hbar) (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    letI : NeZero hbar := ⟨hhbar.ne'⟩
    letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
    Tendsto
      (fun disorderStrength : Set.Ioi (0 : ℝ) =>
        finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient 0
          v m probeEnergy disorderStrength hbar pMax
          (continuumBornRADenominatorWidth_ne_zero
            (ne_of_gt disorderStrength.property) (sq_add_sq_ne_zero_of_metallic hmetal)))
      atBot
      (nhds
        (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
          m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal))) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  letI : NeZero v := ⟨velocity_ne_zero_of_cutoff hmetal hcutoff⟩
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hdelta : 0 < probeEnergy ^ 2 - m ^ 2 := by
    rw [← sq_abs m]
    nlinarith [abs_nonneg m]
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by positivity
  have hsumNe : probeEnergy ^ 2 + m ^ 2 ≠ 0 := ne_of_gt hsum
  have hid : Tendsto (fun d : Set.Ioi (0 : ℝ) => (d : ℝ)) atBot (nhds 0) :=
    (tendsto_comp_coe_Ioi_atBot (a := (0 : ℝ)) (f := id)).mpr nhdsWithin_le_nhds
  have hgamma : Tendsto (fun d : Set.Ioi (0 : ℝ) => continuumBornDampingScale v d hbar)
      atBot (nhds 0) := by
    simpa [continuumBornDampingScale] using
      hid.div_const
        (4 * hbar ^ 2 * v ^ 2)
  have hwidth : Tendsto (fun d : Set.Ioi (0 : ℝ) => continuumBornRADenominatorWidth v m probeEnergy d hbar)
      atBot (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [continuumBornRADenominatorWidth] using
        (hgamma.const_mul 2).mul_const (probeEnergy ^ 2 + m ^ 2)
    · filter_upwards with d
      have hd : 0 < (d : ℝ) := d.property
      change 0 < continuumBornRADenominatorWidth v m probeEnergy d hbar
      unfold continuumBornRADenominatorWidth continuumBornDampingScale
      have hv := NeZero.ne v
      positivity
  have hcenter (p : ℝ) : Tendsto (fun d : Set.Ioi (0 : ℝ) => continuumBornRADenominatorCenter v m p probeEnergy d hbar)
      atBot (nhds (probeEnergy ^ 2 - m ^ 2 - v ^ 2 * p ^ 2)) := by
    simpa [continuumBornRADenominatorCenter] using
      (((hgamma.pow 2).const_sub 1).mul_const (probeEnergy ^ 2 - m ^ 2)).sub_const (v ^ 2 * p ^ 2)
  have hcenter0 := hcenter 0
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at hcenter0
  have hphaseDiff := Real.tendsto_arctan_div_sub_arctan_div_nhdsGT_zero
    hcenter0 hdelta (hcenter pMax) (sub_neg.mpr hcutoff) hwidth
  have hpref := (((hgamma.pow 2).const_add 1).mul_const (probeEnergy ^ 2 - m ^ 2)).div_const
    (2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, one_mul] at hpref
  have hclosed := hpref.mul hphaseDiff
  have htarget :
      ((probeEnergy ^ 2 - m ^ 2) /
          (2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))) * Real.pi =
      continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m probeEnergy (sq_add_sq_ne_zero_of_metallic hmetal) := by
    unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    field_simp [Real.pi_ne_zero, hsumNe]
  rw [htarget] at hclosed
  apply Tendsto.congr' ?_ hclosed
  filter_upwards with disorderStrength
  exact
    (finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_x_eq_arctan_normalized
      v m probeEnergy disorderStrength hbar pMax
      (ne_of_gt disorderStrength.property) hsumNe).symm

/-- The scalar ladder denominator generated by the weak-disorder current-rung coefficient has the
same massive-Dirac angular factor that appears in the microscopic transport lifetime. -/
theorem one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    (m probeEnergy : ℝ) (hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0) :
    1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m probeEnergy hsum =
      (probeEnergy ^ 2 + 3 * m ^ 2) /
        (2 * (probeEnergy ^ 2 + m ^ 2)) := by
  unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
  field_simp [hsum]
  ring

/-- The longitudinal RA rung is the normalized first cosine moment of the
Dirac factor for white noise ([Ado et al., Eq. (18)](https://arxiv.org/pdf/1710.09354#page=4)).
Compute the gain directly rather than inferring it from the lifetime ratio. -/
theorem continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient_eq_normalizedCosineMean
    (m probeEnergy : ℝ) (hprobe : probeEnergy ≠ 0) :
    continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m probeEnergy (by positivity) =
      (⨍ θ in (0 : ℝ)..(2 * Real.pi), diracFactor m probeEnergy hprobe θ * Real.cos θ) /
        (⨍ θ in (0 : ℝ)..(2 * Real.pi), diracFactor m probeEnergy hprobe θ) := by
  rw [eq_div_iff (intervalAverage_diracFactor_pos m probeEnergy hprobe).ne',
    intervalAverage_diracFactor]
  have hmean (a b : ℝ) :
      (⨍ θ in (0 : ℝ)..(2 * Real.pi), (a + b * Real.cos θ) * Real.cos θ) = b / 2 := by
    simpa only [zero_add, one_mul, mul_zero, mul_one] using
      AngularHarmonics.intervalAverage_mul_affineCosine a b 0 1
  unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient diracFactor
  rw [hmean]
  have hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0 := by positivity
  field_simp [hsum]

/-- The scalar ladder shift is nonzero wherever the weak-disorder coefficient is defined. -/
theorem one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient_ne_zero
    (m probeEnergy : ℝ) (hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0) :
    1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m probeEnergy hsum ≠ 0 := by
  rw [one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient m probeEnergy hsum]
  refine div_ne_zero ?_ (mul_ne_zero two_ne_zero hsum)
  intro hz
  apply hsum
  nlinarith [sq_nonneg m, sq_nonneg probeEnergy]

/-- Solving the scalar ladder equation gives the transport-over-single-particle lifetime factor. -/
theorem inv_one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    (m probeEnergy : ℝ)
    (hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0) :
    (1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m probeEnergy (by intro hz; apply hden; nlinarith [sq_nonneg m, sq_nonneg probeEnergy]))⁻¹ =
      2 * (probeEnergy ^ 2 + m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) := by
  have hsum : probeEnergy ^ 2 + m ^ 2 ≠ 0 := by
    intro hzero
    apply hden
    nlinarith [sq_nonneg probeEnergy, sq_nonneg m]
  have _hshift := one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient_ne_zero m probeEnergy hsum
  rw [one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m probeEnergy hsum]
  field_simp [hden, hsum]

/-- The scalar ladder factor extracted from the weak-disorder normalized current rung is exactly the
factor already derived algebraically between the Born transport and single-particle lifetimes. -/
theorem continuumBornUpperBandTransportLifetime_eq_weakDisorderCurrentRungFactor_mul_singleParticleLifetime
    (v m fermiEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hfermiEnergy : fermiEnergy ≠ 0)
    (hrate : continuumBornUpperBandTransportScatteringRate
      v m fermiEnergy disorderStrength hbar (NeZero.ne v) (NeZero.ne hbar) hfermiEnergy ≠ 0) :
    continuumBornUpperBandTransportLifetime
        v m fermiEnergy disorderStrength hbar (NeZero.ne v) (NeZero.ne hbar) hfermiEnergy hrate =
      (1 - continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
          m fermiEnergy (by positivity))⁻¹ *
        lifetimeOfDamping hbar (continuumBornUpperBandDampingEnergy
          v m fermiEnergy disorderStrength hbar hfermiEnergy) (NeZero.ne hbar)
            (continuumBornUpperBandDampingEnergy_ne_zero_of_transportRate_ne_zero hrate) := by
  have _hshift := one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient_ne_zero
    m fermiEnergy (by positivity)
  rw [continuumBornUpperBandTransportLifetime_eq_factor_mul_singleParticleLifetime
    v m fermiEnergy disorderStrength hbar hfermiEnergy hrate]
  have hden : fermiEnergy ^ 2 + 3 * m ^ 2 ≠ 0 :=
    ne_of_gt (by positivity)
  rw [inv_one_sub_continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
    m fermiEnergy hden]

end

end QuantumTheory.Models.MassiveDirac
