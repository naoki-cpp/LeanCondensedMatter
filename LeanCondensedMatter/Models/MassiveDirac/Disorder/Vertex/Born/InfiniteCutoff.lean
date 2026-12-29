import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Born.Rung
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Infinite-cutoff Born retarded-advanced current rung

This module uses the model-independent radial quadratic Lorentzian calculus to take the
`pMax → +∞` Born current-rung limit. The shared real radial denominator integral is evaluated
exactly by an arctangent formula, then used for the direction-indexed in-plane output coefficient.

The continuum disorder is parameterized by `W(γ) = 4 γ ℏ² v²`. In the metallic regime
`m² < ε²`, the longitudinal infinite-cutoff coefficient tends to the canonical weak-disorder rung
coefficient, while in repository orientation `Gᴿ σₓ Gᴬ`

```text
Y₁ / γ → 2 ε m / (ε² + m²).
```

The convergent radial cutoff limit is kept distinct from the later `γ → 0⁺` limit. This module does
not solve a new ladder equation, insert the result into Kubo–Středa, claim Ward consistency, or
include crossed diagrams.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter MeasureTheory
open QuantumTheory.Transport
open scoped Interval

/-- Finite-cutoff real radial denominator integral shared by both in-plane current-rung outputs.
This contains the `p dp` Jacobian but no numerator or continuum prefactor. -/
private noncomputable def finiteCutoffContinuumBornRARadialIntegral
    (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) : ℝ :=
  have _hd := continuumBornRADenominatorProduct_ne_zero hw
  ∫ p in (0 : ℝ)..pMax,
    p / continuumBornRADenominatorProduct
      v m p probeEnergy disorderStrength hbar

/-- Infinite-cutoff value of the convergent Born RA radial denominator integral at positive width. -/
private def continuumBornRARadialIntegralUVLimit
    (v m probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (_hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) : ℝ :=
  (2 * v ^ 2 *
      continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar)⁻¹ *
    (Real.pi / 2 +
      Real.arctan
        (((1 - continuumBornDampingScale v disorderStrength hbar ^ 2) *
            (probeEnergy ^ 2 - m ^ 2)) /
          continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar))

/-- For nonzero velocity and positive Born RA width, the finite radial integral converges as the
cutoff tends to `+∞` to its explicit arctangent value. -/
private theorem tendsto_finiteCutoffContinuumBornRARadialIntegral_atTop
    (v m probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0)
    (hwidth : 0 < continuumBornRADenominatorWidth
      v m probeEnergy disorderStrength hbar) :
    Tendsto
      (fun pMax : ℝ =>
        finiteCutoffContinuumBornRARadialIntegral
          v m probeEnergy disorderStrength hbar pMax hwidth.ne')
      atTop
      (nhds (continuumBornRARadialIntegralUVLimit
        v m probeEnergy disorderStrength hbar hwidth.ne')) := by
  have _hd := continuumBornRADenominatorProduct_ne_zero hwidth.ne'
  unfold finiteCutoffContinuumBornRARadialIntegral continuumBornRARadialIntegralUVLimit
  simpa [continuumBornRADenominatorProduct, continuumBornRADenominatorCenter] using
    Real.tendsto_integral_radialQuadraticLorentzian_atTop
      v
      ((1 - continuumBornDampingScale v disorderStrength hbar ^ 2) *
        (probeEnergy ^ 2 - m ^ 2))
      (continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar)
      hvelocity hwidth

/-- Each normalized finite-cutoff in-plane output coefficient factors through the same real radial
denominator integral. -/
private theorem finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_eq_radialIntegral
    (output : Fin 2) (v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero v] [NeZero hbar]
    (hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0) :
    finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient output
        v m probeEnergy disorderStrength hbar pMax =
      (weightedMomentumMeasurePrefactor disorderStrength hbar *
        continuumBornRetardedAdvancedPauliXAngularNumerator output
          v m probeEnergy disorderStrength hbar) *
        finiteCutoffContinuumBornRARadialIntegral
          v m probeEnergy disorderStrength hbar pMax hw := by
  have _hd := continuumBornRADenominatorProduct_ne_zero hw
  unfold finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient
    continuumBornRetardedAdvancedPauliXCurrentRungRadialIntegrandReal
    finiteCutoffContinuumBornRARadialIntegral
  rw [show
      (fun p : ℝ =>
        weightedMomentumMeasurePrefactor disorderStrength hbar * p *
          continuumBornRetardedAdvancedPauliXAngularNumerator output
            v m probeEnergy disorderStrength hbar *
          (continuumBornRADenominatorProduct
            v m p probeEnergy disorderStrength hbar)⁻¹) =
      (fun p : ℝ =>
        (weightedMomentumMeasurePrefactor disorderStrength hbar *
          continuumBornRetardedAdvancedPauliXAngularNumerator output
            v m probeEnergy disorderStrength hbar) *
          (p / continuumBornRADenominatorProduct
            v m p probeEnergy disorderStrength hbar)) by
    funext p
    rw [div_eq_mul_inv]
    ring]
  rw [intervalIntegral.integral_const_mul]

/-- Infinite-cutoff full one-rung coefficient in the selected in-plane output direction.
At zero width the bare rung is assigned zero. The weak-disorder limit below
is taken through positive widths and need not agree with this assignment. -/
def continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV
    (output : Fin 2) (v m probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar] : ℝ :=
  if hw : continuumBornRADenominatorWidth v m probeEnergy disorderStrength hbar ≠ 0 then
    (weightedMomentumMeasurePrefactor disorderStrength hbar *
    continuumBornRetardedAdvancedPauliXAngularNumerator output
      v m probeEnergy disorderStrength hbar) *
      continuumBornRARadialIntegralUVLimit v m probeEnergy disorderStrength hbar hw
  else 0

/-- At fixed positive Born width, every in-plane output coefficient converges to its indexed
infinite-cutoff value. -/
theorem tendsto_finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_atTop
    (output : Fin 2) (v m probeEnergy disorderStrength hbar : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0)
    (hwidth : 0 < continuumBornRADenominatorWidth
      v m probeEnergy disorderStrength hbar) :
    Tendsto
      (fun pMax : ℝ =>
        finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient output
          v m probeEnergy disorderStrength hbar pMax)
      atTop
      (nhds (continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV output
        v m probeEnergy disorderStrength hbar)) := by
  have hradial := tendsto_finiteCutoffContinuumBornRARadialIntegral_atTop
    v m probeEnergy disorderStrength hbar hvelocity hwidth
  simpa [continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV, hwidth.ne'] using
    (tendsto_const_nhds.mul hradial).congr' (Eventually.of_forall fun pMax =>
      (finiteCutoffContinuumBornRetardedAdvancedPauliXCurrentRungCoefficient_eq_radialIntegral
        output v m probeEnergy disorderStrength hbar pMax hwidth.ne').symm)

/-- Under `W(γ) = 4 γ ℏ² v²`, the RA denominator width is `2γ(ε²+m²)`. -/
theorem continuumBornRADenominatorWidth_weakDisorderStrength
    (v m probeEnergy hbar gamma : ℝ) [NeZero v] [NeZero hbar] (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) :
    continuumBornRADenominatorWidth v m probeEnergy
        (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar =
      2 * gamma * (probeEnergy ^ 2 + m ^ 2) := by
  unfold continuumBornRADenominatorWidth
  rw [continuumBornDampingScale_disorderStrengthOfDampingScale
    v hbar gamma hvelocity hhbar]

/-- Under the weak-disorder parameterization the canonical disorder-measure prefactor is
`γ v² / π²`. -/
theorem continuumBornDisorderMeasurePrefactor_weakDisorderStrength
    (v hbar gamma : ℝ) [NeZero hbar] (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) :
    weightedMomentumMeasurePrefactor
        (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar =
      gamma * v ^ 2 / Real.pi ^ 2 := by
  letI : NeZero v := ⟨hvelocity⟩
  rw [continuumBornDisorderMeasurePrefactor_eq_dampingScale
    v (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar hvelocity hhbar]
  rw [continuumBornDampingScale_disorderStrengthOfDampingScale
    v hbar gamma hvelocity hhbar]

/-- Arctangent mass controlling the infinite-cutoff metallic weak-disorder limit. -/
private def continuumBornRAWeakDisorderArctanMass
    (m probeEnergy : ℝ) (_hmetal : m ^ 2 < probeEnergy ^ 2) (gamma : ℝ) : ℝ :=
  if gamma = 0 then Real.pi else
  Real.pi / 2 +
    Real.arctan
      (((1 - gamma ^ 2) * (probeEnergy ^ 2 - m ^ 2)) /
        (2 * gamma * (probeEnergy ^ 2 + m ^ 2)))

/-- Exact infinite-cutoff longitudinal coefficient under the weak-disorder parameterization. -/
private theorem continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV_x_weakDisorderStrength_eq
    (v m probeEnergy hbar gamma : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) (hgamma : gamma ≠ 0)
    (hmetal : m ^ 2 < probeEnergy ^ 2) :
    continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV 0
        v m probeEnergy (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar =
      ((1 + gamma ^ 2) * (probeEnergy ^ 2 - m ^ 2) /
        (2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))) *
        continuumBornRAWeakDisorderArctanMass m probeEnergy hmetal gamma := by
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_nonneg m]
  have hw : continuumBornRADenominatorWidth v m probeEnergy
      (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar ≠ 0 := by
    rw [continuumBornRADenominatorWidth_weakDisorderStrength v m probeEnergy hbar gamma hvelocity hhbar]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hgamma) hsum.ne'
  rw [continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV, dite_eq_left hw,
    continuumBornRAWeakDisorderArctanMass, ite_eq_right hgamma]
  unfold continuumBornRetardedAdvancedPauliXAngularNumerator continuumBornRARadialIntegralUVLimit
  simp only [Matrix.cons_val_zero]
  rw [continuumBornDisorderMeasurePrefactor_weakDisorderStrength
      v hbar gamma hvelocity hhbar,
    continuumBornDampingScale_disorderStrengthOfDampingScale
      v hbar gamma hvelocity hhbar,
    continuumBornRADenominatorWidth_weakDisorderStrength
      v m probeEnergy hbar gamma hvelocity hhbar]
  field_simp [hvelocity, hhbar, hgamma, ne_of_gt hsum, Real.pi_ne_zero]

/-- Exact infinite-cutoff transverse coefficient in repository orientation `Gᴿ σₓ Gᴬ` under the
weak-disorder parameterization. -/
private theorem continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV_y_weakDisorderStrength_eq
    (v m probeEnergy hbar gamma : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0) (hgamma : gamma ≠ 0)
    (hmetal : m ^ 2 < probeEnergy ^ 2) :
    continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV 1
        v m probeEnergy (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar =
      (2 * gamma * probeEnergy * m /
        (Real.pi * (probeEnergy ^ 2 + m ^ 2))) *
        continuumBornRAWeakDisorderArctanMass m probeEnergy hmetal gamma := by
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_nonneg m]
  have hw : continuumBornRADenominatorWidth v m probeEnergy
      (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar ≠ 0 := by
    rw [continuumBornRADenominatorWidth_weakDisorderStrength v m probeEnergy hbar gamma hvelocity hhbar]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hgamma) hsum.ne'
  rw [continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV, dite_eq_left hw,
    continuumBornRAWeakDisorderArctanMass, ite_eq_right hgamma]
  unfold continuumBornRetardedAdvancedPauliXAngularNumerator continuumBornRARadialIntegralUVLimit
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [continuumBornDisorderMeasurePrefactor_weakDisorderStrength
      v hbar gamma hvelocity hhbar,
    continuumBornDampingScale_disorderStrengthOfDampingScale
      v hbar gamma hvelocity hhbar,
    continuumBornRADenominatorWidth_weakDisorderStrength
      v m probeEnergy hbar gamma hvelocity hhbar]
  (field_simp [hvelocity, hhbar, hgamma, ne_of_gt hsum, Real.pi_ne_zero]; ring)

/-- In the metallic regime the infinite-cutoff arctangent mass tends to `π` as `γ → 0⁺`. -/
private theorem tendsto_continuumBornRAWeakDisorderArctanMass_zero
    (m probeEnergy : ℝ) (hmetal : m ^ 2 < probeEnergy ^ 2) :
    Tendsto
      (continuumBornRAWeakDisorderArctanMass m probeEnergy hmetal)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds Real.pi) := by
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_nonneg m]
  let distance : ℝ := (probeEnergy ^ 2 - m ^ 2) /
    (2 * (probeEnergy ^ 2 + m ^ 2))
  have hdistance : 0 < distance := by
    dsimp [distance]
    exact div_pos (sub_pos.mpr hmetal) (mul_pos (by norm_num) hsum)
  have hlarge : Tendsto (fun gamma : ℝ => distance * gamma⁻¹)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    exact (tendsto_const_nhds : Tendsto (fun _ : ℝ => distance)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds distance)).pos_mul_atTop hdistance
      tendsto_inv_nhdsGT_zero
  have hgamma0 : Tendsto (fun gamma : ℝ => gamma)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    exact tendsto_id.mono_left inf_le_left
  have hsmall : Tendsto (fun gamma : ℝ => -(distance * gamma))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using
      ((tendsto_const_nhds : Tendsto (fun _ : ℝ => distance)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds distance)).mul hgamma0).neg
  have harg : Tendsto
      (fun gamma : ℝ =>
        ((1 - gamma ^ 2) * (probeEnergy ^ 2 - m ^ 2)) /
          (2 * gamma * (probeEnergy ^ 2 + m ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    refine (Tendsto.atTop_add hlarge hsmall).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with gamma hgamma
    have hgamma_pos : 0 < gamma := by
      simpa only [Set.mem_Ioi] using hgamma
    dsimp [distance]
    (field_simp [ne_of_gt hgamma_pos, ne_of_gt hsum]; ring)
  have harctan : Tendsto
      (fun gamma : ℝ =>
        Real.arctan
          (((1 - gamma ^ 2) * (probeEnergy ^ 2 - m ^ 2)) /
            (2 * gamma * (probeEnergy ^ 2 + m ^ 2))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := by
    simpa [Function.comp_def] using
      tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp harg)
  have hhalf : Tendsto (fun _gamma : ℝ => Real.pi / 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.pi / 2)) := tendsto_const_nhds
  have hlim := hhalf.add harctan
  rw [show Real.pi / 2 + Real.pi / 2 = Real.pi by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with gamma hg
  rw [continuumBornRAWeakDisorderArctanMass, ite_eq_right (show 0 < gamma from hg).ne']

/-- Metallic weak-disorder limit of the infinite-cutoff longitudinal one-rung coefficient. The
limit is the canonical scalar rung coefficient already used by the fixed-cutoff transport bridge. -/
theorem tendsto_continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV_x_weakDisorder
    (v m probeEnergy hbar : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : m ^ 2 < probeEnergy ^ 2) :
    Tendsto
      (fun gamma : ℝ =>
        continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV 0
          v m probeEnergy (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
        m probeEnergy (by nlinarith [sq_nonneg m]))) := by
  unfold continuumBornRetardedAdvancedPauliXWeakDisorderCurrentRungCoefficient
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_nonneg m]
  have hgamma0 : Tendsto (fun gamma : ℝ => gamma)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    exact tendsto_id.mono_left inf_le_left
  have hshape : Tendsto (fun gamma : ℝ => 1 + gamma ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds.add (hgamma0.pow 2))
  have hfactor := (hshape.mul_const (probeEnergy ^ 2 - m ^ 2)).div_const
    (2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))
  rw [one_mul] at hfactor
  have hprod := hfactor.mul
    (tendsto_continuumBornRAWeakDisorderArctanMass_zero m probeEnergy hmetal)
  have htarget :
      ((probeEnergy ^ 2 - m ^ 2) /
          (2 * Real.pi * (probeEnergy ^ 2 + m ^ 2))) * Real.pi =
        (probeEnergy ^ 2 - m ^ 2) /
          (2 * (probeEnergy ^ 2 + m ^ 2)) := by
    field_simp [Real.pi_ne_zero, ne_of_gt hsum]
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with gamma hgamma
  have hgamma_pos : 0 < gamma := by
    simpa only [Set.mem_Ioi] using hgamma
  exact (continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV_x_weakDisorderStrength_eq
    v m probeEnergy hbar gamma hvelocity hhbar (ne_of_gt hgamma_pos) hmetal).symm

/-- Metallic weak-disorder limit of the leading transverse one-rung coefficient. The unscaled
transverse coefficient is `O(γ)`; the limit below exposes its positive repository-orientation
coefficient. -/
theorem tendsto_continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV_y_div_gamma_weakDisorder
    (v m probeEnergy hbar : ℝ) [NeZero v] [NeZero hbar]
    (hvelocity : v ≠ 0) (hhbar : hbar ≠ 0)
    (hmetal : m ^ 2 < probeEnergy ^ 2) :
    Tendsto
      (fun gamma : ℝ =>
        continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV 1
          v m probeEnergy (continuumBornDisorderStrengthOfDampingScale v hbar gamma) hbar / gamma)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (2 * probeEnergy * m / (probeEnergy ^ 2 + m ^ 2))) := by
  have hsum : 0 < probeEnergy ^ 2 + m ^ 2 := by
    nlinarith [sq_nonneg m]
  have hprod :=
    (tendsto_continuumBornRAWeakDisorderArctanMass_zero m probeEnergy hmetal).const_mul
      (2 * probeEnergy * m / (Real.pi * (probeEnergy ^ 2 + m ^ 2)))
  have htarget :
      (2 * probeEnergy * m /
          (Real.pi * (probeEnergy ^ 2 + m ^ 2))) * Real.pi =
        2 * probeEnergy * m / (probeEnergy ^ 2 + m ^ 2) := by
    field_simp [Real.pi_ne_zero, ne_of_gt hsum]
  rw [htarget] at hprod
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with gamma hgamma
  have hgamma_pos : 0 < gamma := by
    simpa only [Set.mem_Ioi] using hgamma
  rw [continuumBornRetardedAdvancedPauliXCurrentRungCoefficientUV_y_weakDisorderStrength_eq
    v m probeEnergy hbar gamma hvelocity hhbar (ne_of_gt hgamma_pos) hmetal]
  field_simp [ne_of_gt hgamma_pos]

end

end QuantumTheory.Models.MassiveDirac
