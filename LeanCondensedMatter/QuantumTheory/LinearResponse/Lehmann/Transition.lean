import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false

/-! # Scalar Lehmann transitions and analytic estimates -/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory

noncomputable section

/-- Canonical energy gap of an ordered Lehmann transition `(m,n)`. -/
@[simp]
abbrev orderedLehmannEnergyGap (energyM energyN : ℝ) : ℝ :=
  energyM - energyN

/-- Canonical physical weight `(i/ℏ)(pₘ-pₙ)AₘₙBₙₘ` of an ordered Lehmann transition. -/
@[simp]
noncomputable abbrev orderedLehmannTransitionWeight
    (hbar probabilityM probabilityN : ℝ) (matrixAMN matrixBNM : ℂ) : ℂ :=
  (Complex.I / (hbar : ℂ)) *
    ((probabilityM - probabilityN : ℝ) : ℂ) * matrixAMN * matrixBNM

/-- Canonical scalar data for one ordered Lehmann transition.

The orientation is always the ordered pair `(m,n)`: `energyGap = Eₘ - Eₙ`, while `weight`
is the physical coefficient `(i / ℏ)(pₘ-pₙ)AₘₙBₙₘ`.  The `hbar` type index ties that weight to
the same reduced Planck constant used by the time phase and frequency denominator, so later
representations cannot mix conventions accidentally. -/
structure LehmannTransitionData (hbar : ℝ) where
  /-- Ordered energy gap `Eₘ - Eₙ`. -/
  energyGap : ℝ
  /-- Physical transition weight `(i / ℏ)(pₘ-pₙ)AₘₙBₙₘ`. -/
  weight : ℂ

/-- Build the canonical transition data from ordered spectral entries. -/
noncomputable def orderedLehmannTransitionData
    (hbar energyM energyN probabilityM probabilityN : ℝ)
    (matrixAMN matrixBNM : ℂ) : LehmannTransitionData hbar where
  energyGap := orderedLehmannEnergyGap energyM energyN
  weight := orderedLehmannTransitionWeight hbar probabilityM probabilityN matrixAMN matrixBNM

@[simp]
theorem orderedLehmannTransitionData_energyGap
    (hbar energyM energyN probabilityM probabilityN : ℝ)
    (matrixAMN matrixBNM : ℂ) :
    (orderedLehmannTransitionData hbar energyM energyN probabilityM probabilityN
      matrixAMN matrixBNM).energyGap =
      orderedLehmannEnergyGap energyM energyN := rfl

@[simp]
theorem orderedLehmannTransitionData_weight
    (hbar energyM energyN probabilityM probabilityN : ℝ)
    (matrixAMN matrixBNM : ℂ) :
    (orderedLehmannTransitionData hbar energyM energyN probabilityM probabilityN
      matrixAMN matrixBNM).weight =
      orderedLehmannTransitionWeight hbar probabilityM probabilityN matrixAMN matrixBNM := rfl

/-- The conventional fixed-rate Lehmann resolvent denominator. -/
noncomputable def lehmannDenominator
    (hbar omega eta energyGap : ℝ) : ℂ :=
  (eta : ℂ) - Complex.I * ((omega + energyGap / hbar : ℝ) : ℂ)

@[simp]
theorem lehmannDenominator_re
    (hbar omega eta energyGap : ℝ) :
    (lehmannDenominator hbar omega eta energyGap).re = eta := by
  simp [lehmannDenominator]

/-- A nonzero switching rate makes every scalar Lehmann denominator nonzero. -/
theorem lehmannDenominator_ne_zero
    (hbar omega eta energyGap : ℝ) (heta : eta ≠ 0) :
    lehmannDenominator hbar omega eta energyGap ≠ 0 := by
  intro hzero
  have hre : eta = 0 := by
    simpa [lehmannDenominator] using congrArg Complex.re hzero
  exact heta hre

/-- One scalar term in a Lehmann representation. -/
noncomputable def lehmannTerm
    (hbar omega eta energyGap : ℝ) (weight : ℂ) : ℂ :=
  weight * (lehmannDenominator hbar omega eta energyGap)⁻¹

/-- A scalar Lehmann term is continuous along continuous frequency and rate paths when its
weight vanishes or its denominator is nonzero at the point. -/
theorem continuousAt_lehmannTerm
    {α : Type*} [TopologicalSpace α] {x : α}
    (hbar energyGap : ℝ) (weight : ℂ) {omega eta : α → ℝ}
    (homega : ContinuousAt omega x) (heta : ContinuousAt eta x)
    (hregular : weight = 0 ∨
      lehmannDenominator hbar (omega x) (eta x) energyGap ≠ 0) :
    ContinuousAt (fun y => lehmannTerm hbar (omega y) (eta y) energyGap weight) x := by
  rcases hregular with hweight | hden
  · subst weight
    simp only [lehmannTerm, zero_mul]
    exact continuousAt_const
  · have hcont : ContinuousAt
        (fun y => lehmannDenominator hbar (omega y) (eta y) energyGap) x := by
      unfold lehmannDenominator
      fun_prop
    exact continuousAt_const.mul (hcont.inv₀ hden)

namespace LehmannTransitionData

/-- Time-domain contribution of one canonical transition. -/
noncomputable def timeTerm
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (t : ℝ) : ℂ :=
  transition.weight *
    Complex.exp
      (Complex.I * ((((transition.energyGap * t) / hbar : ℝ) : ℂ)))

/-- The pure phase in a canonical time-domain transition does not change its norm. -/
@[simp]
theorem norm_timeTerm
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (t : ℝ) :
    ‖transition.timeTerm t‖ = ‖transition.weight‖ := by
  rw [timeTerm, norm_mul, Complex.norm_exp]
  simp

/-- Fixed-rate frequency-domain contribution of one canonical transition. -/
noncomputable def frequencyTerm
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (omega eta : ℝ) : ℂ :=
  lehmannTerm hbar omega eta transition.energyGap transition.weight

end LehmannTransitionData

/-- The ordered Lehmann term in energy units. The time-rate prefactor cancels
before any matrix-element or transport specialization. -/
theorem orderedLehmannTransitionData_frequencyTerm_eq_energy
    (hbar omega eta energyM energyN probabilityM probabilityN : ℝ)
    (a b : ℂ) (hhbar : hbar ≠ 0) :
    (orderedLehmannTransitionData hbar energyM energyN probabilityM probabilityN a b).frequencyTerm
      omega eta =
      ((probabilityN - probabilityM : ℝ) : ℂ) * a * b /
        (((energyM - energyN : ℝ) : ℂ) + (hbar : ℂ) * (omega : ℂ) +
          Complex.I * ((hbar : ℂ) * (eta : ℂ))) := by
  let z : ℂ := ((energyM - energyN : ℝ) : ℂ) + (hbar : ℂ) * (omega : ℂ) +
    Complex.I * ((hbar : ℂ) * (eta : ℂ))
  have hd : lehmannDenominator hbar omega eta (energyM - energyN) =
      (-Complex.I / (hbar : ℂ)) * z := by
    apply Complex.ext <;> simp [lehmannDenominator, z] <;> field_simp [hhbar]; ring
  have hc : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  have hi : (Complex.I / (hbar : ℂ)) * (-Complex.I / (hbar : ℂ))⁻¹ = -1 := by
    rw [neg_div, inv_neg, mul_neg, mul_inv_cancel₀ (div_ne_zero Complex.I_ne_zero hc)]
  simp only [LehmannTransitionData.frequencyTerm, lehmannTerm,
    orderedLehmannTransitionData_energyGap, orderedLehmannTransitionData_weight,
    orderedLehmannEnergyGap, orderedLehmannTransitionWeight, hd, mul_inv_rev]
  change (Complex.I / (hbar : ℂ)) * _ * a * b * (z⁻¹ * _) = _ / z
  calc
    _ = ((Complex.I / (hbar : ℂ)) * (-Complex.I / (hbar : ℂ))⁻¹) *
        ((probabilityM - probabilityN : ℝ) : ℂ) * a * b * z⁻¹ := by ring
    _ = _ := by rw [hi]; push_cast; ring


namespace LehmannTransitionData

/-- A transition multiplied by the damped frequency phase, before restricting time to the causal half-line. -/
noncomputable def adiabaticTimeTerm
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (omega eta t : ℝ) : ℂ :=
  Complex.exp ((Complex.I * (omega : ℂ) - (eta : ℂ)) * (t : ℂ)) *
    transition.timeTerm t

/-- Combine the switching phase and the ordered Lehmann phase into a single exponential. -/
private theorem adiabaticTimeTerm_eq_weight_mul_exp
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (omega eta t : ℝ) :
    transition.adiabaticTimeTerm omega eta t =
      transition.weight * Complex.exp
        (-lehmannDenominator hbar omega eta transition.energyGap * (t : ℂ)) := by
  rw [adiabaticTimeTerm, timeTerm, mul_left_comm, ← Complex.exp_add, lehmannDenominator]
  congr 2
  push_cast
  ring

/-- The causal integral of a switched transition is its fixed-rate frequency term. -/
theorem integral_adiabaticTimeTerm_Ioi_zero
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) :
    (∫ t : ℝ in Ioi 0, transition.adiabaticTimeTerm omega eta t) =
      transition.frequencyTerm omega eta := by
  simp_rw [adiabaticTimeTerm_eq_weight_mul_exp]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi
    (a := -lehmannDenominator hbar omega eta transition.energyGap) (by simpa using hη)]
  simp [frequencyTerm, lehmannTerm]

/-- The absolute integral of a switched transition is independent of frequency and gap.
The estimate is at fixed positive rate and is not uniform as the rate goes to zero. -/
theorem integral_norm_adiabaticTimeTerm_Ioi_zero
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) :
    (∫ t : ℝ in Ioi 0, ‖transition.adiabaticTimeTerm omega eta t‖) =
      (1 / eta) * ‖transition.weight‖ := by
  simp only [adiabaticTimeTerm, norm_mul, norm_timeTerm, Complex.norm_exp,
    Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, zero_sub]
  rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hη)]
  simp

/-- Absolute weight summability permits exchanging the transition sum with the causal integral. -/
theorem integral_tsum_adiabaticTimeTerm_Ioi_zero
    {κ : Type*} [Countable κ] {hbar : ℝ}
    (transition : κ → LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) (hweight : Summable fun j => ‖(transition j).weight‖) :
    (∫ t : ℝ in Ioi 0, ∑' j, (transition j).adiabaticTimeTerm omega eta t) =
      ∑' j, (transition j).frequencyTerm omega eta := by
  have hInt : ∀ j, IntegrableOn
      ((transition j).adiabaticTimeTerm omega eta) (Ioi 0) volume := by
    intro j
    have hmode := integrableOn_exp_mul_complex_Ioi
      (a := -lehmannDenominator hbar omega eta (transition j).energyGap)
      (by simpa using hη) 0
    simpa only [IntegrableOn, ← adiabaticTimeTerm_eq_weight_mul_exp] using
      hmode.const_mul (transition j).weight
  have hSum : Summable fun j =>
      ∫ t : ℝ in Ioi 0, ‖(transition j).adiabaticTimeTerm omega eta t‖ := by
    simp_rw [integral_norm_adiabaticTimeTerm_Ioi_zero _ _ _ hη]
    exact hweight.mul_left (1 / eta)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Ioi 0)) hInt hSum]
  exact tsum_congr fun j => (transition j).integral_adiabaticTimeTerm_Ioi_zero omega eta hη

/-- The fixed-rate resolvent contribution is bounded by the absolute time integral. -/
theorem norm_frequencyTerm_le
    {hbar : ℝ} (transition : LehmannTransitionData hbar) (omega eta : ℝ) (hη : 0 < eta) :
    ‖transition.frequencyTerm omega eta‖ ≤ (1 / eta) * ‖transition.weight‖ := by
  rw [← transition.integral_adiabaticTimeTerm_Ioi_zero omega eta hη,
    ← transition.integral_norm_adiabaticTimeTerm_Ioi_zero omega eta hη]
  exact norm_integral_le_integral_norm _

/-- An absolutely summable family of canonical transition weights produces a summable
fixed-rate frequency series at any strictly positive switching rate. -/
theorem summable_frequencyTerm_of_pos
    {κ : Type*} {hbar : ℝ} (omega eta : ℝ)
    (transition : κ → LehmannTransitionData hbar)
    (hweight : Summable fun j => ‖(transition j).weight‖) (heta : 0 < eta) :
    Summable fun j => (transition j).frequencyTerm omega eta := by
  apply (hweight.mul_left (1 / eta)).of_norm_bounded
  exact fun j => (transition j).norm_frequencyTerm_le omega eta heta

end LehmannTransitionData

end
end LinearResponse
end QuantumTheory
