import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option linter.style.header false

/-!
# Scalar Lehmann transitions and analytic estimates

For the ordered pair `(m,n)`, `orderedLehmannTransitionData` uses the gap `Eₘ - Eₙ` and
the weight `(i / ℏ)(pₘ - pₙ)AₘₙBₙₘ`. Integrating the damped time response over positive
lags gives the frequency response. For positive damping and absolutely summable weights,
the integral commutes with the sum over transitions.
-/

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
    (hbar probabilityM probabilityN : ℝ) [_hbar : NeZero hbar] (matrixAMN matrixBNM : ℂ) : ℂ :=
  (Complex.I / (hbar : ℂ)) *
    ((probabilityM - probabilityN : ℝ) : ℂ) * matrixAMN * matrixBNM

/-- Scalar data for one Lehmann transition.

The index `hbar` fixes the parameter used in the time phase and frequency denominator.
The fields accept arbitrary values. Use `orderedLehmannTransitionData` to compute both
fields from spectral data with the weight normalized by the same `hbar`. -/
structure LehmannTransitionData (hbar : ℝ) where
  /-- Ordered energy gap `Eₘ - Eₙ`. -/
  energyGap : ℝ
  /-- Complex amplitude multiplying the time phase. -/
  weight : ℂ

/-- Build the canonical transition data from ordered spectral entries. -/
noncomputable def orderedLehmannTransitionData
    (hbar energyM energyN probabilityM probabilityN : ℝ) [NeZero hbar]
    (matrixAMN matrixBNM : ℂ) : LehmannTransitionData hbar where
  energyGap := orderedLehmannEnergyGap energyM energyN
  weight := orderedLehmannTransitionWeight hbar probabilityM probabilityN matrixAMN matrixBNM

@[simp]
theorem orderedLehmannTransitionData_energyGap
    (hbar energyM energyN probabilityM probabilityN : ℝ) [NeZero hbar]
    (matrixAMN matrixBNM : ℂ) :
    (orderedLehmannTransitionData hbar energyM energyN probabilityM probabilityN
      matrixAMN matrixBNM).energyGap =
      orderedLehmannEnergyGap energyM energyN := rfl

@[simp]
theorem orderedLehmannTransitionData_weight
    (hbar energyM energyN probabilityM probabilityN : ℝ) [NeZero hbar]
    (matrixAMN matrixBNM : ℂ) :
    (orderedLehmannTransitionData hbar energyM energyN probabilityM probabilityN
      matrixAMN matrixBNM).weight =
      orderedLehmannTransitionWeight hbar probabilityM probabilityN matrixAMN matrixBNM := rfl

/-- The conventional fixed-rate Lehmann resolvent denominator. -/
noncomputable def lehmannDenominator
    (hbar omega eta energyGap : ℝ) [_hbar : NeZero hbar] : ℂ :=
  (eta : ℂ) - Complex.I * ((omega + energyGap / hbar : ℝ) : ℂ)

@[simp]
theorem lehmannDenominator_re
    (hbar omega eta energyGap : ℝ) [NeZero hbar] :
    (lehmannDenominator hbar omega eta energyGap).re = eta := by
  simp [lehmannDenominator]

/-- A nonzero switching rate makes every scalar Lehmann denominator nonzero. -/
theorem lehmannDenominator_ne_zero
    (hbar omega eta energyGap : ℝ) [NeZero hbar] (heta : eta ≠ 0) :
    lehmannDenominator hbar omega eta energyGap ≠ 0 := by
  exact fun hzero => heta (by simpa using congrArg Complex.re hzero)

/-- One scalar term in a Lehmann representation. -/
noncomputable def lehmannTerm
    (hbar omega eta energyGap : ℝ) [NeZero hbar] (weight : ℂ) : ℂ :=
  Complex.simplePoleFinitePart weight (lehmannDenominator hbar omega eta energyGap)

/-- A scalar Lehmann term is continuous along continuous frequency and rate paths when its
weight vanishes or its denominator is nonzero at the point. -/
theorem continuousAt_lehmannTerm
    {α : Type*} [TopologicalSpace α] {x : α}
    (hbar energyGap : ℝ) [NeZero hbar] (weight : ℂ) {omega eta : α → ℝ}
    (homega : ContinuousAt omega x) (heta : ContinuousAt eta x)
    (hregular : weight = 0 ∨
      lehmannDenominator hbar (omega x) (eta x) energyGap ≠ 0) :
    ContinuousAt (fun y => lehmannTerm hbar (omega y) (eta y) energyGap weight) x := by
  rcases hregular with hweight | hden
  · subst weight
    simp only [lehmannTerm, Complex.simplePoleFinitePart_zero]
    exact continuousAt_const
  · have hcont : ContinuousAt
        (fun y => lehmannDenominator hbar (omega y) (eta y) energyGap) x := by
      unfold lehmannDenominator
      fun_prop
    apply ((continuousAt_const (y := weight)).div hcont hden).congr
    filter_upwards [hcont.eventually_ne hden] with y hy
    exact (Complex.simplePoleFinitePart_eq_div _ _ hy).symm

namespace LehmannTransitionData

/-- Time-domain contribution of one canonical transition. -/
noncomputable def timeTerm
    {hbar : ℝ} [_hbar : NeZero hbar] (transition : LehmannTransitionData hbar) (t : ℝ) : ℂ :=
  transition.weight *
    Complex.exp
      (Complex.I * ((((transition.energyGap * t) / hbar : ℝ) : ℂ)))

/-- The pure phase in a canonical time-domain transition does not change its norm. -/
@[simp]
theorem norm_timeTerm
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (t : ℝ) :
    ‖transition.timeTerm t‖ = ‖transition.weight‖ := by
  simp [timeTerm, Complex.norm_exp]

/-- Fixed-rate frequency-domain contribution of one canonical transition. -/
noncomputable def frequencyTerm
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta : ℝ) : ℂ :=
  lehmannTerm hbar omega eta transition.energyGap transition.weight

end LehmannTransitionData

/-- The ordered Lehmann term in energy units. The time-rate prefactor cancels
before any matrix-element or transport specialization. -/
theorem orderedLehmannTransitionData_frequencyTerm_eq_energy
    (hbar omega eta energyM energyN probabilityM probabilityN : ℝ) [NeZero hbar]
    (a b : ℂ) :
    (orderedLehmannTransitionData hbar energyM energyN probabilityM probabilityN a b).frequencyTerm
      omega eta =
      Complex.simplePoleFinitePart (((probabilityN - probabilityM : ℝ) : ℂ) * a * b)
        (((energyM - energyN : ℝ) : ℂ) + (hbar : ℂ) * (omega : ℂ) +
          Complex.I * ((hbar : ℂ) * (eta : ℂ))) := by
  have hhbar := NeZero.ne hbar
  let z : ℂ := ((energyM - energyN : ℝ) : ℂ) + (hbar : ℂ) * (omega : ℂ) +
    Complex.I * ((hbar : ℂ) * (eta : ℂ))
  have hd : lehmannDenominator hbar omega eta (energyM - energyN) =
      (-Complex.I / (hbar : ℂ)) * z := by
    apply Complex.ext <;> simp [lehmannDenominator, z] <;> field_simp [hhbar]; ring
  have hc : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  have hw : (Complex.I / (hbar : ℂ)) * ((probabilityM - probabilityN : ℝ) : ℂ) * a * b =
      (-Complex.I / (hbar : ℂ)) * (((probabilityN - probabilityM : ℝ) : ℂ) * a * b) := by
    have hp : ((probabilityN - probabilityM : ℝ) : ℂ) =
        -((probabilityM - probabilityN : ℝ) : ℂ) := by rw [← Complex.ofReal_neg, neg_sub]
    simp only [hp, neg_div, neg_mul, mul_neg, neg_neg, mul_assoc]
  simp only [LehmannTransitionData.frequencyTerm, lehmannTerm,
    orderedLehmannTransitionData_energyGap, orderedLehmannTransitionData_weight,
    orderedLehmannEnergyGap, orderedLehmannTransitionWeight, hd]
  change Complex.simplePoleFinitePart _ (_ * z) = Complex.simplePoleFinitePart _ z
  have hn := div_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hc
  by_cases hz : z = 0
  · simp only [hz, mul_zero, Complex.simplePoleFinitePart_at_zero]
  rw [hw, Complex.simplePoleFinitePart_eq_div _ _ (mul_ne_zero hn hz),
    Complex.simplePoleFinitePart_eq_div _ _ hz, mul_div_mul_left _ _ hn]

namespace LehmannTransitionData

/-- A transition multiplied by the damped frequency phase, before restricting time to the causal half-line. -/
noncomputable def adiabaticTimeTerm
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta t : ℝ) : ℂ :=
  Complex.exp ((Complex.I * (omega : ℂ) - (eta : ℂ)) * (t : ℂ)) *
    transition.timeTerm t

/-- Combine the switching phase and the ordered Lehmann phase into a single exponential. -/
private theorem adiabaticTimeTerm_eq_weight_mul_exp
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta t : ℝ) :
    transition.adiabaticTimeTerm omega eta t =
      transition.weight * Complex.exp
        (-lehmannDenominator hbar omega eta transition.energyGap * (t : ℂ)) := by
  rw [adiabaticTimeTerm, timeTerm, mul_left_comm, ← Complex.exp_add, lehmannDenominator]
  congr 2
  push_cast
  ring

/-- The decay rate controls the absolute convergence of a single switched mode. -/
theorem integrableOn_adiabaticTimeTerm_Ioi_zero
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) :
    IntegrableOn (transition.adiabaticTimeTerm omega eta) (Ioi 0) volume := by
  have hmode := integrableOn_exp_mul_complex_Ioi
    (a := -lehmannDenominator hbar omega eta transition.energyGap)
    (by simpa using hη) 0
  simpa only [IntegrableOn, ← adiabaticTimeTerm_eq_weight_mul_exp] using
    hmode.const_mul transition.weight

/-- The causal integral of a switched transition is its fixed-rate frequency term. -/
theorem integral_adiabaticTimeTerm_Ioi_zero
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) :
    (∫ t : ℝ in Ioi 0, transition.adiabaticTimeTerm omega eta t) =
      transition.frequencyTerm omega eta := by
  have hi := transition.integrableOn_adiabaticTimeTerm_Ioi_zero omega eta hη
  have hmode := integrableOn_exp_mul_complex_Ioi
    (a := -lehmannDenominator hbar omega eta transition.energyGap)
    (by simpa using hη) 0
  have hweighted := hmode.const_mul transition.weight
  have hd := lehmannDenominator_ne_zero hbar omega eta transition.energyGap hη.ne'
  simp_rw [adiabaticTimeTerm_eq_weight_mul_exp]
  rw [integral_const_mul, integral_exp_mul_complex_Ioi
    (a := -lehmannDenominator hbar omega eta transition.energyGap) (by simpa using hη)]
  simp [frequencyTerm, lehmannTerm, Complex.simplePoleFinitePart_eq_div _ _ hd, div_eq_mul_inv]

/-- The absolute integral of a switched transition is independent of frequency and gap.
The estimate is at fixed positive rate and is not uniform as the rate goes to zero. -/
theorem integral_norm_adiabaticTimeTerm_Ioi_zero
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) :
    (∫ t : ℝ in Ioi 0, ‖transition.adiabaticTimeTerm omega eta t‖) =
      (1 / eta) * ‖transition.weight‖ := by
  have hi := (transition.integrableOn_adiabaticTimeTerm_Ioi_zero omega eta hη).norm
  have hmode := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hη) 0
  have hweighted := hmode.mul_const ‖transition.weight‖
  simp [adiabaticTimeTerm, Complex.norm_exp, -neg_mul, integral_mul_const,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hη)]

/-- The fixed-rate resolvent contribution is bounded by the absolute time integral. -/
theorem norm_frequencyTerm_le
    {hbar : ℝ} [NeZero hbar] (transition : LehmannTransitionData hbar) (omega eta : ℝ) (hη : 0 < eta) :
    ‖transition.frequencyTerm omega eta‖ ≤ (1 / eta) * ‖transition.weight‖ := by
  have hi := transition.integrableOn_adiabaticTimeTerm_Ioi_zero omega eta hη
  have hnorm := hi.norm
  rw [← transition.integral_adiabaticTimeTerm_Ioi_zero omega eta hη,
    ← transition.integral_norm_adiabaticTimeTerm_Ioi_zero omega eta hη]
  exact norm_integral_le_integral_norm _

/-- An absolutely summable family of canonical transition weights produces a summable
fixed-rate frequency series at any strictly positive switching rate. -/
theorem summable_frequencyTerm_of_pos
    {κ : Type*} {hbar : ℝ} [NeZero hbar] (omega eta : ℝ)
    (transition : κ → LehmannTransitionData hbar)
    (hweight : Summable fun j => ‖(transition j).weight‖) (heta : 0 < eta) :
    Summable fun j => (transition j).frequencyTerm omega eta := by
  apply (hweight.mul_left (1 / eta)).of_norm_bounded
  exact fun j => (transition j).norm_frequencyTerm_le omega eta heta

/-- At each time, the absolute weight sum bounds the oscillatory series before switching. -/
theorem summable_adiabaticTimeTerm
    {κ : Type*} {hbar : ℝ} [NeZero hbar] (transition : κ → LehmannTransitionData hbar)
    (omega eta t : ℝ) (hweight : Summable fun j => ‖(transition j).weight‖) :
    Summable fun j => (transition j).adiabaticTimeTerm omega eta t := by
  have hu : Summable fun j => (transition j).timeTerm t := by
    apply Summable.of_norm
    simpa only [norm_timeTerm] using hweight
  exact hu.mul_left (Complex.exp ((Complex.I * (omega : ℂ) - (eta : ℂ)) * (t : ℂ)))

/-- The undamped series converges uniformly by the absolute weight bound.
The common switching phase then gives an integrable series on positive lags. -/
theorem integrableOn_tsum_adiabaticTimeTerm_Ioi_zero
    {κ : Type*} {hbar : ℝ} [NeZero hbar] (transition : κ → LehmannTransitionData hbar)
    (omega eta : ℝ) (hη : 0 < eta) (hweight : Summable fun j => ‖(transition j).weight‖) :
    IntegrableOn (fun t => ∑' j, (transition j).adiabaticTimeTerm omega eta t) (Ioi 0) volume := by
  have hn (t : ℝ) : Summable fun j => ‖(transition j).timeTerm t‖ := by
    simpa only [norm_timeTerm] using hweight
  have hu (t : ℝ) := (hn t).of_norm
  have hs (t : ℝ) : Summable fun j =>
      Complex.exp ((Complex.I * (omega : ℂ) - (eta : ℂ)) * (t : ℂ)) * (transition j).timeTerm t :=
    (hu t).mul_left _
  have hc : Continuous (fun t => ∑' j, (transition j).timeTerm t) :=
    continuous_tsum (fun j => by unfold timeTerm; fun_prop)
      hweight (fun j t => (norm_timeTerm _ _).le)
  have hphase := integrableOn_exp_mul_complex_Ioi
    (a := Complex.I * (omega : ℂ) - (eta : ℂ)) (by simpa using hη) 0
  simp_rw [adiabaticTimeTerm, tsum_mul_left]
  apply hphase.mul_bdd (c := ∑' j, ‖(transition j).weight‖) hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    simpa only [norm_timeTerm] using norm_tsum_le_tsum_norm (hn t)

/-- Absolute weight summability permits exchanging the transition sum with the causal integral. -/
theorem integral_tsum_adiabaticTimeTerm_Ioi_zero
    {κ : Type*} [Countable κ] {hbar : ℝ} [NeZero hbar]
    (transition : κ → LehmannTransitionData hbar) (omega eta : ℝ)
    (hη : 0 < eta) (hweight : Summable fun j => ‖(transition j).weight‖) :
    (∫ t : ℝ in Ioi 0, ∑' j, (transition j).adiabaticTimeTerm omega eta t) =
      ∑' j, (transition j).frequencyTerm omega eta := by
  have hInt (j : κ) := (transition j).integrableOn_adiabaticTimeTerm_Ioi_zero omega eta hη
  have hnorm (j : κ) := (hInt j).norm
  have hi := integrableOn_tsum_adiabaticTimeTerm_Ioi_zero transition omega eta hη hweight
  have hs (t : ℝ) := summable_adiabaticTimeTerm transition omega eta t hweight
  have hnormSum : Summable fun j =>
      ∫ t in Ioi (0 : ℝ), ‖(transition j).adiabaticTimeTerm omega eta t‖ := by
    simp_rw [integral_norm_adiabaticTimeTerm_Ioi_zero _ _ _ hη]
    exact hweight.mul_left (1 / eta)
  have hsum : HasSum (fun j => (transition j).frequencyTerm omega eta)
      (∫ t in Ioi (0 : ℝ), ∑' j, (transition j).adiabaticTimeTerm omega eta t) := by
    refine (hasSum_integral_of_summable_integral_norm hInt hnormSum).congr_fun ?_
    exact fun j => ((transition j).integral_adiabaticTimeTerm_Ioi_zero omega eta hη).symm
  exact hsum.tsum_eq.symm

end LehmannTransitionData

end
end LinearResponse
end QuantumTheory
