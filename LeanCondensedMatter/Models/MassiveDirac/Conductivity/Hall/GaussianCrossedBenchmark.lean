import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadderZeroBroadening
import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.AnalyticWronskian
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.RadialMoments
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.Series
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Gaussian crossed Hall benchmark identities

For scalar Gaussian white noise, [Ado et al., Eqs. (12a–c)](https://arxiv.org/pdf/1504.03658#page=4)
give the non-crossing terms. Adding [Eq. (17)](https://arxiv.org/pdf/1504.03658#page=5)
to Eq. (12c) yields the full skew term. This restores the factor `m` missing in the
displayed arXiv v3 Eq. (18) and makes the result odd under mass reversal.
The [correlated-disorder calculation, Eqs. (46)–(48)](https://arxiv.org/pdf/1710.09354#page=8)
confirms this total Hall response for a constant disorder correlator, not for all Gaussian disorder.

The vanishing Ψ in Eq. (17) is specific to this benchmark. Nothing here evaluates
the regulated X/Ψ integrals or passes to a physical disorder or broadening limit.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open BesselSecondKind BesselRadialMoments
open MeasureTheory
open scoped Interval

/-- Adding the crossed target to the non-crossing conductivity yields Ado et al., Eq. (4). -/
theorem nonCrossing_add_crossed_eq_whiteNoiseHallBenchmark
    (e hbar m probeEnergy : ℝ) (_hhbar : hbar ≠ 0)
    (_hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0) :
    nonCrossingHallConductivity e hbar m probeEnergy _hhbar _hden +
        (4 * e ^ 2 / planckConstantFromReduced hbar) *
          (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) =
      -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  unfold nonCrossingHallConductivity
  have hh : planckConstantFromReduced hbar ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) _hhbar
  set d := (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2
  have hd : d ≠ 0 := pow_ne_zero 2 _hden
  field_simp [hd, hh]
  ring

/-- The full skew benchmark is the sum of the non-crossing skew and crossed X targets. -/
theorem whiteNoiseSkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    (e hbar m probeEnergy : ℝ) (_hhbar : hbar ≠ 0) (hprobe : probeEnergy ≠ 0) :
    (e ^ 2 / planckConstantFromReduced hbar) *
        (m * (probeEnergy ^ 2 - m ^ 2) * (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) =
      -(e ^ 2 / planckConstantFromReduced hbar) *
          (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) +
        (4 * e ^ 2 / planckConstantFromReduced hbar) *
          (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by positivity
  field_simp [hprobe, hden]
  ring

/-- In the strict metallic regime with nonzero mass and charge, adding the
closed X target reverses the sign of the non-crossing skew benchmark
(Ado et al., Fig. 4 and Eqs. (12c), (17)). This statement concerns skew
scattering, not the total Hall conductivity or a regulated integral. -/
theorem nonCrossingSkew_mul_whiteNoiseSkew_neg
    (e hbar m probeEnergy : ℝ) (he : e ≠ 0) (hhbar : 0 < hbar)
    (hm : m ≠ 0) (hmetal : |m| < probeEnergy) :
    let nonCrossing := -(e ^ 2 / planckConstantFromReduced hbar) *
      (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
        (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))
    let crossed := (4 * e ^ 2 / planckConstantFromReduced hbar) *
      (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)
    nonCrossing * (nonCrossing + crossed) < 0 := by
  have hp : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hgap : 0 < probeEnergy ^ 2 - m ^ 2 := by nlinarith [sq_abs m, abs_nonneg m]
  dsimp only
  rw [← whiteNoiseSkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    e hbar m probeEnergy hhbar.ne' hp.ne']
  unfold planckConstantFromReduced
  field_simp
  rw [mul_zero, neg_lt_zero]
  positivity

/-- Intrinsic, side-jump and full skew terms reconstruct the white-noise Hall benchmark. -/
theorem intrinsic_add_sideJump_add_skew_eq_whiteNoiseHallBenchmark
    (e hbar m probeEnergy : ℝ) (hhbar : hbar ≠ 0)
    (hprobe : probeEnergy ≠ 0) :
    intrinsicHallConductivity e hbar m probeEnergy hhbar +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (2 * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2)))) +
        (e ^ 2 / planckConstantFromReduced hbar) *
          (m * (probeEnergy ^ 2 - m ^ 2) *
            (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) =
      -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  rw [whiteNoiseSkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    e hbar m probeEnergy hhbar hprobe]
  rw [← nonCrossing_add_crossed_eq_whiteNoiseHallBenchmark e hbar m probeEnergy hhbar
    (by positivity)]
  rw [nonCrossingHallConductivity_eq_ado_eq12_sum e hbar m probeEnergy hhbar hprobe]
  exact (add_assoc _ _ _).symm

/-- The white-noise Hall benchmark is odd under mass reversal.

Unlike a bare transcription of the displayed arXiv-v3 Eq. (18), the
reconstructed mechanism sum obeys the expected mass-reversal parity. -/
theorem whiteNoiseHallBenchmark_neg_mass
    (e hbar m probeEnergy : ℝ) (_hhbar : hbar ≠ 0)
    (_hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0) :
    -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * (-m) ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) =
      - (-(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) := by
  rw [show (-m) ^ 3 = -(m ^ 3) by ring, mul_neg, neg_div, mul_neg]

/-- The corrected skew-scattering benchmark inferred from Eqs. (12c) and (17)
is odd under mass reversal. -/
theorem whiteNoiseSkewBenchmark_neg_mass
    (e hbar m probeEnergy : ℝ) (_hhbar : hbar ≠ 0) (_hprobe : probeEnergy ≠ 0) :
    (e ^ 2 / planckConstantFromReduced hbar) *
        ((-m) * (probeEnergy ^ 2 - (-m) ^ 2) *
          (5 * probeEnergy ^ 2 + 3 * (-m) ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * (-m) ^ 2) ^ 2)) =
      - ((e ^ 2 / planckConstantFromReduced hbar) *
        (m * (probeEnergy ^ 2 - m ^ 2) *
          (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))) := by
  simp only [neg_sq, neg_mul, neg_div, mul_neg]

private theorem intervalIntegrable_adoXReference
    (Y₀ Y₁ : ℝ → ℂ)
    (hW : ∀ r : ℝ, 0 < r → Complex.besselJ 1 (r : ℂ) * Y₀ r -
      Complex.besselJ 0 (r : ℂ) * Y₁ r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹)
    (R : ℝ) (hR : 0 < R) :
    IntervalIntegrable (fun r : ℝ => Complex.besselJ 1 (r : ℂ) ^ 2 *
      (Complex.besselJ 1 (r : ℂ) * Y₀ r - Complex.besselJ 0 (r : ℂ) * Y₁ r)) volume 0 R :=
  intervalIntegrable_wronskianBesselIntegrand
    (fun r => Complex.besselJ 1 (r : ℂ) * Y₀ r - Complex.besselJ 0 (r : ℂ) * Y₁ r) R (by
      rw [Set.uIcc_of_le hR.le]
      exact fun r hr hne => hW r (lt_of_le_of_ne hr.1 (Ne.symm hne)))

/-- The X reference integral in Ado et al., Eq. (16a), tends to Eq. (17).
The Bessel moment has limit `1/π`, cancelling the extra `π` in Eq. (16a).
Any representative agreeing with the Y₁ series at positive radii gives
the same limit, independently of its value at the pole.
This does not identify the reference integral with the regulated X trace. -/
theorem adoCrossedXConcreteBesselReference_tendsto_benchmark
    (e hbar m probeEnergy : ℝ) (_hhbar : hbar ≠ 0)
    (_hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0)
    (Y₁ : ℝ → ℂ) (hY₁ : ∀ r : ℝ, ∀ hr : 0 < r,
      Y₁ r = besselY1Series (r : ℂ) (by exact_mod_cast hr.ne')) :
    let factor : ℂ := ↑((4 * e ^ 2 / planckConstantFromReduced hbar) *
      (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) / (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ)
    Filter.Tendsto
      (fun R : ℝ => (Real.pi : ℂ) * factor *
          (∫ r in (0 : ℝ)..R,
            Complex.besselJ 1 (r : ℂ) ^ 2 *
              (Complex.besselJ 1 (r : ℂ) * besselY0Series (r : ℂ) -
                Complex.besselJ 0 (r : ℂ) * Y₁ r)))
      Filter.atTop (nhds factor) := by
  intro factor
  have hfactor : (Real.pi : ℂ) * factor * ((1 / Real.pi : ℝ) : ℂ) = factor := by
    rw [mul_right_comm, ← Complex.ofReal_mul, mul_one_div_cancel Real.pi_ne_zero,
      Complex.ofReal_one, one_mul]
  have hW (r : ℝ) (hr : 0 < r) :
      Complex.besselJ 1 (r : ℂ) * besselY0Series (r : ℂ) -
        Complex.besselJ 0 (r : ℂ) * Y₁ r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹ := by
    rw [hY₁ r hr]
    exact besselY0Y1Series_wronskian (r : ℂ) (by exact_mod_cast hr.ne')
  have _hi := intervalIntegrable_adoXReference (fun r => besselY0Series (r : ℂ)) Y₁ hW
  simpa only [hfactor] using
    (tendsto_integral_wronskianBesselIntegrand_one_div_pi
      (fun r => Complex.besselJ 1 (r : ℂ) * besselY0Series (r : ℂ) -
        Complex.besselJ 0 (r : ℂ) * Y₁ r) hW).const_mul
      ((Real.pi : ℂ) * factor)

open Filter BesselHypergeometric
open scoped Topology

/-- Ado Eq. (16b)'s dimensionless Ψ reference integrand. The second-kind
pair is explicit so that its ODE and endpoint conditions can be stated independently. -/
def adoPsiBesselIntegrand (Y₀ Y₁ : ℝ → ℂ) (s : ℝ) : ℂ :=
  let J := fun n : ℕ => Complex.besselJ n (s : ℂ)
  J 1 ^ 2 * (J 1 * Y₀ s + J 0 * Y₁ s) +
    J 0 * J 1 * Y₀ s * (J 0 - J 2)

private theorem intervalIntegrable_adoPsiBesselIntegrand (Y₀ Y₁ : ℝ → ℂ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (h₀ : ∀ s ∈ Set.uIcc a b, HasDerivAt Y₀ (-Y₁ s) s)
    (h₁ : ∀ s ∈ Set.uIcc a b, 0 < s → HasDerivAt Y₁ (Y₀ s - Y₁ s / (s : ℂ)) s) :
    IntervalIntegrable (adoPsiBesselIntegrand Y₀ Y₁) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro s hs
  have _hs : 0 < s := (lt_min ha hb).trans_le hs.1
  have _hpow (n : ℕ) := ((hasDerivAt_id' (s : ℂ)).div_const (2 : ℂ)).differentiableAt.pow n
  have j (n : ℕ) := (besselJ_nat_hasDerivAt n (s : ℂ)).comp_ofReal.continuousAt.continuousWithinAt
    (s := Set.uIcc a b)
  exact (((j 1).pow 2).mul (((j 1).mul (h₀ s hs).continuousAt.continuousWithinAt).add
    ((j 0).mul (h₁ s hs ((lt_min ha hb).trans_le hs.1)).continuousAt.continuousWithinAt))).add
    ((((j 0).mul (j 1)).mul (h₀ s hs).continuousAt.continuousWithinAt).mul ((j 0).sub (j 2)))

/-- On a positive annulus the Ψ reference integral is an exact boundary
term. The hypotheses are the two local Bessel recurrences, not a cancellation
or a condition on the integral. No limit or regulator is involved. -/
theorem integral_adoPsiBesselIntegrand (Y₀ Y₁ : ℝ → ℂ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (h₀ : ∀ s ∈ Set.uIcc a b, HasDerivAt Y₀ (-Y₁ s) s)
    (h₁ : ∀ s ∈ Set.uIcc a b, 0 < s → HasDerivAt Y₁ (Y₀ s - Y₁ s / (s : ℂ)) s) :
    let J := fun (n : ℕ) (s : ℝ) => Complex.besselJ n (s : ℂ)
    let F := fun s : ℝ =>
      ((s : ℂ) * ((J 0 s) ^ 2 + (J 1 s) ^ 2) - J 0 s * J 1 s) *
        ((s : ℂ) * (J 0 s * Y₀ s + J 1 s * Y₁ s) - J 1 s * Y₀ s)
    (∫ s in a..b, adoPsiBesselIntegrand Y₀ Y₁ s) = F b - F a := by
  intro J F
  have deriv (s : ℝ) (hs : s ∈ Set.uIcc a b) :
      HasDerivAt F (adoPsiBesselIntegrand Y₀ Y₁ s) s := by
    have hn : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (ne_of_gt (lt_of_lt_of_le (lt_min ha hb) hs.1))
    have hrec : 2 * J 1 s = (s : ℂ) * (J 0 s + J 2 s) := by
      simpa [J] using besselJ_nat_recurrence 0 (s : ℂ)
    have hJ₀ := (besselJ_zero_hasDerivAt (s : ℂ)).comp_ofReal
    have hJ₁ := (besselJ_one_hasDerivAt (s : ℂ)).comp_ofReal
    change HasDerivAt (J 0) (-J 1 s) s at hJ₀
    change HasDerivAt (J 1) ((J 0 s - J 2 s) / 2) s at hJ₁
    have hr : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 s := by
      simpa using (hasDerivAt_id (s : ℂ)).comp_ofReal
    have hJ₁' : HasDerivAt (J 1) (J 0 s - J 1 s / (s : ℂ)) s :=
      hJ₁.congr_deriv (by field_simp [hn]; linear_combination hrec)
    have hA := (hr.mul ((hJ₀.pow 2).add (hJ₁'.pow 2))).sub (hJ₀.mul hJ₁')
    have hB := (hr.mul ((hJ₀.mul (h₀ s hs)).add (hJ₁'.mul (h₁ s hs ((lt_min ha hb).trans_le hs.1))))).sub (hJ₁'.mul (h₀ s hs))
    have dA := hA.congr_deriv (show _ = J 0 s * J 1 s / (s : ℂ) by
      simp only [Pi.add_apply, Pi.pow_apply]
      field_simp
      ring)
    have dB := hB.congr_deriv (show _ = J 1 s * Y₀ s / (s : ℂ) by
      simp only [Pi.add_apply, Pi.mul_apply]
      field_simp
      ring)
    apply (dA.mul dB).congr_deriv
    change _ = (J 1 s) ^ 2 * (J 1 s * Y₀ s + J 0 s * Y₁ s) +
      J 0 s * J 1 s * Y₀ s * (J 0 s - J 2 s)
    simp only [Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply]
    field_simp
    linear_combination -J 0 s * J 1 s * Y₀ s * hrec
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt deriv
    (intervalIntegrable_adoPsiBesselIntegrand Y₀ Y₁ a b ha hb h₀ h₁)

/-- The actual zero-width NCA Hall tensor plus the two *reference* Bessel
integrals tends to the white-noise target. The Wronskian fixes the X normalization;
the Ψ result additionally needs the Neumann recurrences and independent endpoint
data, not an assumed integral value. The auxiliary Bessel cutoffs are not the
physical momentum cutoff or a proof of replacing the regulated crossed trace. -/
theorem tendsto_bornLadder_add_adoBesselReferences
    (e v m μ hbar pMax : ℝ) (hh : 0 < hbar) (hm : |m| < μ)
    (hp : μ ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2)
    (Y₀ Y₁ : ℝ → ℂ)
    (hW : ∀ r : ℝ, 0 < r → Complex.besselJ 1 (r : ℂ) * Y₀ r -
      Complex.besselJ 0 (r : ℂ) * Y₁ r = ((2 / Real.pi : ℝ) : ℂ) * (r : ℂ)⁻¹)
    (h₀ : ∀ s > 0, HasDerivAt Y₀ (-Y₁ s) s)
    (h₁ : ∀ s > 0, HasDerivAt Y₁ (Y₀ s - Y₁ s / (s : ℂ)) s)
    (w : ℕ → Set.Ioi (0 : ℝ)) (lo hi : ℕ → ℝ)
    (hw : Tendsto w atTop (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))))
    (hl : Tendsto lo atTop (nhdsWithin 0 (Set.Ioi 0)))
    (hu : Tendsto hi atTop atTop) :
    letI : NeZero hbar := ⟨hh.ne'⟩
    let J := fun (n : ℕ) (s : ℝ) => Complex.besselJ n (s : ℂ)
    let A := fun s : ℝ => (s : ℂ) * ((J 0 s) ^ 2 + (J 1 s) ^ 2) - J 0 s * J 1 s
    let B := fun s : ℝ => (s : ℂ) * (J 0 s * Y₀ s + J 1 s * Y₁ s) - J 1 s * Y₀ s
    let X : ℂ := ((4 * e ^ 2 / planckConstantFromReduced hbar) *
      (μ * m * (μ ^ 2 - m ^ 2) / (μ ^ 2 + 3 * m ^ 2) ^ 2) : ℝ)
    ∀ c d : ℂ, Tendsto A atTop (𝓝 c) → Tendsto B atTop (𝓝 0) →
      Tendsto B (nhdsWithin 0 (Set.Ioi 0)) (𝓝 d) →
      Tendsto (fun n =>
        (FiniteCutoffBornDyson.surfaceBoundary
          e v m μ (w n).1 hbar pMax (show 0 < (w n).1 from (w n).2).ne').hallComponent 0 1 +
        (Real.pi : ℂ) * X * (∫ s in (0 : ℝ)..hi n,
          Complex.besselJ 1 (s : ℂ) ^ 2 *
            (Complex.besselJ 1 (s : ℂ) * Y₀ s - Complex.besselJ 0 (s : ℂ) * Y₁ s)) +
        ((Real.pi : ℂ) * X / 2) * (∫ s in lo n..hi n, adoPsiBesselIntegrand Y₀ Y₁ s))
        atTop (𝓝 ((-(8 * e ^ 2 / planckConstantFromReduced hbar) *
          (μ * m ^ 3 / (μ ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
  letI : NeZero hbar := ⟨hh.ne'⟩
  intro J A B X c d hA hB hB₀
  have _hX := intervalIntegrable_adoXReference Y₀ Y₁ hW
  have _hΨ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :=
    intervalIntegrable_adoPsiBesselIntegrand Y₀ Y₁ a b ha hb
      (fun s hs => h₀ s ((lt_min ha hb).trans_le hs.1)) (fun s _ hs => h₁ s hs)
  have hA₀ : Tendsto A (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have _hpow (n : ℕ) := ((hasDerivAt_id' (0 : ℂ)).div_const (2 : ℂ)).differentiableAt.pow n
    have j (n : ℕ) : Tendsto (J n) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (J n 0)) :=
      (besselJ_nat_hasDerivAt n (0 : ℂ)).comp_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa [A, J, Complex.besselJ_zero] using
      (hr.mul (((j 0).pow 2).add ((j 1).pow 2))).sub ((j 0).mul (j 1))
  have hΨ : Tendsto (fun n => ∫ s in lo n..hi n, adoPsiBesselIntegrand Y₀ Y₁ s) atTop (𝓝 0) := by
    have hh' := ((hA.comp hu).mul (hB.comp hu)).sub ((hA₀.comp hl).mul (hB₀.comp hl))
    simp only [mul_zero, zero_mul, sub_zero] at hh'
    apply hh'.congr'
    filter_upwards [hl.eventually self_mem_nhdsWithin, hu.eventually_gt_atTop 0] with n hn htop
    have hpos (s : ℝ) (hs : s ∈ Set.uIcc (lo n) (hi n)) : 0 < s :=
      lt_of_lt_of_le (lt_min hn htop) hs.1
    exact (integral_adoPsiBesselIntegrand Y₀ Y₁ (lo n) (hi n) hn htop
      (fun s hs => h₀ s (hpos s hs)) (fun s _ hs => h₁ s hs)).symm
  have hx := ((tendsto_integral_wronskianBesselIntegrand_one_div_pi
    (fun r => Complex.besselJ 1 (r : ℂ) * Y₀ r - Complex.besselJ 0 (r : ℂ) * Y₁ r) hW).comp hu).const_mul
    ((Real.pi : ℂ) * X)
  have hs : (Real.pi : ℂ) * X * ((1 / Real.pi : ℝ) : ℂ) = X := by
    rw [mul_right_comm, ← Complex.ofReal_mul, mul_one_div_cancel Real.pi_ne_zero,
      Complex.ofReal_one, one_mul]
  rw [hs] at hx
  have hN := (FiniteCutoffBornDyson.Hall.ZeroBroadeningWeakDisorder.tendsto_hallComponent_nonCrossing
    e v m μ hbar pMax hh hm hp).comp hw
  have H := (hN.add hx).add (hΨ.const_mul ((Real.pi : ℂ) * X / 2))
  have ht : (nonCrossingHallConductivity e hbar m μ hh.ne' (hallDenominator_ne_zero hm) : ℂ) + X =
      ((-(8 * e ^ 2 / planckConstantFromReduced hbar) * (μ * m ^ 3 / (μ ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) := by
    dsimp only [X]
    rw [← Complex.ofReal_add]
    have hμ := (abs_nonneg m).trans_lt hm
    exact congrArg Complex.ofReal
      (nonCrossing_add_crossed_eq_whiteNoiseHallBenchmark e hbar m μ hh.ne' (by positivity))
  simpa only [Function.comp_apply, mul_zero, add_zero, ht] using H

end

end QuantumTheory.Models.MassiveDirac
