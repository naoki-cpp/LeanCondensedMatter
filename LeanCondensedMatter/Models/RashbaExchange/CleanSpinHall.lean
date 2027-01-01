import LeanCondensedMatter.Models.RashbaExchange.HelicityGrid
import LeanCondensedMatter.Models.RashbaExchange.IsotropicFermiShell
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Clean two-sheet Rashba spin Hall conductivity

Sinova et al., PRL 92, 126603 (2004), in physical momentum coordinates.
At zero temperature only the annulus between the two Fermi circles contributes:
the common occupation cancels in the Lehmann numerator. The paired poles give a bounded
factor, so dominated convergence also gives the dc limit after integration.
The switching parameter is an energy, not a disorder self-energy.
-/

namespace QuantumTheory.Models.RashbaExchange.HelicityGrid

open Filter Topology LinearResponse TwoBand

noncomputable section

private theorem polarEnergy (m a r θ : ℝ) [NeZero m] (ha : 0 < a) (hr : 0 < r) :
    spinOrbitEnergy ⟨m, a, 0, NeZero.ne m⟩ (r * Real.cos θ) (r * Real.sin θ) = a * r := by
  unfold spinOrbitEnergy spinOrbitEnergySq
  simp only [mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one, zero_pow (by decide : 2 ≠ 0),
    add_zero]
  rw [← mul_pow, Real.sqrt_sq (by positivity)]

/-- DC contribution per dr dθ before multiplication by the continuum prefactor.
The charge q is signed. The polar Jacobian cancels the inverse radius. -/
def cleanSpinHallDensity (m a q h θ : ℝ) [_hm : NeZero m] [_ha : NeZero a] : ℝ :=
  -q * h ^ 2 / (4 * m * a) * Real.sin θ ^ 2

private theorem gap_ne (g : ℂ) (hg : g.re ≠ 0) (t : ℝ) :
    g + Complex.I * t ≠ 0 := by
  intro he
  exact hg (by simpa using congrArg Complex.re he)

/-- Ratio of the paired interband response at imaginary energy i t to its dc
value for gap g. The t = 0 branch is used only at nonzero gaps. -/
def interbandWeight (g t : ℝ) : ℝ :=
  if ht : t = 0 then 1 else
    have _hd : g ^ 2 + t ^ 2 ≠ 0 := by positivity
    g ^ 2 / (g ^ 2 + t ^ 2)

private theorem weight_limit (g : ℝ) (hg : g ≠ 0) :
    Tendsto (interbandWeight g) (𝓝[>] 0) (𝓝 1) := by
  have hd (t : ℝ) : g ^ 2 + t ^ 2 ≠ 0 := by positivity
  have hc : Continuous (fun t : ℝ => g ^ 2 / (g ^ 2 + t ^ 2)) :=
    continuous_const.div (show Continuous (fun t : ℝ => g ^ 2 + t ^ 2) by fun_prop) hd
  have hl := hc.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
  simp only [ContinuousWithinAt, zero_pow (by decide : 2 ≠ 0), add_zero, div_self (pow_ne_zero 2 hg)] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp [interbandWeight, (show 0 < t from ht).ne']

private theorem pairedResponse (r h g t : ℝ) (c : ℂ) (hg : g ≠ 0) (ht : 0 < t) :
    have _hm := gap_ne (-↑g) (by simpa using hg) t
    have _hp := gap_ne (↑g) (by simpa using hg) t
    (-r * h : ℂ) / t * (Complex.I * c / (-↑g + Complex.I * t) +
      Complex.I * c / (↑g + Complex.I * t)) =
      (interbandWeight g t : ℂ) * (-(2 * (r : ℂ) * h * c) / (g : ℂ) ^ 2) := by
  intro hm hp
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast hg
  have hd : (g : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast (show g ^ 2 + t ^ 2 ≠ 0 by positivity)
  have he : (-↑g + Complex.I * t) * (↑g + Complex.I * t) =
      -((g : ℂ) ^ 2 + (t : ℂ) ^ 2) := by
    ring_nf
    simp [Complex.I_sq]
    ring
  simp only [interbandWeight, dite_eq_right ht.ne']
  push_cast
  rw [div_add_div _ _ hm hp, he]
  field_simp
  ring_nf
  simp [Complex.I_sq]

/-- For a singly occupied momentum the electric-field conversion -ℏ/t and
polar Jacobian r give the dc density times a radial factor at z = i t. -/
theorem cleanSpinHallResponse (m a q h r θ t : ℝ) [NeZero m] [NeZero a]
    (ha : 0 < a) (hr : 0 < r) (ht : 0 < t) :
    let p := fun _ : Unit => (r * Real.cos θ, r * Real.sin θ)
    let f := fun i : Unit × Fin 2 => if i.2 = 0 then (1 : ℝ) else 0
    let T := table m a q h p f (fun _ =>
      (polarEnergy m a r θ ha hr).trans_ne (mul_pos ha hr).ne')
    (-r * h : ℂ) / t * finiteLehmannTableComplexEnergyResponse T (Complex.I * t) =
      (interbandWeight (2 * (a * r)) t : ℂ) * (cleanSpinHallDensity m a q h θ : ℂ) := by
  intro p f T
  have hg : 2 * (a * r) ≠ 0 := by positivity
  let c : ℂ := ((r * Real.sin θ / m * h * q * a *
    (a * (r * Real.sin θ) / (a * r)) / 2 : ℝ) : ℂ)
  have h0 : -(2 * (r : ℂ) * h * c) / ((↑(2 * (a * r) : ℝ) : ℂ) ^ 2) =
      (cleanSpinHallDensity m a q h θ : ℂ) := by
    have hm : (m : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne m
    have har : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hrr : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    unfold c cleanSpinHallDensity
    push_cast
    field_simp
    ring
  rw [← h0, ← pairedResponse r h _ t c hg ht]
  have hn (d : ℝ) : (d : ℂ) + Complex.I * t ≠ 0 := by
    intro he
    exact ht.ne' (by simpa using congrArg Complex.im he)
  unfold T
  rw [spectralResponse _ _ _ _ _ _ _ _ (fun _ _ => hn _)]
  simp only [Fintype.sum_unique, p, f, polarEnergy m a r θ ha hr,
    one_ne_zero, ↓reduceIte, sub_zero, one_mul]
  rw [Complex.ofReal_mul 2 (a * r), Complex.ofReal_ofNat]

/-- On a singly occupied momentum, take z = i t with t > 0. The conversion
from vector potential to electric field multiplies the response by -ℏ/t. -/
theorem tendsto_cleanSpinHallDensity (m a q h r θ : ℝ) [NeZero m] [NeZero a]
    (ha : 0 < a) (hr : 0 < r) :
    let p := fun _ : Unit => (r * Real.cos θ, r * Real.sin θ)
    let f := fun i : Unit × Fin 2 => if i.2 = 0 then (1 : ℝ) else 0
    let T := table m a q h p f (fun _ =>
      (polarEnergy m a r θ ha hr).trans_ne (mul_pos ha hr).ne')
    Tendsto (fun t : ℝ => (-r * h : ℂ) / t *
      finiteLehmannTableComplexEnergyResponse T (Complex.I * t))
      (𝓝[>] 0) (𝓝 (cleanSpinHallDensity m a q h θ : ℂ)) := by
  intro p f T
  have hl := (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (weight_limit (2 * (a * r)) (by positivity))).mul_const (cleanSpinHallDensity m a q h θ : ℂ)
  rw [Complex.ofReal_one, one_mul] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (cleanSpinHallResponse m a q h r θ t ha hr ht).symm

/-- The Fermi annulus integral of the clean dc density is e/(8π) for q = -e. -/
theorem cleanSpinHallConductivity (m a ε e h : ℝ) [NeZero m] [NeZero a] [NeZero h]
    (hm : 0 < m) (ha : 0 < a) (hε : 0 < ε) :
    let K := Real.sqrt (2 * m * ε + (m * a) ^ 2)
    have _hi : IntervalIntegrable (fun θ => cleanSpinHallDensity m a (-e) h θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (show Continuous (fun θ => cleanSpinHallDensity m a (-e) h θ) by
        unfold cleanSpinHallDensity
        fun_prop).intervalIntegrable _ _
    0 < K - m * a ∧
    Transport.momentumMeasurePrefactor h *
      (∫ _r in (K - m * a)..(K + m * a),
        ∫ θ in (0 : ℝ)..(2 * Real.pi), cleanSpinHallDensity m a (-e) h θ) =
      e / (8 * Real.pi) := by
  intro K _hi
  have hinner : 0 < K - m * a := by
    simpa only [K, bandSign_upper, one_mul] using (metallicFermiShell m a ε hm ha hε .upper).1
  refine ⟨hinner, ?_⟩
  have hh := NeZero.ne h
  have hπ := Real.pi_pos
  unfold cleanSpinHallDensity Transport.momentumMeasurePrefactor
  rw [intervalIntegral.integral_const_mul, integral_sin_sq, Real.sin_zero, Real.sin_two_pi,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp
  ring

private theorem continuous_weight (a t : ℝ) :
    Continuous (fun r : ℝ => interbandWeight (2 * (a * r)) t) := by
  by_cases ht : t = 0
  · simp only [interbandWeight, ht, ↓reduceDIte]
    exact continuous_const
  simp only [interbandWeight, dite_eq_right ht]
  have hc : Continuous (fun r : ℝ => (2 * (a * r)) ^ 2) := by fun_prop
  have hd (r : ℝ) : (2 * (a * r)) ^ 2 + t ^ 2 ≠ 0 := by positivity
  exact hc.div (hc.add continuous_const) hd

/-- Taking the clean dc limit after the physical momentum integral gives the
same universal value. The radial weight in cleanSpinHallResponse is independent
of the polar angle, and bounded by one at every positive switching energy. -/
theorem tendsto_cleanSpinHallConductivity (m a ε e h : ℝ) [NeZero m] [NeZero a] [NeZero h]
    (hm : 0 < m) (ha : 0 < a) (hε : 0 < ε) :
    let K := Real.sqrt (2 * m * ε + (m * a) ^ 2)
    have _hi : IntervalIntegrable (fun θ => cleanSpinHallDensity m a (-e) h θ)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (show Continuous (fun θ => cleanSpinHallDensity m a (-e) h θ) by
        unfold cleanSpinHallDensity
        fun_prop).intervalIntegrable _ _
    let C := ∫ θ in (0 : ℝ)..(2 * Real.pi), cleanSpinHallDensity m a (-e) h θ
    Tendsto (fun t : ℝ =>
      have _hr := ((continuous_weight a t).mul (continuous_const (y := C))).intervalIntegrable
        (μ := MeasureTheory.volume) (K - m * a) (K + m * a)
      Transport.momentumMeasurePrefactor h *
        ∫ r in (K - m * a)..(K + m * a), interbandWeight (2 * (a * r)) t * C)
      (𝓝[>] 0) (𝓝 (e / (8 * Real.pi))) := by
  intro K _hi C
  obtain ⟨hinner, hval⟩ := cleanSpinHallConductivity m a ε e h hm ha hε
  rw [← hval]
  apply Filter.Tendsto.const_mul
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ‖C‖)
  · exact Eventually.of_forall fun t =>
      ((continuous_weight a t).mul continuous_const).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    apply MeasureTheory.ae_of_all
    intro r _
    have hw : ‖interbandWeight (2 * (a * r)) t‖ ≤ 1 := by
      simp only [interbandWeight, dite_eq_right ht'.ne', Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg t)) (by positivity)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) hw
  · exact intervalIntegrable_const
  · apply MeasureTheory.ae_of_all
    intro r hr
    have hab : K - m * a ≤ K + m * a := by linarith [mul_pos hm ha]
    rw [Set.uIoc_of_le hab] at hr
    have hr' : 0 < r := lt_trans hinner hr.1
    simpa only [one_mul] using (weight_limit (2 * (a * r)) (by positivity)).mul_const C

end
end QuantumTheory.Models.RashbaExchange.HelicityGrid
