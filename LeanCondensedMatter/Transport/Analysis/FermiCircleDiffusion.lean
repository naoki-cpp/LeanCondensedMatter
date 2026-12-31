import Mathlib.MeasureTheory.Integral.IntervalAverage
import LeanCondensedMatter.Math.Analysis.Calculus.IntervalAverage
import LeanCondensedMatter.Transport.Analysis.FermiCircle

set_option linter.style.header false

/-!
# Density response of a uniformly scattering Fermi circle

The collision rate is constant in the relative angle. The real and imaginary parts of
the angular Fourier–Laplace equation are solved without truncating angular harmonics.
At positive Laplace rate the normalized density response has a diffusive scaling limit
with coefficient `v²/(2r)`. Compare the first-harmonic gradient argument in
[Levitov, Sec. 4](https://www.mit.edu/~levitov/8513/lec567.pdf#page=6).
This is a kinetic result for a specified shell kernel, not a microscopic RA diffuson,
a real-frequency continuation, or a collision-kernel derivation from a disorder law.
-/

namespace QuantumTheory.Transport

noncomputable section

open MeasureTheory Filter
open scoped Topology
open AngularHarmonics

private theorem circleCollision_uniform (r : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (φ : ℝ) :
    circleCollision (fun _ => r) f φ = r * ((⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) - f φ) := by
  rw [circleCollision_eq_gain_sub _ _ (continuous_const.intervalIntegrable _ _) hf, circleGain,
    average_const_mul, intervalAverage_const Real.two_pi_pos.ne]
  simp only [add_comm φ, hp.intervalAverage_comp_add_right hf Real.two_pi_pos.ne, mul_sub]

private theorem shellDen_pos (a b θ : ℝ) (ha : 0 < a) :
    0 < a ^ 2 + b ^ 2 * Real.cos θ ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Moment after pointwise inversion of the streaming and loss terms; `a = s + r`,
`b = q * v`. The collision gain is treated self-consistently below. -/
def circleStreamingMoment (a b : ℝ) (ha : 0 < a) : ℝ :=
  have _hd (θ : ℝ) := (shellDen_pos a b θ ha).ne'
  (⨍ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 / (a ^ 2 + b ^ 2 * Real.cos θ ^ 2))

/-- Direct two-sided control, without removing any angular harmonics. -/
theorem circleStreamingMoment_bounds (a b : ℝ) (ha : 0 < a) :
    1 / (2 * (a ^ 2 + b ^ 2)) ≤ circleStreamingMoment a b ha ∧
      circleStreamingMoment a b ha ≤ 1 / (2 * a ^ 2) := by
  have hc : (⨍ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2) = 1 / 2 := by
    simpa only [one_mul, one_pow] using intervalAverage_mul_cos_sq 1
  let f := fun θ : ℝ => Real.cos θ ^ 2 / (a ^ 2 + b ^ 2 * Real.cos θ ^ 2)
  have hc₂ : Continuous (fun θ : ℝ => Real.cos θ ^ 2) := Real.continuous_cos.pow 2
  have hd : Continuous (fun θ : ℝ => a ^ 2 + b ^ 2 * Real.cos θ ^ 2) :=
    continuous_const.add (continuous_const.mul hc₂)
  have hf : Continuous f := hc₂.div hd (fun θ => (shellDen_pos a b θ ha).ne')
  change _ ≤ (⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) ∧ (⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) ≤ _
  have h₁ := intervalAverage_mono (a := 0) (b := 2 * Real.pi)
    (f := fun θ => (1 / (a ^ 2 + b ^ 2)) * Real.cos θ ^ 2)
    (g := f) Real.two_pi_pos.ne ((continuous_const.mul hc₂).intervalIntegrable _ _)
    (hf.intervalIntegrable _ _) (fun θ _ => by
      dsimp [f]
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (shellDen_pos a b θ ha)
        (add_le_add le_rfl (mul_le_of_le_one_right (sq_nonneg b) (Real.cos_sq_le_one θ))))
  have h₂ := intervalAverage_mono (a := 0) (b := 2 * Real.pi) (f := f)
    (g := fun θ => (1 / a ^ 2) * Real.cos θ ^ 2) Real.two_pi_pos.ne (hf.intervalIntegrable _ _)
    ((continuous_const.mul hc₂).intervalIntegrable _ _) (fun θ _ => by
      dsimp [f]
      rw [one_div, mul_comm (a ^ 2)⁻¹, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (sq_pos_of_pos ha) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  rw [average_const_mul, hc, one_div_mul_one_div_rev] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Density channel of the uniformly scattering shell driven by a constant unit source
in the real component. The numerator, not just the denominator, is part of the response. -/
def uniformCircleDensityResponse (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) : ℝ :=
  let K := circleStreamingMoment (s + r) b (add_pos hs hr)
  have hK : 0 ≤ K := le_trans (by positivity) (circleStreamingMoment_bounds _ _ (add_pos hs hr)).1
  have _hd : 0 < s + r * b ^ 2 * K :=
    add_pos_of_pos_of_nonneg hs (mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) hK)
  (1 - b ^ 2 * K) / (s + r * b ^ 2 * K)

/-- Solve the full angular Fourier–Laplace equation at positive Laplace rate.
The real density mean is identified explicitly. No density/current moment
closure is imposed. The signs correspond to streaming `+i b cos θ`. -/
theorem uniformCircleDensityResponse_realization (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      Function.Periodic f (2 * Real.pi) ∧ Function.Periodic g (2 * Real.pi) ∧
      (⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) = uniformCircleDensityResponse r s b hr hs ∧
      (⨍ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 0 ∧
      (∀ θ, s * f θ - b * Real.cos θ * g θ - circleCollision (fun _ => r) f θ = 1) ∧
      (∀ θ, s * g θ + b * Real.cos θ * f θ - circleCollision (fun _ => r) g θ = 0) := by
  let a := s + r
  let K := circleStreamingMoment a b (add_pos hs hr)
  generalize hMdef : uniformCircleDensityResponse r s b hr hs = M
  have ha : 0 < a := add_pos hs hr
  have hK : 0 ≤ K := le_trans (by positivity) (circleStreamingMoment_bounds a b ha).1
  have hden : s + r * b ^ 2 * K ≠ 0 :=
    (add_pos_of_pos_of_nonneg hs (mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) hK)).ne'
  have hM : M * (s + r * b ^ 2 * K) = 1 - b ^ 2 * K := by
    rw [← hMdef]
    exact div_mul_cancel₀ _ hden
  set d := fun θ : ℝ => a ^ 2 + b ^ 2 * Real.cos θ ^ 2 with hdef
  clear_value d
  let f := fun θ => (1 + r * M) * (a / d θ)
  let g := fun θ => (1 + r * M) * (-b * Real.cos θ / d θ)
  have hd : ∀ θ, d θ ≠ 0 := by
    rw [hdef]
    exact fun θ => (shellDen_pos a b θ ha).ne'
  have df : Continuous d := by rw [hdef]; fun_prop
  have hf : Continuous f := ((continuous_const (y := a)).div df hd).const_mul _
  have hg : Continuous g := ((by fun_prop : Continuous
    (fun θ => -b * Real.cos θ)).div df hd).const_mul _
  have pf : Function.Periodic f (2 * Real.pi) := fun θ => by
    simp [f, hdef, Real.cos_add_two_pi]
  have pg : Function.Periodic g (2 * Real.pi) := fun θ => by
    simp [g, hdef, Real.cos_add_two_pi]
  have mf : (⨍ θ in (0 : ℝ)..(2 * Real.pi), f θ) = M := by
    rw [show f = (fun θ => ((1 + r * M) / a) *
        (1 - b ^ 2 * (Real.cos θ ^ 2 / d θ))) by
      funext θ
      simp only [f, hdef]
      field_simp [(shellDen_pos a b θ ha).ne', ha.ne']
      ring]
    rw [average_const_mul, setAverage_fun_sub (f := fun _ => (1 : ℝ))
      (g := fun θ => b ^ 2 * (Real.cos θ ^ 2 / d θ)) continuous_const.integrableOn_uIoc
      ((Continuous.div (by fun_prop) df hd).intervalIntegrable 0 (2 * Real.pi) |>.const_mul (b ^ 2)).def',
      intervalAverage_const Real.two_pi_pos.ne, average_const_mul]
    rw [hdef]
    change (1 + r * M) / a * (1 - b ^ 2 * K) = M
    field_simp [ha.ne']
    dsimp [a]
    linear_combination -hM
  have mg : (⨍ θ in (0 : ℝ)..(2 * Real.pi), g θ) = 0 := by
    have htrans := pg.intervalAverage_comp_add_right hg Real.two_pi_pos.ne Real.pi
    have hneg (θ : ℝ) : g (θ + Real.pi) = (-1) * g θ := by
      have hdπ : d (θ + Real.pi) = d θ := by simp [hdef, Real.cos_add_pi]
      simp only [g, hdπ, Real.cos_add_pi, mul_neg, neg_div, neg_one_mul]
    simp_rw [hneg] at htrans
    rw [average_const_mul] at htrans
    linarith
  refine ⟨f, g, hf, hg, pf, pg, mf, mg, ?_, ?_⟩
  · intro θ
    rw [circleCollision_uniform r f hf pf, mf]
    dsimp [f, g]
    field_simp [hd θ]
    rw [hdef]
    dsimp [a]
    ring
  · intro θ
    rw [circleCollision_uniform r g hg pg, mg]
    dsimp [f, g]
    field_simp [hd θ]
    rw [hdef]
    dsimp [a]
    ring

/-- At the parabolic scale `s = ε² z, b = ε qv` the normalized
density response tends to `1/(z + Dq²)`, with `D = v²/(2r)`.
This is a positive-real Laplace statement and makes no claim about a real-frequency pole. -/
theorem tendsto_uniformCircleDensityResponse_diffusive
    (r z q v : ℝ) (hr : 0 < r) (hz : 0 < z) :
    have _hd : z + v ^ 2 / (2 * r) * q ^ 2 ≠ 0 := by positivity
    Tendsto (fun ε : ℝ => if h : 0 < ε then
      ε ^ 2 * uniformCircleDensityResponse r (ε ^ 2 * z) (ε * (q * v)) hr
        (mul_pos (sq_pos_of_pos h) hz) else 0)
      (𝓝[>] 0) (𝓝 (1 / (z + (v ^ 2 / (2 * r)) * q ^ 2))) := by
  intro _hz
  let x : ℝ → ℝ := fun ε => ε ^ 2 * z + r
  let y : ℝ → ℝ := fun ε => ε * (q * v)
  have hxpos (ε : ℝ) : 0 < x ε := add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) hz.le) hr
  let A := fun ε => circleStreamingMoment (x ε) (y ε) (hxpos ε)
  have hx : Continuous x := ((continuous_id.pow 2).mul continuous_const).add continuous_const
  have hy : Continuous y := continuous_id.mul continuous_const
  have hlim (g : ℝ → ℝ) (hg : Continuous g) (hg₀ : g 0 = 0) (hgpos : ∀ ε, 0 ≤ g ε) :
      Tendsto (fun ε => 1 / (2 * (x ε ^ 2 + g ε))) (𝓝[>] 0) (𝓝 (1 / (2 * r ^ 2))) := by
    have _hp (ε : ℝ) := add_pos_of_pos_of_nonneg (sq_pos_of_pos (hxpos ε)) (hgpos ε)
    let d : ℝ → ℝ := fun ε => 2 * (x ε ^ 2 + g ε)
    have hd : Continuous d := continuous_const.mul ((hx.pow 2).add hg)
    have hd₀ : d 0 = 2 * r ^ 2 := by simp [d, x, hg₀]
    have hnz : d 0 ≠ 0 := by rw [hd₀]; positivity
    rw [← hd₀]
    exact (continuousAt_const.div hd.continuousAt hnz).continuousWithinAt
  have h₁ := hlim (fun ε => y ε ^ 2) (hy.pow 2) (by simp [y]) (fun ε => sq_nonneg _)
  have h₂ : Tendsto (fun ε => 1 / (2 * x ε ^ 2)) (𝓝[>] 0) (𝓝 (1 / (2 * r ^ 2))) := by
    simpa only [add_zero] using hlim (fun _ => 0) continuous_const rfl (fun _ => le_rfl)
  have hA : Tendsto A (𝓝[>] 0) (𝓝 (1 / (2 * r ^ 2))) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂
      (Filter.Eventually.of_forall fun ε => ?_) (Filter.Eventually.of_forall fun ε => ?_)
    · exact (circleStreamingMoment_bounds _ _ (add_pos_of_nonneg_of_pos (by positivity) hr)).1
    · exact (circleStreamingMoment_bounds _ _ (add_pos_of_nonneg_of_pos (by positivity) hr)).2
  have hpow : Tendsto (fun ε : ℝ => (ε * (q * v)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => y ε ^ 2) (𝓝[>] 0) (𝓝 (y 0 ^ 2)) :=
      (hy.pow 2).continuousAt.continuousWithinAt
    simpa [y] using h
  have hd : 0 < z + r * (q * v) ^ 2 * (1 / (2 * r ^ 2)) :=
    add_pos_of_pos_of_nonneg hz (by positivity)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub (hpow.mul hA)
  have hb := (tendsto_const_nhds (x := z)).add
    ((tendsto_const_nhds (x := r * (q * v) ^ 2)).mul hA)
  have hl := ht.div hb hd.ne'
  rw [zero_mul, sub_zero, show z + r * (q * v) ^ 2 * (1 / (2 * r ^ 2)) =
    z + v ^ 2 / (2 * r) * q ^ 2 by field_simp [hr.ne']] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
  have he : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
  rw [dite_eq_left (Set.mem_Ioi.mp hε)]
  have hK : 0 ≤ A ε := le_trans (by positivity)
    (circleStreamingMoment_bounds _ _ (add_pos_of_nonneg_of_pos (by positivity) hr)).1
  have hdε : 0 < z + r * (q * v) ^ 2 * A ε :=
    add_pos_of_pos_of_nonneg hz (mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) hK)
  have _hprod := mul_ne_zero (pow_ne_zero 2 he) hdε.ne'
  have _hsum : ε ^ 2 * z + r * (ε * (q * v)) ^ 2 * A ε ≠ 0 := by positivity
  unfold uniformCircleDensityResponse
  change (1 - (ε * (q * v)) ^ 2 * A ε) / (z + r * (q * v) ^ 2 * A ε) =
    ε ^ 2 * ((1 - (ε * (q * v)) ^ 2 * A ε) /
      (ε ^ 2 * z + r * (ε * (q * v)) ^ 2 * A ε))
  rw [show ε ^ 2 * z + r * (ε * (q * v)) ^ 2 * A ε =
    ε ^ 2 * (z + r * (q * v) ^ 2 * A ε) by ring]
  field_simp [he, hdε.ne']

end
end QuantumTheory.Transport
