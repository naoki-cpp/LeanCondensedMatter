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

private theorem circleMean_const' (c : ℝ) : circleMean (fun _ => c) = c := by
  unfold circleMean
  rw [intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  field_simp [Real.pi_ne_zero]

private theorem circleMean_mul' (c : ℝ) (f : ℝ → ℝ) :
    circleMean (fun θ => c * f θ) = c * circleMean f := by
  unfold circleMean
  rw [intervalIntegral.integral_const_mul, mul_div_assoc]

private theorem circleMean_mono' {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, f θ ≤ g θ) : circleMean f ≤ circleMean g := by
  unfold circleMean
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono (by positivity)
      (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h) (by positivity)

private theorem circleCollision_uniform (r : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi)) (φ : ℝ) :
    circleCollision (fun _ => r) f φ = r * (circleMean f - f φ) := by
  rw [circleCollision_eq_gain_sub _ _ continuous_const hf, circleMean_const']
  unfold circleGain
  rw [circleMean_mul']
  have h : circleMean (fun θ => f (φ + θ)) = circleMean f := by
    simp only [add_comm φ]
    unfold circleMean
    rw [intervalIntegral.integral_comp_add_right]
    congr 1
    rw [zero_add, add_comm (2 * Real.pi) φ]
    simpa only [zero_add] using hp.intervalIntegral_add_eq φ 0
  rw [h, mul_sub]

private theorem shellDen_pos (a b θ : ℝ) (ha : 0 < a) :
    0 < a ^ 2 + b ^ 2 * Real.cos θ ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Moment after pointwise inversion of the streaming and loss terms; `a = s + r`,
`b = q * v`. The collision gain is treated self-consistently below. -/
def circleStreamingMoment (a b : ℝ) : ℝ :=
  circleMean (fun θ => Real.cos θ ^ 2 / (a ^ 2 + b ^ 2 * Real.cos θ ^ 2))

/-- Direct two-sided control, without removing any angular harmonics. -/
theorem circleStreamingMoment_bounds (a b : ℝ) (ha : 0 < a) :
    1 / (2 * (a ^ 2 + b ^ 2)) ≤ circleStreamingMoment a b ∧
      circleStreamingMoment a b ≤ 1 / (2 * a ^ 2) := by
  have hc : circleMean (fun θ => Real.cos θ ^ 2) = 1 / 2 := by
    simpa using AngularHarmonics.circleMean_quadraticCosine 0 0 1
  let f := fun θ : ℝ => Real.cos θ ^ 2 / (a ^ 2 + b ^ 2 * Real.cos θ ^ 2)
  have hc₂ : Continuous (fun θ : ℝ => Real.cos θ ^ 2) := Real.continuous_cos.pow 2
  have hd : Continuous (fun θ : ℝ => a ^ 2 + b ^ 2 * Real.cos θ ^ 2) :=
    continuous_const.add (continuous_const.mul hc₂)
  have hf : Continuous f := hc₂.div hd (fun θ => (shellDen_pos a b θ ha).ne')
  have hs (θ : ℝ) : Real.cos θ ^ 2 ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
  change _ ≤ circleMean f ∧ circleMean f ≤ _
  have h₁ := circleMean_mono' (f := fun θ => (1 / (a ^ 2 + b ^ 2)) * Real.cos θ ^ 2)
    (g := f) (by fun_prop) hf (fun θ => by
      dsimp [f]
      rw [one_div, mul_comm, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (shellDen_pos a b θ ha) (by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr (hs θ))]))
  have h₂ := circleMean_mono' (f := f)
    (g := fun θ => (1 / a ^ 2) * Real.cos θ ^ 2) hf (by fun_prop) (fun θ => by
      dsimp [f]
      rw [one_div, mul_comm (a ^ 2)⁻¹, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (sq_nonneg _)
        (sq_pos_of_pos ha) (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))))
  rw [circleMean_mul', hc] at h₁ h₂
  have ha₂ := (sq_pos_of_pos ha).ne'
  have hab₂ : a ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos ha) (sq_nonneg b)).ne'
  constructor
  · convert h₁ using 1 <;> field_simp [hab₂] <;> ring
  · convert h₂ using 1 <;> field_simp [ha₂] <;> ring

/-- Density channel of the uniformly scattering shell driven by a constant unit source
in the real component. The numerator, not just the denominator, is part of the response. -/
def uniformCircleDensityResponse (r s b : ℝ) : ℝ :=
  (1 - b ^ 2 * circleStreamingMoment (s + r) b) /
    (s + r * b ^ 2 * circleStreamingMoment (s + r) b)

/-- Solve the full angular Fourier–Laplace equation at positive Laplace rate.
The real density mean is identified explicitly. No density/current moment
closure is imposed. The signs correspond to streaming `+i b cos θ`. -/
theorem uniformCircleDensityResponse_realization (r s b : ℝ) (hr : 0 < r) (hs : 0 < s) :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      Function.Periodic f (2 * Real.pi) ∧ Function.Periodic g (2 * Real.pi) ∧
      circleMean f = uniformCircleDensityResponse r s b ∧ circleMean g = 0 ∧
      (∀ θ, s * f θ - b * Real.cos θ * g θ - circleCollision (fun _ => r) f θ = 1) ∧
      (∀ θ, s * g θ + b * Real.cos θ * f θ - circleCollision (fun _ => r) g θ = 0) := by
  let a := s + r
  let K := circleStreamingMoment a b
  let M := uniformCircleDensityResponse r s b
  have ha : 0 < a := add_pos hs hr
  have hK : 0 ≤ K := le_trans (by positivity) (circleStreamingMoment_bounds a b ha).1
  have hden : s + r * b ^ 2 * K ≠ 0 :=
    (add_pos_of_pos_of_nonneg hs (mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) hK)).ne'
  have hM : M * (s + r * b ^ 2 * K) = 1 - b ^ 2 * K :=
    (div_mul_cancel₀ _ hden)
  let d := fun θ : ℝ => a ^ 2 + b ^ 2 * Real.cos θ ^ 2
  let f := fun θ => (1 + r * M) * (a / d θ)
  let g := fun θ => (1 + r * M) * (-b * Real.cos θ / d θ)
  have hd : ∀ θ, d θ ≠ 0 := fun θ => (shellDen_pos a b θ ha).ne'
  have df : Continuous d := by dsimp [d]; fun_prop
  have hf : Continuous f := continuous_const.mul (continuous_const.div df hd)
  have hg : Continuous g := continuous_const.mul ((by fun_prop : Continuous
    (fun θ => -b * Real.cos θ)).div df hd)
  have pf : Function.Periodic f (2 * Real.pi) := fun θ => by
    simp [f, d, Real.cos_add_two_pi]
  have pg : Function.Periodic g (2 * Real.pi) := fun θ => by
    simp [g, d, Real.cos_add_two_pi]
  have mf : circleMean f = M := by
    rw [show f = (fun θ => ((1 + r * M) / a) *
        (1 * (1 : ℝ) + (-b ^ 2) * (Real.cos θ ^ 2 / d θ))) by
      funext θ
      dsimp [f, d]
      field_simp [hd θ, ha.ne']
      ring]
    rw [circleMean_mul', AngularHarmonics.circleMean_linearCombination 1 (-b ^ 2)
      (f := fun _ => (1 : ℝ)) (g := fun θ => Real.cos θ ^ 2 / d θ)
      (continuous_const.intervalIntegrable _ _)
      ((Continuous.div (by fun_prop) df hd).intervalIntegrable _ _)]
    change (1 + r * M) / a * (1 * circleMean (fun _ => (1 : ℝ)) + (-b ^ 2) * K) = M
    rw [circleMean_const']
    field_simp [ha.ne']
    dsimp [a]
    linear_combination -hM
  have mg : circleMean g = 0 := by
    have htrans : circleMean (fun θ => g (θ + Real.pi)) = circleMean g := by
      unfold circleMean
      rw [intervalIntegral.integral_comp_add_right]
      congr 1
      rw [zero_add, add_comm (2 * Real.pi) Real.pi]
      simpa only [zero_add] using pg.intervalIntegral_add_eq Real.pi 0
    have hneg (θ : ℝ) : g (θ + Real.pi) = (-1) * g θ := by
      simp only [g, d, Real.cos_add_pi, neg_sq]
      ring
    simp_rw [hneg] at htrans
    rw [circleMean_mul'] at htrans
    linarith
  refine ⟨f, g, hf, hg, pf, pg, mf, mg, ?_, ?_⟩
  · intro θ
    rw [circleCollision_uniform r f hf pf, mf]
    dsimp [f, g, d]
    have hd' := hd θ
    dsimp [d] at hd'
    field_simp [hd']
    dsimp [a]
    ring
  · intro θ
    rw [circleCollision_uniform r g hg pg, mg]
    dsimp [f, g, d]
    have hd' := hd θ
    dsimp [d] at hd'
    field_simp [hd']
    dsimp [a]
    ring

/-- At the parabolic scale `s = ε² z, b = ε qv` the normalized
density response tends to `1/(z + Dq²)`, with `D = v²/(2r)`.
This is a positive-real Laplace statement and makes no claim about a real-frequency pole. -/
theorem tendsto_uniformCircleDensityResponse_diffusive
    (r z q v : ℝ) (hr : 0 < r) (hz : 0 < z) :
    Tendsto (fun ε : ℝ => ε ^ 2 * uniformCircleDensityResponse r (ε ^ 2 * z) (ε * (q * v)))
      (𝓝[>] 0) (𝓝 (1 / (z + (v ^ 2 / (2 * r)) * q ^ 2))) := by
  let A := fun ε : ℝ => circleStreamingMoment (ε ^ 2 * z + r) (ε * (q * v))
  let x : ℝ → ℝ := fun ε => ε ^ 2 * z + r
  let y : ℝ → ℝ := fun ε => ε * (q * v)
  let d₁ : ℝ → ℝ := fun ε => 2 * (x ε ^ 2 + y ε ^ 2)
  let d₂ : ℝ → ℝ := fun ε => 2 * x ε ^ 2
  have hx : Continuous x := ((continuous_id.pow 2).mul continuous_const).add continuous_const
  have hy : Continuous y := continuous_id.mul continuous_const
  have hd₁ : Continuous d₁ := continuous_const.mul ((hx.pow 2).add (hy.pow 2))
  have hd₂ : Continuous d₂ := continuous_const.mul (hx.pow 2)
  have hnz : 2 * r ^ 2 ≠ 0 := by positivity
  have hd₁₀ : d₁ 0 ≠ 0 := by simpa [d₁, x, y] using hnz
  have hd₂₀ : d₂ 0 ≠ 0 := by simpa [d₂, x] using hnz
  have hlim₁ : Tendsto (fun ε : ℝ => 1 / d₁ ε) (𝓝[>] 0) (𝓝 (1 / d₁ 0)) :=
    (continuousAt_const.div hd₁.continuousAt hd₁₀).continuousWithinAt
  have hlim₂ : Tendsto (fun ε : ℝ => 1 / d₂ ε) (𝓝[>] 0) (𝓝 (1 / d₂ 0)) :=
    (continuousAt_const.div hd₂.continuousAt hd₂₀).continuousWithinAt
  have h₁ : Tendsto (fun ε : ℝ => 1 / (2 * ((ε ^ 2 * z + r) ^ 2 + (ε * (q * v)) ^ 2)))
      (𝓝[>] 0) (𝓝 (1 / (2 * r ^ 2))) := by
    simpa [d₁, x, y] using hlim₁
  have h₂ : Tendsto (fun ε : ℝ => 1 / (2 * (ε ^ 2 * z + r) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / (2 * r ^ 2))) := by
    simpa [d₂, x] using hlim₂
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
    z + v ^ 2 / (2 * r) * q ^ 2 by field_simp [hr.ne'] <;> ring] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with ε hε
  have he : ε ≠ 0 := (Set.mem_Ioi.mp hε).ne'
  unfold uniformCircleDensityResponse
  change (1 - (ε * (q * v)) ^ 2 * A ε) / (z + r * (q * v) ^ 2 * A ε) =
    ε ^ 2 * ((1 - (ε * (q * v)) ^ 2 * A ε) /
      (ε ^ 2 * z + r * (ε * (q * v)) ^ 2 * A ε))
  rw [show ε ^ 2 * z + r * (ε * (q * v)) ^ 2 * A ε =
    ε ^ 2 * (z + r * (q * v) ^ 2 * A ε) by ring, mul_div_assoc]
  have hK : 0 ≤ A ε := le_trans (by positivity)
    (circleStreamingMoment_bounds _ _ (add_pos_of_nonneg_of_pos (by positivity) hr)).1
  have hdε : 0 < z + r * (q * v) ^ 2 * A ε :=
    add_pos_of_pos_of_nonneg hz (mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) hK)
  field_simp [he, hdε.ne'] <;> ring

end
end QuantumTheory.Transport
