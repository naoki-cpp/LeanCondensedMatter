import LeanCondensedMatter.Analysis.Fourier.AngularHarmonics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Normalized full-circle means of cosine polynomials -/

namespace AngularHarmonics

noncomputable section

open MeasureTheory
open scoped Interval

/-- Normalized mean over one full circle. -/
def circleMean (f : ℝ → ℝ) : ℝ :=
  (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) / (2 * Real.pi)

/-- The normalized quadratic cosine moment. -/
theorem circleMean_quadraticCosine (a b c : ℝ) :
    circleMean (fun θ => a + b * Real.cos θ + c * Real.cos θ ^ 2) = a + c / 2 := by
  unfold circleMean
  rw [integral_quadratic_cos_zero_two_pi]
  field_simp [ne_of_gt Real.pi_pos] <;> ring

/-- The first cosine harmonic has zero mean. -/
theorem circleMean_affineCosine (a b : ℝ) :
    circleMean (fun θ => a + b * Real.cos θ) = a := by
  simpa only [zero_mul, add_zero, zero_div] using circleMean_quadraticCosine a b 0

/-- The normalized mean of a product of two affine cosine harmonics. -/
theorem circleMean_mul_affineCosine (a b c d : ℝ) :
    circleMean (fun θ => (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      a * c + b * d / 2 := by
  have h : (fun θ => (a + b * Real.cos θ) * (c + d * Real.cos θ)) =
      fun θ => a * c + (a * d + b * c) * Real.cos θ + b * d * Real.cos θ ^ 2 := by
    funext θ
    ring
  rw [h, circleMean_quadraticCosine]

end

end AngularHarmonics
