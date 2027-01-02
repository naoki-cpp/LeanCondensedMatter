import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Finite part of a simple fraction

For fixed complex scalars `a` and `d`, the finite part is the constant Laurent
coefficient of `a / (d + w)` at `w = 0`. Off resonance it is the ordinary quotient.
At resonance the constant coefficient vanishes even when the function has a pole.
The definition records this prescription explicitly and only divides when `d ≠ 0`.
-/

namespace Complex

noncomputable section

/-- Constant Laurent coefficient of `a / (d + w)` at the origin. -/
def simplePoleFinitePart (a d : ℂ) : ℂ := if d = 0 then 0 else a / d

theorem simplePoleFinitePart_eq_div (a d : ℂ) (hd : d ≠ 0) :
    simplePoleFinitePart a d = a / d := ite_eq_right hd

@[simp] theorem simplePoleFinitePart_at_zero (a : ℂ) : simplePoleFinitePart a 0 = 0 := by
  have h (d : ℂ) (hd : d = 0) : simplePoleFinitePart a d = 0 := ite_eq_left hd
  exact h 0 rfl

@[simp] theorem simplePoleFinitePart_zero (d : ℂ) : simplePoleFinitePart 0 d = 0 := by
  by_cases hd : d = 0
  · rw [hd, simplePoleFinitePart_at_zero]
  · rw [simplePoleFinitePart_eq_div _ _ hd, zero_div]

@[simp] theorem simplePoleFinitePart_neg_neg (a d : ℂ) :
    simplePoleFinitePart (-a) (-d) = simplePoleFinitePart a d := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [simplePoleFinitePart_eq_div _ _ (neg_ne_zero.mpr hd),
      simplePoleFinitePart_eq_div _ _ hd, neg_div_neg_eq]

end

end Complex
