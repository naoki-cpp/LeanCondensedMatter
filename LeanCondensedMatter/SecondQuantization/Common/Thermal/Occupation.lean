import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Free quantum-statistical occupations

The common scalar form of the grand-canonical mean number of a free mode is
`1 / (exp (β ξ) - ζ)`, with effective energy `ξ = ε - μ` and the existing
exchange sign. The bosonic expression is physically used only in the
convergent Gibbs regime; the totalized inverse alone does not assert existence
of a Gibbs state. The concrete thermal contraction theorems identify this
factor with the physical expectation.
-/

namespace SecondQuantization.Common

noncomputable section

/-- Free mode occupation for the statistics-selected Bose or Fermi distribution. -/
def thermalOccupation {Mode : Type*} (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (i : Mode) : ℝ :=
  match s with
  | .boson => (Real.exp (β * ε i) - 1)⁻¹
  | .fermion => (Real.exp (β * ε i) + 1)⁻¹

theorem thermalOccupation_eq_inv_sub {Mode : Type*} (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (i : Mode) :
    thermalOccupation s ε β i = (Real.exp (β * ε i) - (s.zetaInt : ℝ))⁻¹ := by
  cases s <;> simp [thermalOccupation]

/-- Differentiation of the common occupation away from a zero denominator. -/
theorem hasDerivAt_thermalOccupation (s : Statistics) (β ξ : ℝ)
    (h : Real.exp (β * ξ) - (s.zetaInt : ℝ) ≠ 0) :
    HasDerivAt (thermalOccupation s (fun x : ℝ => x) β)
      (-(Real.exp (β * ξ) * β) / (Real.exp (β * ξ) - (s.zetaInt : ℝ)) ^ 2) ξ := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β ξ := by
    simpa only [id, mul_one] using (hasDerivAt_id ξ).const_mul β
  have hexp := (Real.hasDerivAt_exp (β * ξ)).comp ξ hlin
  have hd := (hexp.sub_const (s.zetaInt : ℝ)).inv h
  rw [show thermalOccupation s (fun x : ℝ => x) β =
      (fun x : ℝ => (Real.exp (β * x) - (s.zetaInt : ℝ))⁻¹) by
    funext x
    exact thermalOccupation_eq_inv_sub s (fun x : ℝ => x) β x]
  exact hd

/-- Bare thermal pair value: the reverse ordering follows the exchange relation
and has weight `1 + ζ f`; equal-kind fields have zero contraction. -/
def freeThermalPairValue {Mode : Type*} [DecidableEq Mode]
    (s : Statistics) (ε : Mode → ℝ) (β : ℝ) :
    FieldLabel Mode → FieldLabel Mode → ℂ
  | .annihilation i, .creation j =>
      if i = j then 1 + (s.zetaInt : ℂ) * (thermalOccupation s ε β i : ℂ) else 0
  | .creation i, .annihilation j =>
      if i = j then (thermalOccupation s ε β j : ℂ) else 0
  | .annihilation _, .annihilation _ => 0
  | .creation _, .creation _ => 0

end
end SecondQuantization.Common
