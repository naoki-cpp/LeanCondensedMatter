import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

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
  (Real.exp (β * ε i) - (s.zetaInt : ℝ))⁻¹

/-- Differentiation of the common occupation away from a zero denominator. -/
theorem hasDerivAt_thermalOccupation (s : Statistics) (β ξ : ℝ)
    (h : Real.exp (β * ξ) - (s.zetaInt : ℝ) ≠ 0) :
    HasDerivAt (thermalOccupation s (fun x : ℝ => x) β)
      (-(Real.exp (β * ξ) * β) / (Real.exp (β * ξ) - (s.zetaInt : ℝ)) ^ 2) ξ := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β ξ := by
    simpa only [id, mul_one] using (hasDerivAt_id ξ).const_mul β
  have hexp := (Real.hasDerivAt_exp (β * ξ)).comp ξ hlin
  exact (hexp.sub_const (s.zetaInt : ℝ)).inv h

/-- Bare thermal pair value: the reverse ordering follows the exchange relation
and has weight `1 + ζ f`; equal-kind operators have zero contraction. -/
def freeThermalPairValue {Mode : Type*} [DecidableEq Mode]
    (s : Statistics) (ε : Mode → ℝ) (β : ℝ) :
    LadderLabel Mode → LadderLabel Mode → ℂ
  | .annihilation i, .creation j =>
      if i = j then 1 + (s.zetaInt : ℂ) * (thermalOccupation s ε β i : ℂ) else 0
  | .creation i, .annihilation j =>
      if i = j then (thermalOccupation s ε β j : ℂ) else 0
  | .annihilation _, .annihilation _ => 0
  | .creation _, .creation _ => 0

/-- Free Gibbs rotation factor `exp(-βΔ)` for a operator of signed energy shift `Δ`.
The dispersion is the one used by the Gibbs generator (e.g. `ε - μ`), independent of
which Hamiltonian generates the operator's physical time evolution. -/
def LadderLabel.kmsFactor {Mode : Type*} (ε : Mode → ℝ) (β : ℝ) (C : LadderLabel Mode) : ℂ :=
  Complex.exp ((-(β * C.energyShift ε) : ℝ) : ℂ)

/-- The KMS factor hits the exchange sign only for a boson at zero scaled shift.
This is a scalar criterion, not a criterion for convergence of the Gibbs trace. -/
theorem LadderLabel.kmsFactor_ne_zetaInt_iff {Mode : Type*} (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (C : LadderLabel Mode) :
    C.kmsFactor ε β ≠ (s.zetaInt : ℂ) ↔ (s = .boson → β * C.energyShift ε ≠ 0) := by
  rw [LadderLabel.kmsFactor, ← Complex.ofReal_exp, ← Complex.ofReal_intCast, ne_eq,
    Complex.ofReal_inj]
  cases s
  · simp [Real.exp_eq_one_iff]
  · simp only [Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, reduceCtorEq,
      false_implies, iff_true]
    exact ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans (Real.exp_pos _))

/-- Detailed balance for a free mode: the Boltzmann-weighted occupation is
the reverse-order weight `1 + ζ f`. Only bosons can hit the zero denominator.
This scalar relation does not assert Gibbs summability. -/
theorem exp_mul_thermalOccupation {Mode : Type*} (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (i : Mode) (h : s = .boson → β * ε i ≠ 0) :
    Complex.exp ((β * ε i : ℝ) : ℂ) * (thermalOccupation s ε β i : ℂ) =
      1 + (s.zetaInt : ℂ) * (thermalOccupation s ε β i : ℂ) := by
  have hne := (LadderLabel.kmsFactor_ne_zetaInt_iff s ε β (.annihilation i)).mpr
    (by simpa only [LadderLabel.energyShift, mul_neg, neg_ne_zero] using h)
  rw [← sub_eq_iff_eq_add, ← sub_mul]
  simpa [LadderLabel.kmsFactor, LadderLabel.energyShift, thermalOccupation] using
    mul_inv_cancel₀ (sub_ne_zero.mpr hne)

/-- KMS exchange gives the free pair kernel when the rotated operator's denominator
is nonzero. This algebraic identity does not require a normalizable Gibbs state. -/
theorem kmsRatio_mul_exchangeValue_eq_freeThermalPairValue
    {Mode : Type*} [DecidableEq Mode] (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (C D : LadderLabel Mode) (hne : C.kmsFactor ε β ≠ (s.zetaInt : ℂ)) :
    (C.kmsFactor ε β / (C.kmsFactor ε β - (s.zetaInt : ℂ))) *
      LadderLabel.exchangeValue s C D = freeThermalPairValue s ε β C D := by
  cases C <;> cases D <;> simp only [LadderLabel.exchangeValue, freeThermalPairValue, mul_zero]
  all_goals
    split
    case isFalse => exact mul_zero _
    subst_vars
  · rename_i i
    have h := (LadderLabel.kmsFactor_ne_zetaInt_iff s ε β (.annihilation i)).mp hne
    simpa [LadderLabel.kmsFactor, LadderLabel.energyShift, div_eq_mul_inv, thermalOccupation] using
      exp_mul_thermalOccupation s ε β i (by simpa [LadderLabel.energyShift] using h)
  · rename_i i
    simp only [LadderLabel.kmsFactor, LadderLabel.energyShift, mul_neg,
      Complex.ofReal_neg, thermalOccupation, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
    have hq := Complex.exp_ne_zero ((β : ℂ) * (ε i : ℂ))
    rw [Complex.exp_neg, ← mul_div_mul_right _ _ hq, sub_mul, inv_mul_cancel₀ hq,
      one_div]
    have hζ : (s.zetaInt : ℂ) * s.zetaInt = 1 := by exact_mod_cast s.zeta_sq
    rw [← mul_neg, ← inv_inv (-(s.zetaInt : ℂ)), ← mul_inv, inv_neg, inv_eq_of_mul_eq_one_right hζ,
      mul_neg, sub_mul, one_mul, mul_right_comm _ _ (s.zetaInt : ℂ), hζ, one_mul, neg_sub]

end
end SecondQuantization.Common
