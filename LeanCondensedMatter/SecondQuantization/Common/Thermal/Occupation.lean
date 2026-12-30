import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderLabel
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option linter.style.header false

/-!
# Free quantum-statistical occupations

The common scalar form of the grand-canonical mean number of a free mode is
`1 / (exp (β ξ) - ζ)`, with effective energy `ξ = ε - μ` and the existing
exchange sign. The scalar formula excludes bosonic poles. A physical
bosonic Gibbs state additionally requires summability of the Boltzmann weights.
The contraction theorems identify this factor with the thermal expectation.
-/

namespace SecondQuantization.Common

noncomputable section

/-- Only bosonic modes at zero scaled energy have a vanishing denominator. -/
theorem thermalOccupation_den_ne_zero_iff (s : Statistics) (β ξ : ℝ) :
    Real.exp (β * ξ) - (s.zetaInt : ℝ) ≠ 0 ↔ (s = .boson → β * ξ ≠ 0) := by
  rw [sub_ne_zero]
  cases s
  · simp [Real.exp_eq_one_iff]
  · simp only [Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, reduceCtorEq,
      false_implies, iff_true]
    exact ne_of_gt ((neg_lt_zero.mpr zero_lt_one).trans (Real.exp_pos _))

/-- Free mode occupation for the statistics-selected Bose or Fermi distribution. -/
def thermalOccupation {Mode : Type*} (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (i : Mode) (h : s = .boson → β * ε i ≠ 0 := by simp) : ℝ :=
  have _hne := (thermalOccupation_den_ne_zero_iff s β (ε i)).mpr h
  (Real.exp (β * ε i) - (s.zetaInt : ℝ))⁻¹

/-- Any real function agreeing with the occupation at regular energies has
the same derivative there. No value at a bosonic pole is specified. -/
theorem hasDerivAt_thermalOccupation (s : Statistics) (β ξ : ℝ)
    (h : Real.exp (β * ξ) - (s.zetaInt : ℝ) ≠ 0) (f : ℝ → ℝ)
    (hf : ∀ x, ∀ hx : s = .boson → β * x ≠ 0,
      f x = thermalOccupation s (fun t : ℝ => t) β x hx) :
    HasDerivAt f
      (-(Real.exp (β * ξ) * β) / (Real.exp (β * ξ) - (s.zetaInt : ℝ)) ^ 2) ξ := by
  have hlin : HasDerivAt (fun x : ℝ => β * x) β ξ := by
    simpa only [id, mul_one] using (hasDerivAt_id ξ).const_mul β
  have hexp : HasDerivAt (fun x => Real.exp (β * x)) (Real.exp (β * ξ) * β) ξ :=
    (Real.hasDerivAt_exp (β * ξ)).comp ξ hlin
  have hd := hexp.sub_const (s.zetaInt : ℝ)
  apply (hd.inv h).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne h] with x hx
  exact hf x ((thermalOccupation_den_ne_zero_iff s β x).mp hx)

/-- Bare thermal pair value: the reverse ordering follows the exchange relation
and has weight `1 + ζ f`; equal-kind operators have zero contraction. -/
def freeThermalPairValue {Mode : Type*} [DecidableEq Mode]
    (s : Statistics) (ε : Mode → ℝ) (β : ℝ) (C D : LadderLabel Mode)
    (h : s = .boson → β * C.energyShift ε ≠ 0 := by simp) : ℂ :=
  match C, D with
  | .annihilation i, .creation j =>
      if i = j then 1 + (s.zetaInt : ℂ) * (thermalOccupation s ε β i
        (by simpa only [LadderLabel.energyShift, mul_neg, neg_ne_zero] using h) : ℂ) else 0
  | .creation i, .annihilation j =>
      if i = j then (thermalOccupation s ε β i h : ℂ) else 0
  | .annihilation _, .annihilation _ => 0
  | .creation _, .creation _ => 0

/-- Free Gibbs rotation factor `exp(-βΔ)` for an operator of signed energy shift `Δ`.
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
    Complex.exp ((β * ε i : ℝ) : ℂ) * (thermalOccupation s ε β i h : ℂ) =
      1 + (s.zetaInt : ℂ) * (thermalOccupation s ε β i h : ℂ) := by
  have _hreal := (thermalOccupation_den_ne_zero_iff s β (ε i)).mpr h
  have hne := (LadderLabel.kmsFactor_ne_zetaInt_iff s ε β (.annihilation i)).mpr
    (by simpa only [LadderLabel.energyShift, mul_neg, neg_ne_zero] using h)
  have _hden : Complex.exp ((β : ℂ) * (ε i : ℂ)) - (s.zetaInt : ℂ) ≠ 0 := by
    simpa [LadderLabel.kmsFactor, LadderLabel.energyShift] using sub_ne_zero.mpr hne
  rw [← sub_eq_iff_eq_add, ← sub_mul]
  simpa [LadderLabel.kmsFactor, LadderLabel.energyShift, thermalOccupation] using
    mul_inv_cancel₀ (sub_ne_zero.mpr hne)

/-- KMS exchange gives the free pair kernel when the rotated operator's denominator
is nonzero. This algebraic identity does not require a normalizable Gibbs state. -/
theorem kmsRatio_mul_exchangeValue_eq_freeThermalPairValue
    {Mode : Type*} [DecidableEq Mode] (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (C D : LadderLabel Mode) (hne : C.kmsFactor ε β ≠ (s.zetaInt : ℂ)) :
    (C.kmsFactor ε β / (C.kmsFactor ε β - (s.zetaInt : ℂ))) *
      LadderLabel.exchangeValue s C D = freeThermalPairValue s ε β C D
        ((LadderLabel.kmsFactor_ne_zetaInt_iff s ε β C).mp hne) := by
  rw [div_mul_eq_mul_div, div_eq_iff (sub_ne_zero.mpr hne)]
  cases C <;> cases D <;>
    simp only [LadderLabel.exchangeValue, freeThermalPairValue, mul_zero, zero_mul]
  all_goals
    split
    case isFalse => simp only [mul_zero, zero_mul]
    subst_vars
    rename_i i
    have hi : s = .boson → β * ε i ≠ 0 := by
      rw [LadderLabel.kmsFactor_ne_zetaInt_iff] at hne
      simpa [LadderLabel.energyShift] using hne
    have h := exp_mul_thermalOccupation s ε β i hi
    have hocc := h
    rw [← sub_eq_iff_eq_add, ← sub_mul] at hocc
  · simp only [LadderLabel.kmsFactor, LadderLabel.energyShift, mul_neg, neg_neg, mul_one]
    rw [← h, mul_assoc, mul_comm (thermalOccupation s ε β i hi : ℂ), hocc, mul_one]
  · let q := (LadderLabel.creation i).kmsFactor ε β
    have hprod : q * Complex.exp ((β * ε i : ℝ) : ℂ) = 1 := by
      rw [show q = Complex.exp (-((β * ε i : ℝ) : ℂ)) by
        simp [q, LadderLabel.kmsFactor], ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hζ : (s.zetaInt : ℂ) * s.zetaInt = 1 := by exact_mod_cast s.zeta_sq
    have hscale : q * (-(s.zetaInt : ℂ)) *
        (Complex.exp ((β * ε i : ℝ) : ℂ) - (s.zetaInt : ℂ)) = q - s.zetaInt := by
      rw [mul_sub, mul_right_comm q _ (Complex.exp _), hprod, one_mul, mul_assoc,
        neg_mul, hζ, mul_neg_one, sub_neg_eq_add, add_comm, sub_eq_add_neg]
    change q * (-(s.zetaInt : ℂ)) = _ * (q - (s.zetaInt : ℂ))
    rw [← hscale, mul_comm (thermalOccupation s ε β i hi : ℂ), mul_assoc (q * _), hocc, mul_one]

end
end SecondQuantization.Common
