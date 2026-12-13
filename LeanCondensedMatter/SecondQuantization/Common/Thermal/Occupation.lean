import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import Mathlib.Analysis.SpecialFunctions.Complex.Log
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

/-- The common KMS ratio gives the same occupation kernel in either statistics.
The denominator condition excludes the singular Bose factor. -/
theorem kmsRatio_mul_exchangeValue_eq_freeThermalPairValue
    {Mode : Type*} [DecidableEq Mode] (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (hpos : s = .boson → ∀ i, 0 < β * ε i) (C D : FieldLabel Mode) :
    (C.kmsFactor ε β / (C.kmsFactor ε β - (s.zetaInt : ℂ))) *
      FieldLabel.exchangeValue s C D = freeThermalPairValue s ε β C D := by
  have hden (i : Mode) : Complex.exp ((β : ℂ) * (ε i : ℂ)) -
      (s.zetaInt : ℂ) ≠ 0 := by
    cases s with
    | fermion =>
      simpa [Complex.ofReal_mul, add_comm] using
        Complex.one_add_exp_ofReal_ne_zero (β * ε i)
    | boson =>
      simp only [Statistics.zetaInt_boson, Int.cast_one]
      apply sub_ne_zero.mpr
      intro heq
      have hre := Complex.re_eq_re_of_cexp_eq_cexp (heq.trans Complex.exp_zero.symm)
      exact (ne_of_gt (hpos rfl i)) (by simpa using hre)
  cases C with
  | annihilation i =>
    cases D with
    | annihilation j => simp [FieldLabel.exchangeValue, freeThermalPairValue]
    | creation j =>
      by_cases hij : i = j
      · subst j
        let q := Complex.exp ((β : ℂ) * (ε i : ℂ))
        have hd : q - (s.zetaInt : ℂ) ≠ 0 := hden i
        simp only [FieldLabel.kmsFactor, FieldLabel.exchangeValue, freeThermalPairValue,
          ite_true, mul_one, thermalOccupation_eq_inv_sub, Complex.ofReal_inv,
          Complex.ofReal_sub, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
        change q / (q - (s.zetaInt : ℂ)) =
          1 + (s.zetaInt : ℂ) * (q - (s.zetaInt : ℂ))⁻¹
        symm
        apply (eq_div_iff hd).2
        rw [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hd, mul_one]
        ring
      · simp [FieldLabel.exchangeValue, freeThermalPairValue, hij]
  | creation i =>
    cases D with
    | creation j => simp [FieldLabel.exchangeValue, freeThermalPairValue]
    | annihilation j =>
      by_cases hij : i = j
      · subst j
        let q := Complex.exp ((β : ℂ) * (ε i : ℂ))
        have hq : q ≠ 0 := Complex.exp_ne_zero _
        have hd : q - (s.zetaInt : ℂ) ≠ 0 := hden i
        have he : q⁻¹ - (s.zetaInt : ℂ) =
            -(s.zetaInt : ℂ) * (q - (s.zetaInt : ℂ)) / q := by
          apply (eq_div_iff hq).2
          rw [sub_mul, inv_mul_cancel₀ hq]
          cases s <;> simp <;> ring
        simp only [FieldLabel.kmsFactor, FieldLabel.exchangeValue, freeThermalPairValue,
          ite_true, thermalOccupation_eq_inv_sub, Complex.ofReal_inv, Complex.ofReal_sub,
          Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
        rw [show -(β : ℂ) * (ε i : ℂ) = -((β : ℂ) * (ε i : ℂ)) by ring,
          Complex.exp_neg]
        change q⁻¹ / (q⁻¹ - (s.zetaInt : ℂ)) *
          (match s with | .boson => (-1 : ℂ) | .fermion => 1) =
            (q - (s.zetaInt : ℂ))⁻¹
        rw [he, div_div_eq_mul_div, inv_mul_cancel₀ hq, one_div]
        cases s <;> simp [mul_inv_rev]
      · simp [FieldLabel.exchangeValue, freeThermalPairValue, hij]

end
end SecondQuantization.Common
