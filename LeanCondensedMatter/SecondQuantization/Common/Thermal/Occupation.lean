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

/-- The KMS factor hits the exchange sign only for a boson at zero scaled shift.
This is a scalar criterion, not a criterion for convergence of the Gibbs trace. -/
theorem FieldLabel.kmsFactor_ne_zetaInt_iff {Mode : Type*} (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (C : FieldLabel Mode) :
    C.kmsFactor ε β ≠ (s.zetaInt : ℂ) ↔ (s = .boson → β * C.energyShift ε ≠ 0) := by
  have hq : C.kmsFactor ε β = Complex.exp ((-(β * C.energyShift ε) : ℝ) : ℂ) := by
    cases C <;> simp [FieldLabel.kmsFactor]
  rw [hq]
  cases s with
  | fermion =>
    simp only [Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, reduceCtorEq,
      false_implies, iff_true]
    apply sub_ne_zero.mp
    simpa only [sub_neg_eq_add, add_comm] using
      Complex.one_add_exp_ofReal_ne_zero (-(β * C.energyShift ε))
  | boson =>
    simp only [Statistics.zetaInt_boson, Int.cast_one, eq_self, true_implies]
    refine not_congr ⟨fun h => ?_, fun h => by rw [h]; simp⟩
    simpa using Complex.re_eq_re_of_cexp_eq_cexp (h.trans Complex.exp_zero.symm)

/-- The common KMS ratio gives the same occupation kernel in either statistics.
The denominator condition excludes the singular Bose factor. -/
theorem kmsRatio_mul_exchangeValue_eq_freeThermalPairValue
    {Mode : Type*} [DecidableEq Mode] (s : Statistics) (ε : Mode → ℝ)
    (β : ℝ) (hpos : s = .boson → ∀ i, 0 < β * ε i) (C D : FieldLabel Mode) :
    (C.kmsFactor ε β / (C.kmsFactor ε β - (s.zetaInt : ℂ))) *
      FieldLabel.exchangeValue s C D = freeThermalPairValue s ε β C D := by
  have hden (i : Mode) : Complex.exp ((β : ℂ) * (ε i : ℂ)) -
      (s.zetaInt : ℂ) ≠ 0 := by
    exact sub_ne_zero.mpr ((FieldLabel.kmsFactor_ne_zetaInt_iff s ε β (.annihilation i)).mpr
      fun h => by simpa using (hpos h i).ne')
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
          ite_true, mul_one, thermalOccupation, Complex.ofReal_inv,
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
        simp only [FieldLabel.kmsFactor, FieldLabel.exchangeValue, freeThermalPairValue,
          ite_true, thermalOccupation, Complex.ofReal_inv, Complex.ofReal_sub,
          Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_intCast]
        rw [neg_mul, Complex.exp_neg]
        change q⁻¹ / (q⁻¹ - (s.zetaInt : ℂ)) * _ =
          (q - (s.zetaInt : ℂ))⁻¹
        rw [← mul_div_mul_right _ _ hq, sub_mul, inv_mul_cancel₀ hq, one_div]
        cases s with
        | boson => simp only [Statistics.zetaInt_boson, Int.cast_one, one_mul, mul_neg,
            mul_one, ← inv_neg, neg_sub]
        | fermion => simp [add_comm]
      · simp [FieldLabel.exchangeValue, freeThermalPairValue, hij]

end
end SecondQuantization.Common
