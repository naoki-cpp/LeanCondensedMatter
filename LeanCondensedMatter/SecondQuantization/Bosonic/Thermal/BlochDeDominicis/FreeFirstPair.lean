import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.FreeKMSRotation
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OperatorPeel
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Free-boson indexed peel and first-pair thermal reduction

This module proves the finite position-indexed bosonic peel formulas in the free-Gibbs domain,
then combines the bosonic CCR peel with the free-Gibbs KMS rotation.  Since the bosonic
exchange sign is `+1`, the wrapped term is solved with denominator `kmsFactor - 1`.  Under the
standard positivity hypothesis this denominator is nonzero for both annihilation and creation
fields.

The resulting scalar multiplying a bare CCR contraction is identified directly with the
closed-form normalized two-field kernel `freeThermalPairValue`.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

/-! ## Indexed bosonic peel and Gibbs expectation -/

variable {Mode : Type*}

/-- File-local classical decidable equality for the concrete pair kernel. -/
local instance instDecidableEqFreeFirstPair : DecidableEq Mode := Classical.decEq Mode

namespace FreeThermalField

/-- The whole finite CCR peel is in the convergence-aware free-Gibbs domain. -/
theorem operatorPeelSum_mem_grandCanonicalGibbsDomain
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : ∀ fields : List (FreeThermalField Mode),
      orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (C₁ : FreeThermalField Mode) (l : List (FreeThermalField Mode)) :
    C₁.operatorPeelSum l ∈ grandCanonicalGibbsDomain ε β μ := by
  simp only [operatorPeelSum, ScalarExchange.peelSum, one_pow, one_mul]
  refine Submodule.sum_mem (grandCanonicalGibbsDomain ε β μ) fun j _ => ?_
  exact (grandCanonicalGibbsDomain ε β μ).smul_mem
    (FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt))
    (hsum (l.eraseIdx j))

/-- Expectation of the bosonic CCR peel as a finite sum over the removed tail position. -/
theorem grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : ∀ fields : List (FreeThermalField Mode),
      orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (C₁ : FreeThermalField Mode) (l : List (FreeThermalField Mode)) :
    grandCanonicalGibbsExpectation ε β μ (C₁.operatorPeelSum l) =
      ∑ j : Fin l.length,
        FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) *
          grandCanonicalGibbsExpectation ε β μ (orderedProduct (l.eraseIdx j)) := by
  simp only [operatorPeelSum, ScalarExchange.peelSum, one_pow, one_mul]
  calc
    grandCanonicalGibbsExpectation ε β μ
        (∑ j : Fin l.length,
          FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j)) =
        ∑ j : Fin l.length,
          grandCanonicalGibbsExpectation ε β μ
            (FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j)) :=
      grandCanonicalGibbsExpectation_sum_of_summable ε β μ
        (fun j : Fin l.length =>
          FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j))
        (fun j =>
          (grandCanonicalGibbsDomain ε β μ).smul_mem
            (FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt))
            (hsum (l.eraseIdx j)))
    _ = ∑ j : Fin l.length,
        FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) *
          grandCanonicalGibbsExpectation ε β μ (orderedProduct (l.eraseIdx j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [grandCanonicalGibbsExpectation, LinearMap.comp_smul,
        Finsupp.tsumTrace_smul, mul_div_assoc]

/-- Bosonic CCR exchange plus KMS rotation solves the wrapped term with factor `q / (q - 1)`. -/
theorem grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_operatorPeelSum
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (hsum : ∀ fields : List (FreeThermalField Mode),
      orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (C : FreeThermalField Mode) (l : List (FreeThermalField Mode)) :
    grandCanonicalGibbsExpectation ε β μ (orderedProduct (C :: l)) =
      (C.kmsFactor (fun i => ε i - μ) β / (C.kmsFactor (fun i => ε i - μ) β - 1)) *
        grandCanonicalGibbsExpectation ε β μ (C.operatorPeelSum l) := by
  set E : ℂ := grandCanonicalGibbsExpectation ε β μ (orderedProduct (C :: l))
  set P : ℂ := grandCanonicalGibbsExpectation ε β μ (C.operatorPeelSum l)
  set R : ℂ := grandCanonicalGibbsExpectation ε β μ ((orderedProduct l).comp C.operator)
  have hRmem : (orderedProduct l).comp C.operator ∈ grandCanonicalGibbsDomain ε β μ := by
    simpa [orderedProduct, List.map_append, List.prod_append, Module.End.mul_eq_comp]
      using (hsum (l ++ [C]))
  have hPmem : C.operatorPeelSum l ∈ grandCanonicalGibbsDomain ε β μ :=
    operatorPeelSum_mem_grandCanonicalGibbsDomain ε β μ hsum C l
  have hpeel : E = P + R := by
    have hop := C.operator_comp_orderedProduct_eq_operatorPeelSum l
    calc
      E = grandCanonicalGibbsExpectation ε β μ
          (C.operatorPeelSum l + (orderedProduct l).comp C.operator) := by
        dsimp [E]
        rw [show orderedProduct (C :: l) = C.operator.comp (orderedProduct l) by rfl,
          hop]
      _ = P + R := by
        dsimp [P, R]
        unfold grandCanonicalGibbsExpectation
        have htrace := Finsupp.tsumTrace_add hPmem hRmem
        simp only [Module.End.mul_eq_comp] at htrace
        rw [LinearMap.comp_add, htrace, add_div]
  have hkms : E = C.kmsFactor (fun i => ε i - μ) β * R := by
    change grandCanonicalGibbsExpectation ε β μ (C.operator.comp (orderedProduct l)) =
      C.kmsFactor (fun i => ε i - μ) β *
        grandCanonicalGibbsExpectation ε β μ ((orderedProduct l).comp C.operator)
    exact C.grandCanonicalGibbsExpectation_operator_comp_rotate ε β μ (orderedProduct l)
  have hden : C.kmsFactor (fun i => ε i - μ) β - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    cases C with
    | annihilation i =>
        intro heq
        have hre := Complex.re_eq_re_of_cexp_eq_cexp
          (heq.trans Complex.exp_zero.symm)
        exact (ne_of_gt (hpos i)) (by simpa using hre)
    | creation i =>
        intro heq
        have hre := Complex.re_eq_re_of_cexp_eq_cexp
          (heq.trans Complex.exp_zero.symm)
        exact (neg_ne_zero.mpr (ne_of_gt (hpos i))) (by simpa using hre)
  exact ScalarExchange.eq_ratio_mul_of_exchange_rotation
    (by simpa only [one_mul] using hpeel) hkms hden

/-- The KMS solution factor times the bare CCR exchange coefficient is exactly the grand-canonical
normalized two-field free thermal kernel. -/
theorem grandCanonicalKmsRatio_mul_exchangeValue_eq_freeThermalPairValue
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (C D : FreeThermalField Mode) :
    (C.kmsFactor (fun i => ε i - μ) β / (C.kmsFactor (fun i => ε i - μ) β - 1)) * FieldLabel.exchangeValue .boson C D =
      Common.freeThermalPairValue .boson (fun i => ε i - μ) β C D := by
  have hden (i : Mode) :
      Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hre := Complex.re_eq_re_of_cexp_eq_cexp (heq.trans Complex.exp_zero.symm)
    exact (ne_of_gt (hpos i)) (by simpa using hre)
  cases C with
  | annihilation i =>
      cases D with
      | annihilation j => simp [FieldLabel.exchangeValue, Common.freeThermalPairValue]
      | creation j =>
          by_cases hij : i = j
          · subst j
            simp only [FieldLabel.kmsFactor, FieldLabel.exchangeValue, Common.freeThermalPairValue,
              Statistics.zetaInt_boson, Int.cast_one, ite_true, mul_one, one_mul,
              thermalOccupation, Complex.ofReal_inv, Complex.ofReal_sub,
              Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_one]
            let q := Complex.exp ((β : ℂ) * ((ε i : ℂ) - (μ : ℂ)))
            have hq1 : q - 1 ≠ 0 := by
              simpa only [q, Complex.ofReal_sub] using hden i
            change q / (q - 1) = 1 + (q - 1)⁻¹
            symm
            apply (eq_div_iff hq1).2
            rw [add_mul, one_mul, inv_mul_cancel₀ hq1] <;> ring
          · simp [FieldLabel.exchangeValue, Common.freeThermalPairValue, hij]
  | creation i =>
      cases D with
      | creation j => simp [FieldLabel.exchangeValue, Common.freeThermalPairValue]
      | annihilation j =>
          by_cases hij : i = j
          · subst j
            simp only [FieldLabel.kmsFactor, FieldLabel.exchangeValue, Common.freeThermalPairValue,
              ite_true, thermalOccupation, Complex.ofReal_inv, Complex.ofReal_sub,
              Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_one]
            rw [show -(β : ℂ) * ((ε i : ℂ) - (μ : ℂ)) =
              -((β : ℂ) * ((ε i : ℂ) - (μ : ℂ))) by ring, Complex.exp_neg]
            let q := Complex.exp ((β : ℂ) * ((ε i : ℂ) - (μ : ℂ)))
            change q⁻¹ / (q⁻¹ - 1) * (-1) = (q - 1)⁻¹
            have hq : q ≠ 0 := Complex.exp_ne_zero _
            have hq1 : q - 1 ≠ 0 := by
              simpa only [q, Complex.ofReal_sub] using hden i
            have hqi : q⁻¹ - 1 ≠ 0 := by
              intro h
              have heq : q = 1 := by
                calc
                  q = (q⁻¹)⁻¹ := (inv_inv q).symm
                  _ = 1 := by rw [sub_eq_zero.mp h, inv_one]
              exact hq1 (sub_eq_zero.mpr heq)
            field_simp [hq, hq1, hqi] <;> ring
          · simp [FieldLabel.exchangeValue, Common.freeThermalPairValue, hij]

end FreeThermalField

end
end Bosonic
end SecondQuantization
