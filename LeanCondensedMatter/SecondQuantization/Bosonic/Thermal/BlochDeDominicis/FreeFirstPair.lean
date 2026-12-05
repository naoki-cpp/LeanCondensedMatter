import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.FreeKMSRotation
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OperatorPeel
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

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

section IndexedPeel

variable {Mode : Type*}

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
    (C₁.exchangeValue (l[(j : ℕ)]'j.isLt))
    (hsum (l.eraseIdx j))

/-- Expectation of the bosonic CCR peel as a finite sum over the removed tail position. -/
theorem grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum
    (ε : Mode → ℝ) (β μ : ℝ)
    (hsum : ∀ fields : List (FreeThermalField Mode),
      orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (C₁ : FreeThermalField Mode) (l : List (FreeThermalField Mode)) :
    grandCanonicalGibbsExpectation ε β μ (C₁.operatorPeelSum l) =
      ∑ j : Fin l.length,
        C₁.exchangeValue (l[(j : ℕ)]'j.isLt) *
          grandCanonicalGibbsExpectation ε β μ (orderedProduct (l.eraseIdx j)) := by
  simp only [operatorPeelSum, ScalarExchange.peelSum, one_pow, one_mul]
  calc
    grandCanonicalGibbsExpectation ε β μ
        (∑ j : Fin l.length,
          C₁.exchangeValue (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j)) =
        ∑ j : Fin l.length,
          grandCanonicalGibbsExpectation ε β μ
            (C₁.exchangeValue (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j)) :=
      grandCanonicalGibbsExpectation_sum_of_summable ε β μ
        (fun j : Fin l.length =>
          C₁.exchangeValue (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j))
        (fun j =>
          (grandCanonicalGibbsDomain ε β μ).smul_mem
            (C₁.exchangeValue (l[(j : ℕ)]'j.isLt))
            (hsum (l.eraseIdx j)))
    _ = ∑ j : Fin l.length,
        C₁.exchangeValue (l[(j : ℕ)]'j.isLt) *
          grandCanonicalGibbsExpectation ε β μ (orderedProduct (l.eraseIdx j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [grandCanonicalGibbsExpectation, LinearMap.comp_smul,
        Finsupp.tsumTrace_smul, mul_div_assoc]

end FreeThermalField

end IndexedPeel

variable {Mode : Type*}

/-- File-local classical decidable equality for the concrete pair kernel. -/
local instance instDecidableEqFreeFirstPair : DecidableEq Mode := Classical.decEq Mode

namespace FreeThermalField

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
        rw [LinearMap.comp_add, Finsupp.tsumTrace_add hPmem hRmem, add_div]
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
  change E = (C.kmsFactor (fun i => ε i - μ) β /
    (C.kmsFactor (fun i => ε i - μ) β - 1)) * P
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination (C.kmsFactor (fun i => ε i - μ) β) * hpeel - hkms

/-- The KMS solution factor times the bare CCR exchange coefficient is exactly the grand-canonical
normalized two-field free thermal kernel. -/
theorem grandCanonicalKmsRatio_mul_exchangeValue_eq_freeThermalPairValue
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (C D : FreeThermalField Mode) :
    (C.kmsFactor (fun i => ε i - μ) β / (C.kmsFactor (fun i => ε i - μ) β - 1)) * C.exchangeValue D =
      freeThermalPairValue (fun i => ε i - μ) β C D := by
  have hnonunit (i : Mode) :
      Complex.exp ((-(ε i - μ) * β : ℝ) : ℂ) ≠ 1 := by
    intro heq
    have hre := Complex.re_eq_re_of_cexp_eq_cexp (heq.trans Complex.exp_zero.symm)
    have hzero : -(ε i - μ) * β = 0 := by simpa using hre
    nlinarith [hpos i]
  cases C with
  | annihilation i =>
      cases D with
      | annihilation j => simp [FreeThermalField.exchangeValue, freeThermalPairValue]
      | creation j =>
          by_cases hij : i = j
          · subst j
            simp only [FreeThermalField.kmsFactor, FreeThermalField.exchangeValue,
              freeThermalPairValue, ite_true, mul_one]
            rw [show (β : ℂ) * ((ε i - μ : ℝ) : ℂ) =
              -((-(ε i - μ) * β : ℝ) : ℂ) by push_cast; ring, Complex.exp_neg]
            let q := Complex.exp ((-(ε i - μ) * β : ℝ) : ℂ)
            change q⁻¹ / (q⁻¹ - 1) = (1 - q)⁻¹
            have hq : q ≠ 0 := Complex.exp_ne_zero _
            have hq1 : q ≠ 1 := hnonunit i
            have hqi : q⁻¹ - 1 ≠ 0 := by
              intro h
              apply hq1
              calc
                q = (q⁻¹)⁻¹ := (inv_inv q).symm
                _ = 1 := by rw [sub_eq_zero.mp h, inv_one]
            field_simp [hq, hqi, sub_ne_zero.mpr (Ne.symm hq1)]
          · simp [FreeThermalField.exchangeValue, freeThermalPairValue, hij]
  | creation i =>
      cases D with
      | creation j => simp [FreeThermalField.exchangeValue, freeThermalPairValue]
      | annihilation j =>
          by_cases hij : i = j
          · subst j
            simp only [FreeThermalField.kmsFactor, FreeThermalField.exchangeValue,
              freeThermalPairValue, ite_true]
            rw [show -(β : ℂ) * ((ε i - μ : ℝ) : ℂ) =
              ((-(ε i - μ) * β : ℝ) : ℂ) by push_cast; ring]
            let q := Complex.exp ((-(ε i - μ) * β : ℝ) : ℂ)
            change q / (q - 1) * (-1) = q * (1 - q)⁻¹
            have hq1 : q ≠ 1 := hnonunit i
            field_simp [sub_ne_zero.mpr hq1, sub_ne_zero.mpr (Ne.symm hq1)]
            ring
          · simp [FreeThermalField.exchangeValue, freeThermalPairValue, hij]

end FreeThermalField

end
end Bosonic
end SecondQuantization
