import LeanCondensedMatter.Math.Analysis.InfiniteSum.FinsuppTrace
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.FreeKMSRotation
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OperatorPeel
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Tactic.Module
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Free-boson indexed peel and first-pair thermal reduction

This module proves the finite position-indexed bosonic peel formulas in the free-Gibbs domain,
then combines the bosonic CCR peel with the free-Gibbs KMS rotation.  Since the bosonic
exchange sign is `+1`, the wrapped term is solved with denominator `kmsFactor - 1`.  Under the
standard positivity hypothesis this denominator is nonzero for both annihilation and creation
fields. A single rotation needs only the wrapped product and the terms of the peel in the
Gibbs domain, not summability of every field word. The scalar step needs only `q ≠ 1`.

The resulting scalar multiplying a bare CCR contraction is identified directly with the
closed-form normalized two-field kernel `freeThermalPairValue`.

Compare Schönhammer, arXiv:1707.05111, Eqs. (25)–(28), lower sign. For annihilation,
Eq. (27) gives the wrapped order ⟨A aᵢ⟩ with denominator q − 1, q = exp(β(εᵢ − μ)).
Here the head stays first: ⟨aᵢ A⟩ = q ⟨A aᵢ⟩, hence the numerator q.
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

/-- Expectation of the bosonic CCR peel as a finite sum over the removed tail position. -/
theorem grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum
    (ε : Mode → ℝ) (β μ : ℝ)
    (C₁ : FreeThermalField Mode) (l : List (FreeThermalField Mode))
    (herase : ∀ j : Fin l.length, orderedProduct (l.eraseIdx j) ∈ grandCanonicalGibbsDomain ε β μ) :
    grandCanonicalGibbsExpectation ε β μ (C₁.operatorPeelSum l) =
      ∑ j : Fin l.length,
        FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) *
          grandCanonicalGibbsExpectation ε β μ (orderedProduct (l.eraseIdx j)) := by
  simp only [operatorPeelSum, ScalarExchange.peelSum, one_pow, one_mul]
  erw [grandCanonicalGibbsExpectation_sum_of_summable ε β μ
    (fun j : Fin l.length =>
      FieldLabel.exchangeValue .boson C₁ (l[(j : ℕ)]'j.isLt) • orderedProduct (l.eraseIdx j))
    (fun j => (grandCanonicalGibbsDomain ε β μ).smul_mem _ (herase j))]
  simp only [grandCanonicalGibbsExpectation, LinearMap.comp_smul,
    Finsupp.tsumTrace_smul, mul_div_assoc]

/-- Bosonic CCR exchange plus KMS rotation solves the wrapped term with factor `q / (q - 1)`. -/
theorem grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_operatorPeelSum
    (ε : Mode → ℝ) (β μ : ℝ) (C : FreeThermalField Mode) (l : List (FreeThermalField Mode))
    (hne : C.kmsFactor (fun i => ε i - μ) β ≠ 1)
    (hrotate : orderedProduct (l ++ [C]) ∈ grandCanonicalGibbsDomain ε β μ)
    (herase : ∀ j : Fin l.length, orderedProduct (l.eraseIdx j) ∈ grandCanonicalGibbsDomain ε β μ) :
    grandCanonicalGibbsExpectation ε β μ (orderedProduct (C :: l)) =
      (C.kmsFactor (fun i => ε i - μ) β / (C.kmsFactor (fun i => ε i - μ) β - 1)) *
        grandCanonicalGibbsExpectation ε β μ (C.operatorPeelSum l) := by
  set E : ℂ := grandCanonicalGibbsExpectation ε β μ (orderedProduct (C :: l))
  set P : ℂ := grandCanonicalGibbsExpectation ε β μ (C.operatorPeelSum l)
  set R : ℂ := grandCanonicalGibbsExpectation ε β μ ((orderedProduct l).comp C.operator)
  have hRmem : (orderedProduct l).comp C.operator ∈ grandCanonicalGibbsDomain ε β μ := by
    simpa [orderedProduct, List.map_append, List.prod_append, Module.End.mul_eq_comp]
      using hrotate
  have hPmem : C.operatorPeelSum l ∈ grandCanonicalGibbsDomain ε β μ := by
    simp only [operatorPeelSum, ScalarExchange.peelSum, one_pow, one_mul]
    exact Submodule.sum_mem _ fun j _ =>
      (grandCanonicalGibbsDomain ε β μ).smul_mem _ (herase j)
  have hpeel : E = P + R := by
    have htrace := Finsupp.tsumTrace_add hPmem hRmem
    simp only [Module.End.mul_eq_comp] at htrace
    dsimp [E, P, R, grandCanonicalGibbsExpectation]
    rw [orderedProduct_cons, C.operator_comp_orderedProduct_eq_operatorPeelSum,
      LinearMap.comp_add, htrace, add_div]
  have hkms : E = C.kmsFactor (fun i => ε i - μ) β * R := by
    exact C.grandCanonicalGibbsExpectation_operator_comp_rotate ε β μ (orderedProduct l)
  exact ScalarExchange.eq_ratio_mul_of_exchange_rotation
    (by simpa only [one_mul] using hpeel) hkms (sub_ne_zero.mpr hne)

end FreeThermalField

end
end Bosonic
end SecondQuantization
