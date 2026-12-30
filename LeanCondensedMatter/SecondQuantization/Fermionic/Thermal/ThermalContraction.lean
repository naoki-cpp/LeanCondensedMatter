import LeanCondensedMatter.SecondQuantization.Common.Algebra.LadderExchange
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.GibbsExpectation.Recursion
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Free-Gibbs contractions of time-labelled fermionic operators

This module owns bare and time-labelled free-fermion grand-canonical contractions.
Physical evolution uses ε; thermal occupation weights use ε - μ. Diagrammatic clients that
retain zero chemical potential specialize μ = 0 explicitly.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The finite Gibbs contraction of any two bare ladder operators follows directly from
the statistics-independent CAR/KMS identity. For the ordered product `cⱼ† cᵢ` this is
Schönhammer, arXiv:1707.05111, Eqs. (25)–(28), with the fermionic plus denominator. -/
theorem grandCanonicalFiniteGibbsExpectation_pair
    (ε : Mode → ℝ) (β μ : ℝ) (C D : Common.LadderLabel Mode) :
    Common.finiteGibbsExpectation
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((C.ladderOperator create annihilate).comp (D.ladderOperator create annihilate)) =
      Common.freeThermalPairValue .fermion (fun i => ε i - μ) β C D := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  have hk : C.kmsFactor ξ β - (Statistics.fermion.zetaInt : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    rw [LadderLabel.kmsFactor_ne_zetaInt_iff]
    simp
  have hd : (1 : ℂ) - (Statistics.fermion.zetaInt : ℂ) *
      Complex.exp ((C.energyShift ξ * β : ℝ) : ℂ) ≠ 0 := by
    simpa [Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero (C.energyShift ξ * β)
  rw [show Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ = fermionEnergy ξ from
    funext (Common.grandCanonicalEnergy_eq_shifted ε μ),
    ← Common.kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .fermion ξ β C D
      (sub_ne_zero.mp hk)]
  refine (Common.finiteGibbsExpectation_comp_eq_div_of_qCommutator (fermionEnergy ξ) β
    (C.energyShift ξ) (Statistics.fermion.zetaInt : ℂ) (LadderLabel.exchangeValue .fermion C D)
    (C.ladderOperator create annihilate) (D.ladderOperator create annihilate) ?_
    (exchangeAlgebra.qCommutator_ladderOperator C D) hd).trans ?_
  · rw [mul_comm (C.energyShift ξ)]
    exact evolvedLadderOperator_eq_smul ξ ⟨-β, C⟩
  · have hprod : C.kmsFactor ξ β * Complex.exp ((C.energyShift ξ * β : ℝ) : ℂ) = 1 := by
      rw [LadderLabel.kmsFactor, mul_comm β, Complex.ofReal_neg, Complex.exp_neg,
        inv_mul_cancel₀ (Complex.exp_ne_zero _)]
    rw [div_mul_eq_mul_div, div_eq_div_iff hd hk]
    rw [mul_right_comm (C.kmsFactor ξ β), mul_sub (C.kmsFactor ξ β), mul_one,
      mul_left_comm (C.kmsFactor ξ β) (Statistics.fermion.zetaInt : ℂ), hprod, mul_one,
      mul_comm (LadderLabel.exchangeValue .fermion C D)]

/-- Grand-canonical two-point contraction with imaginary-time operators evolved by H and Gibbs weights
at ε - μ. -/
noncomputable def grandCanonicalContraction
    (ε : Mode → ℝ) (β μ : ℝ) (A B : ℝ × Common.LadderLabel Mode) : ℂ :=
  Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
    ((evolvedLadderOperator ε A).comp (evolvedLadderOperator ε B))

/-- Physical imaginary-time evolution multiplies the oriented thermal pair value by the two
operator phases; only the occupation kernel uses the shifted dispersion. -/
theorem grandCanonicalContraction_eq_freeThermalPairValue
    (ε : Mode → ℝ) (β μ : ℝ) (A B : ℝ × Common.LadderLabel Mode) :
    grandCanonicalContraction ε β μ A B =
      Complex.exp (((A.1 * Common.LadderLabel.energyShift ε A.2 : ℝ) : ℂ)) *
        Complex.exp (((B.1 * Common.LadderLabel.energyShift ε B.2 : ℝ) : ℂ)) *
          Common.freeThermalPairValue .fermion (fun i => ε i - μ) β A.2 B.2 := by
  simp only [grandCanonicalContraction]
  rw [evolvedLadderOperator_eq_smul, evolvedLadderOperator_eq_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    map_smul, smul_eq_mul]
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
      fermionEnergy (fun i => ε i - μ) := funext (Common.grandCanonicalEnergy_eq_shifted ε μ)
  rw [← hE, grandCanonicalFiniteGibbsExpectation_pair]

/-- Pairing evaluation is continuous for fixed ladder labels and continuously varying times.
This applies to arbitrary finite families of timed operators, not just quartic vertices. -/
theorem continuous_grandCanonicalPairingEvaluation
    {X α : Type*} [TopologicalSpace X] [Fintype α] [LinearOrder α]
    (ε : Mode → ℝ) (β μ : ℝ) (pairing : PairingOn α) (weight : ℂ)
    (label : α → Common.LadderLabel Mode) (time : α → X → ℝ)
    (htime : ∀ p, Continuous (time p)) :
    Continuous (fun x : X => pairing.evaluation weight
      (fun a b => grandCanonicalContraction ε β μ
        ⟨time a x, label a⟩ ⟨time b x, label b⟩)) := by
  have hphase (p : α) : Continuous (fun x : X =>
      Complex.exp (((time p x * Common.LadderLabel.energyShift ε (label p) : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp ((htime p).mul continuous_const))
  simp only [PairingOn.evaluation]
  exact continuous_const.mul (continuous_finsetProd _ fun pr _ => by
    simp only [grandCanonicalContraction_eq_freeThermalPairValue]
    exact ((hphase pr.1).mul (hphase pr.2)).mul (continuous_const
      (y := Common.freeThermalPairValue .fermion (fun i => ε i - μ) β (label pr.1) (label pr.2))))

/-- Grand-canonical free-fermion Wick expansion on an arbitrary finite ordered
position type of even cardinality. The physical evolution uses `ε`, while
the Gibbs weight and KMS rotation use `ε - μ`. -/
theorem grandCanonicalGibbsExpectation_prod_evolvedLadderOperator_eq_sum_pairingOn
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (e : Fin (2 * n) ≃o α)
    (fields : α → ℝ × Common.LadderLabel Mode) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (List.prod (List.ofFn (fun p => evolvedLadderOperator ε (fields (e.toEquiv p))))) =
      ∑ pairing : PairingOn α,
        pairing.evaluation (pairing.weight Common.Statistics.fermion)
          (fun a b => grandCanonicalContraction ε β μ (fields a) (fields b)) := by
  let data := Common.BlochDeDominicis.finiteGibbsExpectationRecursion
    Common.Statistics.fermion (fermionEnergy (fun i => ε i - μ)) β
  have h : data.admissible n (fun p => evolvedLadderOperator ε (fields (e.toEquiv p))) := by
    intro p _
    refine ⟨Common.LadderLabel.energyShift (fun i => ε i - μ) (fields (e.toEquiv p)).2,
      heisenbergEvolve_evolvedLadderOperator ε (fun i => ε i - μ) β (fields (e.toEquiv p)), ?_,
      fun j _ => ⟨_, qCommutator_evolvedLadderOperator ε (fields (e.toEquiv p)) (fields (e.toEquiv j))⟩⟩
    simpa [Common.Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero
        (Common.LadderLabel.energyShift (fun i => ε i - μ) (fields (e.toEquiv p)).2 * β)
  exact data.bloch_de_dominicis_orderIso e (fun p => evolvedLadderOperator ε (fields p)) h

end Fermionic
end SecondQuantization
