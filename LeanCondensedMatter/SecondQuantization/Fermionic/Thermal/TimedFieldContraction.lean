import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Thermal.GrandCanonical
import Mathlib.Tactic.FieldSimp
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.GibbsExpectation.Recursion

set_option linter.style.header false

/-!
# Free-Gibbs contractions of time-labelled fermionic fields

This module owns bare and time-labelled free-fermion grand-canonical contractions.
Physical evolution uses ε; thermal occupation weights use ε - μ. Diagrammatic clients that
retain zero chemical potential specialize μ = 0 explicitly.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The finite Gibbs contraction of any two bare ladder fields follows directly from
the statistics-independent two-point CAR/KMS identity. The exchange coefficient
also covers the vanishing same-kind and unequal-mode contractions. -/
private theorem grandCanonicalFiniteGibbsExpectation_pair_eq_ratio
    (ε : Mode → ℝ) (β μ : ℝ) (C D : Common.FieldLabel Mode) :
    Common.finiteGibbsExpectation
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((bareExternalFieldOperator C).comp (bareExternalFieldOperator D)) =
      Common.FieldLabel.exchangeValue .fermion C D /
        (1 + Complex.exp (((C.energyShift (fun i => ε i - μ) * β : ℝ) : ℂ))) := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
      fermionEnergy ξ := by
    funext n
    exact Common.grandCanonicalEnergy_eq_shifted ε μ n
  rw [hE]
  have hC :
      Common.heisenbergEvolve (fermionEnergy ξ) (-β) (bareExternalFieldOperator C) =
        Complex.exp (((C.energyShift ξ * (-β) : ℝ) : ℂ)) • bareExternalFieldOperator C := by
    simpa only [externalFieldOperator, imaginaryTimeEvolve, bareExternalFieldOperator,
      mul_comm (-β) (C.energyShift ξ)] using
      (externalFieldOperator_eq_smul_bare ξ (-β) C)
  have hcomm : ScalarExchange.qCommutator (-1 : ℂ)
      (bareExternalFieldOperator C) (bareExternalFieldOperator D) =
        Common.FieldLabel.exchangeValue .fermion C D •
          (LinearMap.id : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
    simpa only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one] using
      qCommutator_bareExternalFieldOperator C D
  have hne : (1 : ℂ) - (-1 : ℂ) *
      Complex.exp (((C.energyShift ξ * β : ℝ) : ℂ)) ≠ 0 := by
    simpa only [neg_one_mul, sub_neg_eq_add] using
      Complex.one_add_exp_ofReal_ne_zero (C.energyShift ξ * β)
  simpa only [neg_one_mul, sub_neg_eq_add, ξ, Module.End.mul_eq_comp] using
    Common.finiteGibbsExpectation_comp_eq_div_of_qCommutator
      (fermionEnergy ξ) β (C.energyShift ξ) (-1)
      (Common.FieldLabel.exchangeValue .fermion C D)
      (bareExternalFieldOperator C) (bareExternalFieldOperator D) hC
      (by simpa only [Module.End.one_eq_id] using hcomm) hne

/-- The Fermi–Dirac occupation is the normalized grand-canonical mean of the mode
number operator. The off-diagonal creation-annihilation mean vanishes. -/
theorem grandCanonicalFiniteGibbsExpectation_create_comp_annihilate
    (ε : Mode → ℝ) (β μ : ℝ) (i j : Mode) :
    Common.finiteGibbsExpectation
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((create j).comp (annihilate i)) =
      if i = j then (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) else 0 := by
  have h := grandCanonicalFiniteGibbsExpectation_pair_eq_ratio ε β μ
    (.creation j) (.annihilation i)
  by_cases hij : i = j
  · subst j
    simpa [bareExternalFieldOperator, Common.FieldLabel.exchangeValue,
      Common.thermalOccupation, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_exp, Complex.ofReal_mul, one_div, mul_comm, add_comm] using h
  · simpa [bareExternalFieldOperator, Common.FieldLabel.exchangeValue,
      hij, Ne.symm hij] using h

/-- The reverse contraction follows from the occupation mean and the CAR,
so the complementary weight is exactly one minus the Fermi–Dirac occupation. -/
theorem grandCanonicalFiniteGibbsExpectation_annihilate_comp_create
    (ε : Mode → ℝ) (β μ : ℝ) (i j : Mode) :
    Common.finiteGibbsExpectation
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((annihilate i).comp (create j)) =
      if i = j then 1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) else 0 := by
  have hcar := anticomm_annihilate_create i j
  simp only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add,
    Module.End.mul_eq_comp] at hcar
  have hmean := congrArg
    (Common.finiteGibbsExpectation
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) hcar
  have hocc := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ i j
  change (Common.finiteGibbsExpectationLinearMap
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β) _ = _ at hmean
  rw [map_add] at hmean
  change Common.finiteGibbsExpectation
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((annihilate i).comp (create j)) +
    Common.finiteGibbsExpectation
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((create j).comp (annihilate i)) = _ at hmean
  rw [hocc] at hmean
  by_cases hij : i = j
  · simp only [ite_eq_left hij, Common.finiteGibbsExpectation_id] at hmean
    rw [ite_eq_left hij]
    exact eq_sub_of_add_eq hmean
  · simp only [ite_eq_right hij, Common.finiteGibbsExpectation, map_zero, add_zero] at hmean
    simpa only [ite_eq_right hij, Common.finiteGibbsExpectation] using hmean

/-- The finite free Gibbs two-point function is the common statistics-indexed
pair kernel. The two mixed cases are the number mean and its CAR complement. -/
theorem grandCanonicalFiniteGibbsExpectation_pair
    (ε : Mode → ℝ) (β μ : ℝ) (C D : Common.FieldLabel Mode) :
    Common.finiteGibbsExpectation
        (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
        ((bareExternalFieldOperator C).comp (bareExternalFieldOperator D)) =
      Common.freeThermalPairValue .fermion (fun i => ε i - μ) β C D := by
  cases C with
  | annihilation i =>
      cases D with
      | annihilation j =>
          simpa [Common.freeThermalPairValue, Common.FieldLabel.exchangeValue] using
            grandCanonicalFiniteGibbsExpectation_pair_eq_ratio ε β μ
              (.annihilation i) (.annihilation j)
      | creation j =>
          simpa [bareExternalFieldOperator, Common.freeThermalPairValue, sub_eq_add_neg] using
            grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i j
  | creation i =>
      cases D with
      | annihilation j =>
          simpa [bareExternalFieldOperator, Common.freeThermalPairValue, eq_comm] using
            grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ j i
      | creation j =>
          simpa [Common.freeThermalPairValue, Common.FieldLabel.exchangeValue] using
            grandCanonicalFiniteGibbsExpectation_pair_eq_ratio ε β μ
              (.creation i) (.creation j)

/-- Grand-canonical two-point contraction with physical-time fields at ε and Gibbs weights
at ε - μ. -/
noncomputable def grandCanonicalTimedFieldPairContraction
    (ε : Mode → ℝ) (β μ : ℝ) (A B : TimedField Mode) : ℂ :=
  Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
    ((timedFieldOperator ε A).comp (timedFieldOperator ε B))

/-- Factor physical imaginary-time evolution from an explicit-μ Gibbs pair contraction. -/
theorem grandCanonicalTimedFieldPairContraction_eq
    (ε : Mode → ℝ) (β μ : ℝ) (A B : TimedField Mode) :
    grandCanonicalTimedFieldPairContraction ε β μ A B =
      Complex.exp (((A.time * Common.FieldLabel.energyShift ε A.label : ℝ) : ℂ)) *
        Complex.exp (((B.time * Common.FieldLabel.energyShift ε B.label : ℝ) : ℂ)) *
          Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            ((bareExternalFieldOperator A.label).comp
              (bareExternalFieldOperator B.label)) := by
  simp only [grandCanonicalTimedFieldPairContraction]
  rw [timedFieldOperator_eq_smul, timedFieldOperator_eq_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    Common.finiteGibbsExpectation, map_smul, smul_eq_mul]
  rfl

/-- Pairing evaluation is continuous for fixed field labels and continuously varying times.
This applies to arbitrary finite families of timed fields, not just quartic vertices. -/
theorem continuous_grandCanonicalTimedFieldPairingEvaluation
    {X α : Type*} [TopologicalSpace X] [Fintype α] [LinearOrder α]
    (ε : Mode → ℝ) (β μ : ℝ) (pairing : PairingOn α) (weight : ℂ)
    (label : α → Common.FieldLabel Mode) (time : α → X → ℝ)
    (htime : ∀ p, Continuous (time p)) :
    Continuous (fun x : X => pairing.evaluation weight
      (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
        ⟨time a x, label a⟩ ⟨time b x, label b⟩)) := by
  have hphase (p : α) : Continuous (fun x : X =>
      Complex.exp (((time p x * Common.FieldLabel.energyShift ε (label p) : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp
      (Complex.continuous_ofReal.comp ((htime p).mul continuous_const))
  simp only [PairingOn.evaluation]
  exact continuous_const.mul (continuous_finsetProd _ fun pr _ => by
    simp only [grandCanonicalTimedFieldPairContraction_eq]
    exact ((hphase pr.1).mul (hphase pr.2)).mul continuous_const)

/-- Grand-canonical free-fermion Wick expansion on an arbitrary finite ordered
position type of even cardinality. The physical evolution uses `ε`, while
the Gibbs weight and KMS rotation use `ε - μ`. -/
theorem grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (e : Fin (2 * n) ≃o α)
    (fields : α → TimedField Mode) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (List.prod (List.ofFn (fun p => timedFieldOperator ε (fields (e.toEquiv p))))) =
      ∑ pairing : PairingOn α,
        pairing.evaluation (pairing.weight Common.Statistics.fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ (fields a) (fields b)) := by
  let data := Common.BlochDeDominicis.finiteGibbsExpectationRecursion
    Common.Statistics.fermion (fermionEnergy (fun i => ε i - μ)) β
  have h : data.admissible n (fun p => timedFieldOperator ε (fields (e.toEquiv p))) := by
    refine ⟨(fun p => Common.FieldLabel.energyShift (fun i => ε i - μ) (fields (e.toEquiv p)).label),
      (fun a b => timedFieldCommutatorCoeff ε (fields (e.toEquiv a)) (fields (e.toEquiv b))),
      (fun p => heisenbergEvolve_timedFieldOperator ε (fun i => ε i - μ) β (fields (e.toEquiv p))),
      (fun a b _ => qCommutator_timedFieldOperator ε (fields (e.toEquiv a)) (fields (e.toEquiv b))), ?_⟩
    intro p
    simpa [Common.Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero
        (Common.FieldLabel.energyShift (fun i => ε i - μ) (fields (e.toEquiv p)).label * β)
  exact data.bloch_de_dominicis_orderIso e (fun p => timedFieldOperator ε (fields p)) h

end Fermionic
end SecondQuantization
