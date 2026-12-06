import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.GibbsExpectation.Recursion

set_option linter.style.header false

/-!
# Free-Gibbs contractions of time-labelled fermionic fields

This module owns the grand-canonical contraction of time-labelled free fermionic fields.
Physical evolution uses ε; thermal occupation weights use ε - μ. Diagrammatic clients that
retain zero chemical potential specialize μ = 0 explicitly.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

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
  simp only [PairingOn.evaluation]
  exact continuous_const.mul (continuous_finsetProd _ fun pr _ => by
    simp only [grandCanonicalTimedFieldPairContraction_eq]
    have ha := htime pr.1
    have hb := htime pr.2
    fun_prop)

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
      (fun a b _ => zetaCommutator_timedFieldOperator ε (fields (e.toEquiv a)) (fields (e.toEquiv b))), ?_⟩
    intro p
    simpa [Common.Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero
        (Common.FieldLabel.energyShift (fun i => ε i - μ) (fields (e.toEquiv p)).label * β)
  exact data.bloch_de_dominicis_orderIso e (fun p => timedFieldOperator ε (fields p)) h

/-- Grand-canonical finite free-fermion Wick expansion in consecutive positions. -/
theorem grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairing
    (ε : Mode → ℝ) (β μ : ℝ) (n : ℕ) (fields : Fin (2 * n) → TimedField Mode) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
        (List.prod (List.ofFn (fun p => timedFieldOperator ε (fields p)))) =
      ∑ pairing : Pairing n,
        pairing.evaluation (pairing.weight Common.Statistics.fermion)
          (fun a b => Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            ((timedFieldOperator ε (fields a)).comp
              (timedFieldOperator ε (fields b)))) :=
  grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn
    ε β μ (OrderIso.refl (Fin (2 * n))) fields

end Fermionic
end SecondQuantization
