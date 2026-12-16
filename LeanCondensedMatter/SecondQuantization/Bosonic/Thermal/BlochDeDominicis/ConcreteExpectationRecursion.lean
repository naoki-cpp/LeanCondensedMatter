import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OrderedProductSummable
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.FreeFirstPair
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.PartitionFunction

set_option linter.style.header false

/-!
# Concrete free-boson Gibbs pairing recursion

The free grand-canonical Wick expansion uses CCR and KMS rotation (Schönhammer,
arXiv:1707.05111, (25)–(28), lower sign). Partition summability forces the scaled
gaps used by KMS rotation and controls each finite ordered word.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

variable {Mode : Type*}

/-- File-local classical decidable equality for the concrete pair kernel. -/
local instance (priority := 1) instDecidableEqConcreteExpectationRecursion :
    DecidableEq Mode := Classical.decEq Mode

namespace FreeThermalField

/-- Concrete normalized free-Gibbs first-pair recurrence for an arbitrary even field family. -/
private theorem grandCanonicalGibbsExpectation_firstPair_recursion
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (hsum : ∀ fields : List (FreeThermalField Mode),
      FreeThermalField.orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (n : ℕ) (C : Fin (2 * (n + 1)) → FreeThermalField Mode) :
    grandCanonicalGibbsExpectation ε β μ (orderedProduct (List.ofFn C)) =
      ∑ j : Fin (2 * n + 1),
        Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C 0) (C j.succ) *
          grandCanonicalGibbsExpectation ε β μ
            (orderedProduct
              (List.ofFn fun i : Fin (2 * n) => C ((j.succAbove i).succ))) := by
  have hne : (C 0).kmsFactor (fun i => ε i - μ) β ≠ 1 := by
    have h := (FieldLabel.kmsFactor_ne_zetaInt_iff .boson (fun i => ε i - μ) β (C 0)).mpr
      (fun _ => by
        cases C 0 with
        | creation i => exact (hpos i).ne'
        | annihilation i => simpa only [FieldLabel.energyShift, mul_neg, neg_ne_zero] using (hpos i).ne')
    simpa using h
  rw [List.ofFn_succ, grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_operatorPeelSum
    ε β μ _ _ hne (hsum _) (fun _ => hsum _),
    grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum ε β μ _ _ (fun _ => hsum _)]
  simpa only [Statistics.zetaInt_boson, Int.cast_one, one_pow, one_mul] using!
    (Common.BlochDeDominicis.indexedPeel_sum_eq_firstPair
      (1 : ℂ)
      ((C 0).kmsFactor (fun i => ε i - μ) β / ((C 0).kmsFactor (fun i => ε i - μ) β - 1))
      (fun D => FieldLabel.exchangeValue .boson (C 0) D)
      (fun D => Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C 0) D)
      (fun rest => grandCanonicalGibbsExpectation ε β μ (orderedProduct rest))
      (fun i : Fin (2 * n + 1) => C i.succ)
      (fun j => Common.kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .boson
        (fun i => ε i - μ) β (fun _ => hpos) (C 0) (C j.succ)))

end FreeThermalField

/-- Grand-canonical free-boson Wick/Bloch--de Dominicis factorization on arbitrary finite
ordered positions. The contraction uses the effective thermal dispersion ε - μ. -/
theorem grandCanonicalGibbsExpectation_eq_sum_pairing_concrete
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (e : Fin (2 * n) ≃o α) (C : α → FreeThermalField Mode) :
    grandCanonicalGibbsExpectation ε β μ
        (FreeThermalField.orderedProduct (List.ofFn fun i => C (e.toEquiv i))) =
      ∑ pairing : PairingOn α,
        pairing.evaluation (pairing.weight .boson)
          (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C a) (C b)) := by
  have hsum := FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs
  have hpos := ((eigenbasisGibbsSummable_freeEigenvalue_iff _ _).mp hs).1
  let R : Common.BlochDeDominicis.ExpectationPairingRecursion (FreeThermalField Mode) .boson :=
    { expectation := fun fields =>
        grandCanonicalGibbsExpectation ε β μ (FreeThermalField.orderedProduct fields)
      pairValue := Common.freeThermalPairValue .boson (fun i => ε i - μ) β
      admissible := fun _ _ => True
      expectation_nil := by
        rw [FreeThermalField.orderedProduct_nil]
        exact grandCanonicalGibbsExpectation_id ε β μ hs
      admissible_erase := fun _ _ _ _ => trivial
      expectation_succ := by
        intro k D _
        simpa only [Statistics.zetaInt_boson, Int.cast_one, one_pow, one_mul] using
          FreeThermalField.grandCanonicalGibbsExpectation_firstPair_recursion ε β μ hpos hsum k D }
  exact R.bloch_de_dominicis_orderIso e C trivial

end
end Bosonic
end SecondQuantization
