import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.OrderedProductSummable
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.FreeFirstPair
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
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

variable {Mode : Type*} [DecidableEq Mode]

open FreeThermalField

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
  let ξ := fun i => ε i - μ
  have hne (C : FreeThermalField Mode) : C.kmsFactor ξ β ≠ (Statistics.boson.zetaInt : ℂ) := by
    rw [FieldLabel.kmsFactor_ne_zetaInt_iff]
    intro _
    cases C with
    | creation i => exact (hpos i).ne'
    | annihilation i => simpa only [FieldLabel.energyShift, mul_neg, neg_ne_zero] using (hpos i).ne'
  let E := fun fields => grandCanonicalGibbsExpectation ε β μ (orderedProduct fields)
  have hnil : E [] = 1 := by simpa [E] using grandCanonicalGibbsExpectation_id ε β μ hs
  have peel (C : FreeThermalField Mode) (l : List (FreeThermalField Mode)) :
      E (C :: l) = C.kmsFactor ξ β / (C.kmsFactor ξ β - 1) *
        ∑ j : Fin l.length, FieldLabel.exchangeValue .boson C (l[(j : ℕ)]'j.isLt) *
          E (l.eraseIdx j) := by
    unfold E
    rw [grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_operatorPeelSum
      ε β μ C l (by simpa using hne C) (hsum _) (fun _ => hsum _),
      grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum ε β μ C l (fun _ => hsum _)]
  let R := Common.BlochDeDominicis.ExpectationPairingRecursion.ofIndexedPeel .boson
    E (FieldLabel.exchangeValue .boson) (fun C => C.kmsFactor ξ β / (C.kmsFactor ξ β - 1))
    hnil (fun C l _ => by simpa using peel C l)
  have pair (C D) : R.pairValue C D = freeThermalPairValue .boson ξ β C D := by
    change E [C, D] = _
    rw [peel]
    simpa [hnil] using kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .boson ξ β C D (hne C)
  simpa only [pair] using! R.bloch_de_dominicis_orderIso e C trivial

end
end Bosonic
end SecondQuantization
