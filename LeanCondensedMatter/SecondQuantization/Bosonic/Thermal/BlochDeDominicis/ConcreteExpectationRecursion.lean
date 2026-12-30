import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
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

omit [DecidableEq Mode] in
/-- A summable bosonic Gibbs family excludes a zero scaled shift for each ladder label. -/
theorem scaled_energyShift_ne_zero_of_gibbsSummable {ε : Mode → ℝ} {β : ℝ}
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue ε) β)
    (C : Common.LadderLabel Mode) : β * C.energyShift ε ≠ 0 := by
  have hpos := ((eigenbasisGibbsSummable_freeEigenvalue_iff _ _).mp hs).1
  cases C with
  | creation i => exact (hpos i).ne'
  | annihilation i => simpa only [LadderLabel.energyShift, mul_neg, neg_ne_zero] using (hpos i).ne'

/-- Grand-canonical free-boson Wick/Bloch--de Dominicis factorization on arbitrary finite
ordered positions. The contraction uses the effective thermal dispersion ε - μ. -/
theorem grandCanonicalGibbsExpectation_eq_sum_pairing_concrete
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (e : Fin n ≃o α) (C : α → Common.LadderLabel Mode) :
    grandCanonicalGibbsExpectation ε β μ hs
        ⟨Common.ladderProduct create annihilate (List.ofFn fun i => C (e.toEquiv i)),
          orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs _⟩ =
      ∑ pairing : PairingOn α,
        pairing.evaluation (pairing.weight .boson)
          (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C a) (C b)
            (fun _ => scaled_energyShift_ne_zero_of_gibbsSummable hs _)) := by
  have hsum := orderedProduct_mem_grandCanonicalGibbsDomain ε β μ hs
  let ξ := fun i => ε i - μ
  have hne (C : Common.LadderLabel Mode) : C.kmsFactor ξ β ≠ (Statistics.boson.zetaInt : ℂ) := by
    rw [LadderLabel.kmsFactor_ne_zetaInt_iff]
    exact fun _ => scaled_energyShift_ne_zero_of_gibbsSummable hs C
  have hden : ∀ C : Common.LadderLabel Mode, C.kmsFactor ξ β - 1 ≠ 0 :=
    fun C => sub_ne_zero.mpr (by simpa using hne C)
  let E := fun fields => grandCanonicalGibbsExpectation ε β μ hs ⟨Common.ladderProduct create annihilate fields, hsum fields⟩
  have hnil : E [] = 1 := by
    apply grandCanonicalGibbsExpectation_id ε β μ hs
    exact orderedProduct_nil
  have peel (C : Common.LadderLabel Mode) (l : List (Common.LadderLabel Mode)) :
      E (C :: l) = C.kmsFactor ξ β / (C.kmsFactor ξ β - 1) *
        ∑ j : Fin l.length, LadderLabel.exchangeValue .boson C (l[(j : ℕ)]'j.isLt) *
          E (l.eraseIdx j) := by
    exact grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_sum
      ε β μ C l (sub_ne_zero.mp (hden C)) hs (hsum _) (hsum _) (fun _ => hsum _)
  by_cases h : 2 ∣ n
  · obtain ⟨k, rfl⟩ := h
    let R := Common.BlochDeDominicis.ExpectationPairingRecursion.ofIndexedPeel .boson
      E (LadderLabel.exchangeValue .boson) (fun C => C.kmsFactor ξ β / (C.kmsFactor ξ β - 1))
      hnil (fun C l _ => by simpa using peel C l)
    have pair (C D) : R.pairValue C D = freeThermalPairValue .boson ξ β C D
        (fun _ => scaled_energyShift_ne_zero_of_gibbsSummable hs C) := by
      change E [C, D] = _
      rw [peel]
      simpa [hnil] using kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .boson ξ β C D (hne C)
    simpa only [pair] using! R.bloch_de_dominicis_orderIso e C trivial
  have zero (k : ℕ) (l : List (Common.LadderLabel Mode)) (hk : l.length = k)
      (hl : ¬ 2 ∣ k) : E l = 0 := by
    induction k using Nat.strong_induction_on generalizing l with
    | ind k ih =>
      cases l with
      | nil => simp at hk; omega
      | cons A l =>
        rw [peel]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ => ?_)
        have hj := j.isLt
        have he : (l.eraseIdx j).length = l.length - 1 := by
          simp [List.length_eraseIdx, hj]
        simp only [List.length_cons] at hk
        exact mul_eq_zero_of_right _ (ih _ (by omega : l.length - 1 < k) _ he (by omega))
  haveI : IsEmpty (PairingOn α) := ⟨fun P => h (by
    rw [← Fintype.card_fin n, Fintype.card_congr e.toEquiv]
    exact even_iff_two_dvd.mp P.even_card)⟩
  rw [Finset.sum_of_isEmpty]
  exact zero n (List.ofFn fun i => C (e.toEquiv i)) (List.length_ofFn) h

end
end Bosonic
end SecondQuantization
