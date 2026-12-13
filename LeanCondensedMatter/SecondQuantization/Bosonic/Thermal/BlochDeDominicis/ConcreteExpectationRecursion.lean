import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.BlochDeDominicis.FreeFirstPair
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.ExpectationRecursion

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Concrete free-boson Gibbs pairing recursion

This module constructs the free bosonic Bloch--de Dominicis recursion from its analytic proofs.  The arbitrary
fixed-length ordered products are summable, the CCR peel has a finite indexed form, and KMS rotation
solves the wrapped term.  These ingredients produce the concrete first-pair recurrence with
`freeThermalPairValue`, then instantiate the representation-independent Common pairing recursion.

No finite mode or occupation-basis assumption is used. The caller supplies summability of all
finite field products and a nonzero partition function, in addition to positive Boltzmann exponents.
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
  rw [List.ofFn_succ]
  set l : List (FreeThermalField Mode) :=
    List.ofFn (fun i : Fin (2 * n + 1) => C i.succ) with hl
  calc
    grandCanonicalGibbsExpectation ε β μ (orderedProduct (C 0 :: l)) =
        ((C 0).kmsFactor (fun i => ε i - μ) β / ((C 0).kmsFactor (fun i => ε i - μ) β - 1)) *
          grandCanonicalGibbsExpectation ε β μ ((C 0).operatorPeelSum l) :=
      grandCanonicalGibbsExpectation_cons_eq_kmsRatio_mul_operatorPeelSum ε β μ hpos hsum (C 0) l
    _ = ∑ j : Fin (2 * n + 1),
        Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C 0) (C j.succ) *
          grandCanonicalGibbsExpectation ε β μ
            (orderedProduct
              (List.ofFn fun i : Fin (2 * n) => C ((j.succAbove i).succ))) := by
      rw [grandCanonicalGibbsExpectation_operatorPeelSum_eq_sum ε β μ hsum (C 0) l, hl]
      simpa only [Statistics.zetaInt_boson, Int.cast_one, one_pow, one_mul] using
        (Common.BlochDeDominicis.indexedPeel_sum_eq_firstPair
          (1 : ℂ)
          ((C 0).kmsFactor (fun i => ε i - μ) β / ((C 0).kmsFactor (fun i => ε i - μ) β - 1))
          (fun D => FieldLabel.exchangeValue .boson (C 0) D)
          (fun D => Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C 0) D)
          (fun rest => grandCanonicalGibbsExpectation ε β μ (orderedProduct rest))
          (fun i : Fin (2 * n + 1) => C i.succ)
          (fun D => Common.kmsRatio_mul_exchangeValue_eq_freeThermalPairValue .boson
            (fun i => ε i - μ) β (fun _ => hpos) (C 0) D))

end FreeThermalField

/-- File-local realization of the Common pairing recursion using the actual free-Gibbs expectation.
Every finite field product is summable by `hsum`; the first-pair theorem supplies the analytic
KMS/exchange recurrence without transporting values through an additional totalization. -/
private noncomputable def concreteGrandCanonicalGibbsPairingRecursion
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (hsum : ∀ fields : List (FreeThermalField Mode),
      FreeThermalField.orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (hZ : grandCanonicalAlgebraicPartition ε β μ ≠ 0) :
    Common.BlochDeDominicis.ExpectationPairingRecursion (FreeThermalField Mode) .boson where
  expectation := fun fields => grandCanonicalGibbsExpectation ε β μ (FreeThermalField.orderedProduct fields)
  pairValue := Common.freeThermalPairValue .boson (fun i => ε i - μ) β
  admissible := fun _ _ => True
  expectation_nil := by
    rw [FreeThermalField.orderedProduct_nil]
    unfold grandCanonicalGibbsExpectation
    rw [LinearMap.comp_id]
    exact div_self hZ
  admissible_erase := fun _ _ _ _ => trivial
  expectation_succ := by
    intro n C _
    simpa only [Statistics.zetaInt_boson, Int.cast_one, one_pow, one_mul] using
      FreeThermalField.grandCanonicalGibbsExpectation_firstPair_recursion ε β μ hpos hsum n C

private theorem grandCanonicalGibbsExpectation_eq_sum_pairing_fin
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (hsum : ∀ fields : List (FreeThermalField Mode),
      FreeThermalField.orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (hZ : grandCanonicalAlgebraicPartition ε β μ ≠ 0)
    (n : ℕ) (C : Fin (2 * n) → FreeThermalField Mode) :
    grandCanonicalGibbsExpectation ε β μ (FreeThermalField.orderedProduct (List.ofFn C)) =
      ∑ pairing : Pairing n,
        pairing.weight .boson *
          ∏ pr ∈ pairing.pairs,
            Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C pr.1) (C pr.2) := by
  exact (concreteGrandCanonicalGibbsPairingRecursion ε β μ hpos hsum hZ).bloch_de_dominicis
    n C trivial

/-- Grand-canonical free-boson Wick/Bloch--de Dominicis factorization on arbitrary finite
ordered positions. The contraction uses the effective thermal dispersion ε - μ. -/
theorem grandCanonicalGibbsExpectation_eq_sum_pairing_concrete
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (hsum : ∀ fields : List (FreeThermalField Mode),
      FreeThermalField.orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ)
    (hZ : grandCanonicalAlgebraicPartition ε β μ ≠ 0)
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (e : Fin (2 * n) ≃o α) (C : α → FreeThermalField Mode) :
    grandCanonicalGibbsExpectation ε β μ
        (FreeThermalField.orderedProduct (List.ofFn fun i => C (e.toEquiv i))) =
      ∑ pairing : PairingOn α,
        pairing.evaluation (pairing.weight .boson)
          (fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C a) (C b)) := by
  let K : α → α → ℂ := fun a b => Common.freeThermalPairValue .boson (fun i => ε i - μ) β (C a) (C b)
  change _ = ∑ pairing : PairingOn α, pairing.evaluation (pairing.weight .boson) K
  have htransport :=
    Common.BlochDeDominicis.ExpectationPairingRecursion.sum_pairingEvaluation_orderIso .boson e K
  refine Eq.trans ?_ htransport
  unfold PairingOn.evaluation
  exact grandCanonicalGibbsExpectation_eq_sum_pairing_fin ε β μ hpos hsum hZ n
    (fun i => C (e.toEquiv i))

end
end Bosonic
end SecondQuantization
