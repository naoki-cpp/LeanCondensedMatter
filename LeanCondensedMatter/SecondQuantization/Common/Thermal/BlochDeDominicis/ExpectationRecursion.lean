import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.FirstPairRecursion
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.EraseIdxOfFn

set_option linter.style.header false

/-!
# Expectation first-pair recursion for Bloch–de Dominicis

This module records the smallest contract needed by the arbitrary-length pairing induction. It is
independent of occupation bases, finite configuration spaces, trace formulas, density-operator
implementations, and the choice of statistical ensemble.

An implementation supplies:

- an expectation of an ordered operator list;
- a two-operator contraction value;
- an admissibility predicate stable under deleting a paired operator;
- normalization of the empty product;
- the first-pair recurrence, often proved from KMS and exchange relations in a concrete state.

Once these data are available, the pairing expansion is purely combinatorial. The contract itself
does not assume a Gibbs state, KMS property, or Gaussianity: a concrete canonical, grand-canonical,
or other state may instantiate it only after proving the stated recurrence. In particular, a
fixed-particle-number Gibbs state is not automatically quasi-free. Bosonic implementations supply
their own summability/domain conditions without imposing `Fintype` on occupation states.
-/

namespace SecondQuantization
namespace Common
namespace BlochDeDominicis

open Combinatorics

/-- Convert an indexed exchange/peel sum to the first-pair sum when the Gibbs/KMS
ratio times the bare exchange coefficient equals the normalized two-point contraction
at each tail position (Gaudin, Nucl. Phys. 15 (1960), Eqs. (2)–(3)).
This is purely a finite-index/scalar identity: CAR/CCR, trace cyclicity, and analytic
summability remain the responsibility of the concrete state. -/
theorem indexedPeel_sum_eq_firstPair {Operator : Type*}
    (ζ ratio : ℂ) (exchange pair : Operator → ℂ)
    (expectation : List Operator → ℂ) {m : ℕ}
    (tail : Fin (m + 1) → Operator)
    (hpair : ∀ j, ratio * exchange (tail j) = pair (tail j)) :
    ratio * ∑ j : Fin (List.ofFn tail).length,
      (ζ ^ (j : ℕ) * exchange ((List.ofFn tail)[(j : ℕ)]'j.isLt)) *
        expectation ((List.ofFn tail).eraseIdx j) =
      ∑ j : Fin (m + 1), ζ ^ (j : ℕ) * pair (tail j) *
        expectation (List.ofFn fun i : Fin m => tail (j.succAbove i)) := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (finCongr (List.length_ofFn (f := tail)).symm)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [finCongr_apply, Fin.val_cast, List.getElem_ofFn, List.eraseIdx_ofFn_eq_ofFn_succAbove]
  rw [← hpair j, ← mul_assoc, mul_left_comm ratio]

/-- The minimal normalized expectation/first-pair recurrence contract used by the Bloch–de
Dominicis induction, independent of the statistical ensemble. -/
structure ExpectationPairingRecursion (Operator : Type*) (s : Statistics) where
  /-- Expectation of an ordered list of operators. -/
  expectation : List Operator → ℂ
  /-- The normalized two-operator value used for each pair. -/
  pairValue : Operator → Operator → ℂ
  /-- Families for which the exchange and KMS hypotheses needed by the recurrence hold. -/
  admissible : (n : ℕ) → (Fin (2 * n) → Operator) → Prop
  /-- The empty operator product has expectation one. -/
  expectation_nil : expectation [] = 1
  /-- Admissibility is preserved after removing the first operator and its chosen partner. -/
  admissible_erase : ∀ (n : ℕ) (C : Fin (2 * (n + 1)) → Operator), admissible (n + 1) C →
    ∀ j : Fin (2 * n + 1),
      admissible n (fun i : Fin (2 * n) => C ((j.succAbove i).succ))
  /-- The first-pair recurrence, to be proved by each concrete state implementation. -/
  expectation_succ : ∀ (n : ℕ) (C : Fin (2 * (n + 1)) → Operator), admissible (n + 1) C →
    expectation (List.ofFn C) =
      ∑ j : Fin (2 * n + 1), (s.zetaInt : ℂ) ^ (j : ℕ) *
        pairValue (C 0) (C j.succ) *
        expectation (List.ofFn fun i : Fin (2 * n) => C ((j.succAbove i).succ))

namespace ExpectationPairingRecursion

variable {Operator : Type*} {s : Statistics}

/-- Build the recursion when every even word admits an indexed peel after rotation.
Only odd tails occur. A singleton tail then identifies the contraction with the actual
two-field expectation, without a separate hypothesis on the pair kernel. -/
noncomputable def ofIndexedPeel (s : Statistics) (expectation : List Operator → ℂ)
    (exchange : Operator → Operator → ℂ) (ratio : Operator → ℂ)
    (hnil : expectation [] = 1)
    (hpeel : ∀ C (l : List Operator), Odd l.length → expectation (C :: l) =
      ratio C * ∑ j : Fin l.length, ((s.zetaInt : ℂ) ^ (j : ℕ) * exchange C (l[(j : ℕ)]'j.isLt)) *
        expectation (l.eraseIdx j)) :
    ExpectationPairingRecursion Operator s where
  expectation := expectation
  pairValue := fun C D => expectation [C, D]
  admissible := fun _ _ => True
  expectation_nil := hnil
  admissible_erase := fun _ _ _ _ => trivial
  expectation_succ := by
    intro n C _
    rw [List.ofFn_succ, hpeel _ _ (by rw [List.length_ofFn]; exact ⟨n, rfl⟩)]
    refine indexedPeel_sum_eq_firstPair _ (ratio (C 0)) (exchange (C 0))
      (fun D => expectation [C 0, D]) expectation (fun i : Fin (2 * n + 1) => C i.succ) ?_
    intro j
    simpa [hnil] using (hpeel (C 0) [C j.succ] (by simp)).symm

/-- Any normalized expectation satisfying the first-pair recurrence equals the weighted pairing
sum on every admissible even operator family. -/
theorem bloch_de_dominicis (data : ExpectationPairingRecursion Operator s) :
    ∀ (n : ℕ) (C : Fin (2 * n) → Operator), data.admissible n C →
      data.expectation (List.ofFn C) =
        pairingSum (s.zetaInt : ℂ) (fun a b => data.pairValue (C a) (C b)) := by
  intro n C hC
  have hζ : (s.zetaInt : ℂ) * (s.zetaInt : ℂ) = 1 := by
    exact_mod_cast s.zeta_sq
  exact moment_eq_pairing_sum_of_first_pair_recursion
    (s.zetaInt : ℂ) hζ
    (fun n C => data.expectation (List.ofFn C))
    data.pairValue data.admissible
    (fun C => by simpa only [List.ofFn_zero] using data.expectation_nil)
    data.admissible_erase data.expectation_succ n C hC

/-- Wick expansion on a finite ordered set of operator positions. An increasing
enumeration preserves both the order within each contraction and the crossing
sign; this is a relabeling, not an exchange of operators. -/
theorem bloch_de_dominicis_orderIso (data : ExpectationPairingRecursion Operator s)
    {α : Type*} [Fintype α] [LinearOrder α] {n : ℕ}
    (e : Fin (2 * n) ≃o α) (C : α → Operator)
    (hC : data.admissible n (fun i => C (e.toEquiv i))) :
    data.expectation (List.ofFn (fun i => C (e.toEquiv i))) =
      ∑ p : PairingOn α, p.evaluation (p.weight s)
        (fun a b => data.pairValue (C a) (C b)) := by
  rw [data.bloch_de_dominicis n _ hC, pairingSum]
  refine Fintype.sum_equiv (PairingOn.transportEquiv e.toEquiv).symm _ _ fun p => ?_
  exact (PairingOn.evaluation_pow_crossingCount_transport_eq_of_strictMono
    (s.zetaInt : ℂ) p e.toEquiv e.strictMono (fun a b => data.pairValue (C a) (C b))).symm

end ExpectationPairingRecursion

end BlochDeDominicis
end Common
end SecondQuantization
