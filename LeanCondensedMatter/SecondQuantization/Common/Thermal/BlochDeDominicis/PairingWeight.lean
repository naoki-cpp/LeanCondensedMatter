import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.Combinatorics.ExchangeSign
import LeanCondensedMatter.Combinatorics.PerfectPairing.SplitCrossing
import LeanCondensedMatter.Combinatorics.PerfectPairing.CrossingEraseZero
import LeanCondensedMatter.Combinatorics.PerfectPairing.Examples.Four
import Mathlib.Basic.Complex.Basic

set_option linter.style.header false

/-!
# The exchange-statistics weight of a Bloch–de Dominicis pairing

`Combinatorics.PerfectPairing` supplies the pairing structure, crossing count, and
finite reindexing laws independently of statistics. The exchange-statistics weight is
`ζ ^ crossingCount`, where `ζ = +1` for bosons and `ζ = -1` for fermions
(`Statistics.zetaInt`). This module proves the corresponding weight and evaluation
identities under pair deletion, order-preserving transport, and decomposition.

At four positions the adjacent, crossing, and nested pairings have weights `1`, `ζ`, and `1`,
respectively (`four_position_pairings_and_weights`) — the sign pattern the four-point Bloch–de
Dominicis formula uses.
-/

namespace Combinatorics

/-- The exchange-statistics weight `ζ ^ crossings` of a Bloch--de Dominicis pairing. -/
noncomputable def Pairing.weight (s : SecondQuantization.Common.Statistics)
    {n : ℕ} (pairing : Pairing n) : ℂ :=
  (s.zetaInt : ℂ) ^ pairing.crossingCount

end Combinatorics

namespace SecondQuantization
namespace Common
namespace BlochDeDominicis

open Combinatorics

@[simp]
theorem Pairing.weight_boson {n : ℕ} (pairing : Pairing n) :
    pairing.weight Statistics.boson = 1 := by
  simp [Pairing.weight]

@[simp]
theorem Pairing.weight_fermion {n : ℕ} (pairing : Pairing n) :
    pairing.weight Statistics.fermion = (-1 : ℂ) ^ pairing.crossingCount := by
  simp [Pairing.weight]

/-- For fermions, the Bloch--de Dominicis pairing weight is the crossing-parity sign. -/
theorem Pairing.weight_fermion_eq_ite {n : ℕ} (pairing : Pairing n) :
    pairing.weight Statistics.fermion =
      if Even pairing.crossingCount then 1 else -1 := by
  rw [Pairing.weight_fermion, neg_one_pow_eq_ite]

/-- The exchange sign `ζ` squares to `1`, so a power of `ζ` only depends on the exponent's
parity. -/
theorem zetaInt_pow_eq_of_mod_two_eq (s : Statistics) {a b : ℕ} (h : a % 2 = b % 2) :
    (s.zetaInt : ℂ) ^ a = (s.zetaInt : ℂ) ^ b := by
  apply Combinatorics.pow_eq_of_mod_two_eq ?_ h
  cases s <;> norm_num

/-- A finite product of exchange-sign powers is determined by the parity of the sum of its
exponents. This is the Statistics-generic scalar algebra behind component pairing-weight
factorization, independent of any particular diagram representation. -/
theorem zetaInt_pow_eq_prod_of_sum_mod_two_eq (s : Statistics)
    {ι : Type*} [Fintype ι] (globalExponent : ℕ) (localExponent : ι → ℕ)
    (h : globalExponent % 2 = (∑ i, localExponent i) % 2) :
    (s.zetaInt : ℂ) ^ globalExponent =
      ∏ i, (s.zetaInt : ℂ) ^ localExponent i := by
  classical
  calc
    (s.zetaInt : ℂ) ^ globalExponent =
        (s.zetaInt : ℂ) ^ (∑ i, localExponent i) :=
      zetaInt_pow_eq_of_mod_two_eq s h
    _ = ∏ i, (s.zetaInt : ℂ) ^ localExponent i := by
      rw [← Finset.prod_pow_eq_pow_sum]

/-- An order-preserving equivalence of finite fermion positions that
intertwines Wick partners preserves the exchange-statistics weight. This
applies to both fermions and bosons, and depends on the **exact**
crossing-number invariance, not a replacement of physical pairings by
formal local variables. -/
theorem Pairing.weight_eq_of_partnerEquiv_strictMono
    (s : Statistics) {m n : ℕ}
    (source : Pairing m) (target : Pairing n)
    (e : Fin (2 * m) ≃ Fin (2 * n))
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) :
    source.weight s = target.weight s := by
  unfold Pairing.weight
  rw [source.crossingCount_eq_of_partnerEquiv_strictMono target e hpartner hmono]

/-- The exchange-statistics weight of a binary assembled pairing is the product
of the two local weights, multiplied by the parity sign of right-before-left
ambient position inversions. The two embeddings preserve local endpoint order;
no ordering condition between the two sectors is imposed. -/
theorem Pairing.weight_ofSplit_eq_positionInversions_mul (s : Statistics)
    {a b n : ℕ} (e : PositionSplitting a b n)
    (left : Pairing a) (right : Pairing b)
    (hleft : StrictMono (fun i : Fin (2 * a) => e (Sum.inl i)))
    (hright : StrictMono (fun j : Fin (2 * b) => e (Sum.inr j))) :
    Pairing.weight s (PairingOn.ofSplit e left right) =
      (s.zetaInt : ℂ) ^
        (∑ i : Fin (2 * a), ∑ j : Fin (2 * b),
          if e (Sum.inr j) < e (Sum.inl i) then 1 else 0) *
        (left.weight s * right.weight s) := by
  simp only [Pairing.weight]
  rw [PairingOn.ofSplit_crossingCount_eq_left_add_right_add_inter
    e left right hleft hright, pow_add, pow_add]
  rw [zetaInt_pow_eq_of_mod_two_eq s
    (PairingOn.ofSplitInterSectorCrossingCount_mod_two_eq_positionInversions
      e left right)]
  ac_rfl

/-- The signed evaluation of two independently paired sectors factorizes into their
local evaluations and the right-before-left ambient position-shuffle sign.
Both local position embeddings must preserve order, so kernel locality can be
stated directly on the embedded endpoints of each normalized local pair.
No symmetry of pair kernels under endpoint exchange is used. -/
theorem Pairing.evaluation_ofSplit_eq_positionInversions_mul (s : Statistics)
    {a b n : ℕ} (e : PositionSplitting a b n)
    (left : Pairing a) (right : Pairing b)
    (value : Fin (2 * n) → Fin (2 * n) → ℂ)
    (leftValue : Fin (2 * a) → Fin (2 * a) → ℂ)
    (rightValue : Fin (2 * b) → Fin (2 * b) → ℂ)
    (hleftMono : StrictMono (fun i : Fin (2 * a) => e (Sum.inl i)))
    (hrightMono : StrictMono (fun j : Fin (2 * b) => e (Sum.inr j)))
    (hleft : ∀ pr : left.NormalizedPair,
      value (e (Sum.inl pr.1.1)) (e (Sum.inl pr.1.2)) =
      leftValue pr.1.1 pr.1.2)
    (hright : ∀ pr : right.NormalizedPair,
      value (e (Sum.inr pr.1.1)) (e (Sum.inr pr.1.2)) =
      rightValue pr.1.1 pr.1.2) :
    (PairingOn.ofSplit e left right).evaluation
        (Pairing.weight s (PairingOn.ofSplit e left right)) value =
      (s.zetaInt : ℂ) ^
        (∑ i : Fin (2 * a), ∑ j : Fin (2 * b),
          if e (Sum.inr j) < e (Sum.inl i) then 1 else 0) *
        (left.evaluation (left.weight s) leftValue *
          right.evaluation (right.weight s) rightValue) := by
  rw [PairingOn.evaluation,
    Pairing.weight_ofSplit_eq_positionInversions_mul s e left right
      hleftMono hrightMono,
    PairingOn.prod_pairs_ofSplit e left right value leftValue rightValue
      (fun pr => by
        rw [PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
          (Sum.inl pr) (hleftMono (left.pairs_normalized pr.2))]
        exact hleft pr)
      (fun pr => by
        rw [PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
          (Sum.inr pr) (hrightMono (right.pairs_normalized pr.2))]
        exact hright pr)]
  simp only [PairingOn.evaluation]
  ring

/-- An exact decomposition of the crossing count gives a product of local exchange weights
times the residual inter-component exchange weight. This is independent of the component
geometry and applies to either exchange statistics. -/
theorem Pairing.weight_eq_inter_mul_prod_of_crossingCount_eq (s : Statistics)
    {ι : Type*} [Fintype ι] {n : ℕ} {localSize : ι → ℕ}
    (pairing : Pairing n) (localPairing : ∀ B, Pairing (localSize B))
    (inter : ℕ)
    (hcrossing : pairing.crossingCount =
      (∑ B, (localPairing B).crossingCount) + inter) :
    pairing.weight s =
      (s.zetaInt : ℂ) ^ inter * ∏ B, (localPairing B).weight s := by
  classical
  simp only [Pairing.weight]
  rw [hcrossing, pow_add, ← Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- The exponent-recurrence version of `crossingsWithFirstPair_mod_two`: since the exchange sign
`ζ` squares to `1`, matching parities give matching powers. -/
theorem Pairing.weight_eraseZeroPair (s : Statistics) {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.weight s =
      (s.zetaInt : ℂ) ^ pairing.interveningPositionCount * pairing.eraseZeroPair.weight s := by
  rw [Pairing.weight, Pairing.weight, pairing.crossingCount_eraseZeroPair, pow_add, mul_comm]
  congr 1
  exact zetaInt_pow_eq_of_mod_two_eq s pairing.crossingsWithFirstPair_mod_two

/-- Four-position sanity check: the three structural pairings have weights `1`, `ζ`, and `1`.
This is the combinatorial sign pattern used by the four-point Bloch--de Dominicis formula. -/
theorem four_position_pairings_and_weights (s : Statistics) :
    (Finset.univ : Finset (Pairing 2)) =
        {pairingAdjacent, pairingCrossing, pairingNested} ∧
      pairingAdjacent.weight s = 1 ∧
      pairingCrossing.weight s = (s.zetaInt : ℂ) ∧
      pairingNested.weight s = 1 := by
  constructor
  · decide
  · simp only [Pairing.weight]
    rw [crossingCount_pairingAdjacent, crossingCount_pairingCrossing,
      crossingCount_pairingNested]
    simp

end BlochDeDominicis
end Common
end SecondQuantization
