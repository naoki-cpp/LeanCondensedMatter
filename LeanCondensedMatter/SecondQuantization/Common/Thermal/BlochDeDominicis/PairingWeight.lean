import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import LeanCondensedMatter.Math.Combinatorics.ExchangeSign
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.SplitCrossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingEraseZero
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Examples.Four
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
noncomputable def PairingOn.weight (s : SecondQuantization.Common.Statistics)
    {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) : ℂ :=
  (s.zetaInt : ℂ) ^ pairing.crossingCount

end Combinatorics

namespace SecondQuantization
namespace Common
namespace BlochDeDominicis

open Combinatorics

@[simp]
theorem PairingOn.weight_boson {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) :
    pairing.weight Statistics.boson = 1 := by
  simp [PairingOn.weight]

@[simp]
theorem PairingOn.weight_fermion {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) :
    pairing.weight Statistics.fermion = (-1 : ℂ) ^ pairing.crossingCount := by
  simp [PairingOn.weight]

/-- For fermions, the Bloch--de Dominicis pairing weight is the crossing-parity sign. -/
theorem PairingOn.weight_fermion_eq_ite {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) :
    pairing.weight Statistics.fermion =
      if Even pairing.crossingCount then 1 else -1 := by
  rw [PairingOn.weight_fermion, neg_one_pow_eq_ite]

/-- The exchange sign `ζ` squares to `1`, so a power of `ζ` only depends on the exponent's
parity. -/
theorem zetaInt_pow_eq_of_mod_two_eq (s : Statistics) {a b : ℕ} (h : a % 2 = b % 2) :
    (s.zetaInt : ℂ) ^ a = (s.zetaInt : ℂ) ^ b := by
  apply Combinatorics.pow_eq_of_mod_two_eq ?_ h
  cases s <;> norm_num

/-- Additive crossing parity gives multiplicative exchange weights for arbitrary
finite linearly ordered component position types. -/
theorem PairingOn.weight_eq_prod_of_crossingCount_mod_two_eq (s : Statistics)
    {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (h : pairing.crossingCount % 2 = (∑ B, (localPairing B).crossingCount) % 2) :
    pairing.weight s = ∏ B, (localPairing B).weight s := by
  simp only [PairingOn.weight]
  rw [zetaInt_pow_eq_of_mod_two_eq s h, ← Finset.prod_pow_eq_pow_sum]

/-- An order-preserving equivalence of finite fermion positions that
intertwines Wick partners preserves the exchange-statistics weight. This
applies to both fermions and bosons, and depends on the **exact**
crossing-number invariance, not a replacement of physical pairings by
formal local variables. -/
theorem PairingOn.weight_eq_of_partnerEquiv_strictMono
    (s : Statistics) {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) :
    source.weight s = target.weight s := by
  unfold PairingOn.weight
  rw [source.crossingCount_eq_of_partnerEquiv_strictMono target e hpartner hmono]

/-- An order-preserving equivalence of paired positions transports the signed evaluation,
with the oriented pair kernel pulled back along the inverse equivalence. -/
theorem PairingOn.evaluation_eq_of_partnerEquiv_strictMono
    (s : Statistics) {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) (value : α → α → ℂ) :
    source.evaluation (source.weight s) value =
      target.evaluation (target.weight s) (fun a b => value (e.symm a) (e.symm b)) := by
  classical
  have hprod := target.prod_pairs_eq_prod_of_equiv
    (source.normalizedPairEquivOfPartnerEquiv target e hpartner)
    (fun a b => value (e.symm a) (e.symm b))
    (fun pr : source.NormalizedPair => value pr.1.1 pr.1.2)
    (fun pr => by
      rw [source.normalizedPairEquivOfPartnerEquiv_apply_of_strictMono target e hpartner hmono pr]
      simp only [Equiv.symm_apply_apply])
  rw [source.prod_normalizedPair_eq_prod_pairs] at hprod
  simp only [PairingOn.evaluation]
  rw [PairingOn.weight_eq_of_partnerEquiv_strictMono s source target e hpartner hmono, hprod]

/-- The exchange-statistics weight of a binary assembled pairing is the product
of the two local weights, multiplied by the parity sign of right-before-left
ambient position inversions. The two embeddings preserve local endpoint order;
no ordering condition between the two sectors is imposed. -/
theorem Pairing.weight_ofSplit_eq_positionInversions_mul (s : Statistics)
    {a b n : ℕ} (e : PositionSplitting a b n)
    (left : Pairing a) (right : Pairing b)
    (hleft : StrictMono (fun i : Fin (2 * a) => e (Sum.inl i)))
    (hright : StrictMono (fun j : Fin (2 * b) => e (Sum.inr j))) :
    PairingOn.weight s (PairingOn.ofSplit e left right) =
      (s.zetaInt : ℂ) ^
        (∑ i : Fin (2 * a), ∑ j : Fin (2 * b),
          if e (Sum.inr j) < e (Sum.inl i) then 1 else 0) *
        (left.weight s * right.weight s) := by
  simp only [PairingOn.weight]
  rw [zetaInt_pow_eq_of_mod_two_eq s
    (PairingOn.ofSplit_crossingCount_mod_two_eq_local_add_positionInversions
      e left right hleft hright), pow_add, pow_add]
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
        (PairingOn.weight s (PairingOn.ofSplit e left right)) value =
      (s.zetaInt : ℂ) ^
        (∑ i : Fin (2 * a), ∑ j : Fin (2 * b),
          if e (Sum.inr j) < e (Sum.inl i) then 1 else 0) *
        (left.evaluation (left.weight s) leftValue *
          right.evaluation (right.weight s) rightValue) := by
  have hprod := (PairingOn.ofSplit e left right).prod_pairs_eq_prod_of_equiv
    (PairingOn.ofSplitNormalizedPairEquiv e left right) value
    (Sum.elim (fun p => leftValue p.1.1 p.1.2) (fun q => rightValue q.1.1 q.1.2))
    (fun pr => by
      cases pr with
      | inl p =>
          rw [PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
            (Sum.inl p) (hleftMono (left.pairs_normalized p.2))]
          exact hleft p
      | inr q =>
          rw [PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
            (Sum.inr q) (hrightMono (right.pairs_normalized q.2))]
          exact hright q)
  rw [Fintype.prod_sum_type] at hprod
  rw [PairingOn.evaluation,
    Pairing.weight_ofSplit_eq_positionInversions_mul s e left right hleftMono hrightMono,
    hprod.trans (congrArg₂ (· * ·)
      (left.prod_normalizedPair_eq_prod_pairs leftValue)
      (right.prod_normalizedPair_eq_prod_pairs rightValue))]
  simp only [PairingOn.evaluation]
  ring

/-- An exact decomposition of the crossing count gives a product of local exchange weights
times the residual inter-component exchange weight. This is independent of the component
geometry and applies to either exchange statistics. -/
theorem PairingOn.weight_eq_inter_mul_prod_of_crossingCount_eq (s : Statistics)
    {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (inter : ℕ)
    (hcrossing : pairing.crossingCount =
      (∑ B, (localPairing B).crossingCount) + inter) :
    pairing.weight s =
      (s.zetaInt : ℂ) ^ inter * ∏ B, (localPairing B).weight s := by
  classical
  simp only [PairingOn.weight]
  rw [hcrossing, pow_add, ← Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- The exponent-recurrence version of `crossingsWithFirstPair_mod_two`: since the exchange sign
`ζ` squares to `1`, matching parities give matching powers. -/
theorem Pairing.weight_eraseZeroPair (s : Statistics) {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.weight s =
      (s.zetaInt : ℂ) ^ pairing.interveningPositionCount * pairing.eraseZeroPair.weight s := by
  rw [PairingOn.weight, PairingOn.weight, pairing.crossingCount_eraseZeroPair, pow_add, mul_comm]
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
  · simp only [PairingOn.weight]
    rw [crossingCount_pairingAdjacent, crossingCount_pairingCrossing,
      crossingCount_pairingNested]
    simp

end BlochDeDominicis
end Common
end SecondQuantization
