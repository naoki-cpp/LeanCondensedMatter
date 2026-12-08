import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics
import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentCrossing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.ComponentDecomposition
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
  apply pow_eq_pow_of_modEq (n := 2) h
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

/-- The signed evaluation of two independently paired sectors factorizes into their
local evaluations and the right-before-left ambient position-shuffle sign.
Both local position embeddings must preserve order, so kernel locality can be
stated directly on the embedded endpoints of each normalized local pair.
No symmetry of pair kernels under endpoint exchange is used. -/
theorem PairingOn.evaluation_ofSplit_eq_positionInversions_mul (s : Statistics)
    {α β γ : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    [Fintype γ] [LinearOrder γ] (e : α ⊕ β ≃ γ)
    (left : PairingOn α) (right : PairingOn β)
    (value : γ → γ → ℂ)
    (leftValue : α → α → ℂ)
    (rightValue : β → β → ℂ)
    (hleftMono : StrictMono (fun i : α => e (Sum.inl i)))
    (hrightMono : StrictMono (fun j : β => e (Sum.inr j)))
    (hleft : ∀ pr : left.NormalizedPair,
      value (e (Sum.inl pr.1.1)) (e (Sum.inl pr.1.2)) =
      leftValue pr.1.1 pr.1.2)
    (hright : ∀ pr : right.NormalizedPair,
      value (e (Sum.inr pr.1.1)) (e (Sum.inr pr.1.2)) =
      rightValue pr.1.1 pr.1.2) :
    (PairingOn.ofSplit e left right).evaluation
        (PairingOn.weight s (PairingOn.ofSplit e left right)) value =
      (s.zetaInt : ℂ) ^
        (∑ i : α, ∑ j : β,
          if e (Sum.inr j) < e (Sum.inl i) then 1 else 0) *
        (left.evaluation (left.weight s) leftValue *
          right.evaluation (right.weight s) rightValue) := by
  let emb := PairingOn.ofSplitNormalizedPairEquiv e left right
  have hleftPair (p : left.NormalizedPair) :
      (emb (Sum.inl p)).1 = (e (Sum.inl p.1.1), e (Sum.inl p.1.2)) :=
    PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
      (Sum.inl p) (hleftMono (left.pairs_normalized p.2))
  have hrightPair (q : right.NormalizedPair) :
      (emb (Sum.inr q)).1 = (e (Sum.inr q.1.1), e (Sum.inr q.1.2)) :=
    PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
      (Sum.inr q) (hrightMono (right.pairs_normalized q.2))
  have hpar := (PairingOn.ofSplit e left right).crossingCount_mod_two_eq_local_add_positionInversions
    left right emb (fun i => e (Sum.inl i)) (fun j => e (Sum.inr j))
    hleftMono hrightMono hleftPair hrightPair
  have hprod := (PairingOn.ofSplit e left right).prod_pairs_eq_prod_of_equiv
    emb value
    (Sum.elim (fun p => leftValue p.1.1 p.1.2) (fun q => rightValue q.1.1 q.1.2))
    (fun pr => by
      cases pr with
      | inl p => rw [hleftPair p]; exact hleft p
      | inr q => rw [hrightPair q]; exact hright q)
  rw [Fintype.prod_sum_type] at hprod
  simp only [PairingOn.evaluation, PairingOn.weight]
  rw [zetaInt_pow_eq_of_mod_two_eq s hpar, pow_add, pow_add,
    hprod.trans (congrArg₂ (· * ·)
      (left.prod_normalizedPair_eq_prod_pairs leftValue)
      (right.prod_normalizedPair_eq_prod_pairs rightValue))]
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

/-- Inter-component position inversions cancel the exchange weight of a
component-local pairing evaluation. The ordered leg types may depend on the
component; no flattened position enumeration or uniform vertex arity is needed. -/
theorem PairingOn.evaluation_mul_positionInversions_eq_prod_components
    (s : Statistics) {ι α κ : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    [LinearOrder κ] {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (e : (Σ B, (localPairing B).NormalizedPair) ≃ pairing.NormalizedPair)
    (position : ∀ B, δ B → α) (hmono : ∀ B, StrictMono (position B))
    (hpair : ∀ B (pr : (localPairing B).NormalizedPair),
      (e ⟨B, pr⟩).1 = (position B pr.1.1, position B pr.1.2))
    (order : ι → κ) (horder : Function.Injective order)
    (value : α → α → ℂ) (localValue : ∀ B, δ B → δ B → ℂ)
    (hvalue : ∀ B pr, value (e ⟨B, pr⟩).1.1 (e ⟨B, pr⟩).1.2 =
      localValue B pr.1.1 pr.1.2) :
    (s.zetaInt : ℂ) ^
        (∑ BC ∈ (Finset.univ : Finset ι).offDiag,
          if order BC.1 < order BC.2 then
            ∑ p : δ BC.1, ∑ q : δ BC.2, if position BC.2 q < position BC.1 p then 1 else 0
          else 0) *
      pairing.evaluation (pairing.weight s) value =
        ∏ B, (localPairing B).evaluation ((localPairing B).weight s) (localValue B) := by
  classical
  have hpar := pairing.interComponentCrossingCount_mod_two_eq_orderedPositionInversions
    e (fun B => (localPairing B).pairEndpointEquiv) position
    (fun B pr => Or.inl (by simpa using hpair B pr)) order horder
  have heval := pairing.evaluation_eq_mul_prod_components localPairing e (pairing.weight s)
    ((s.zetaInt : ℂ) ^ pairing.interComponentCrossingCount e)
    (fun B => (localPairing B).weight s) value localValue
    (PairingOn.weight_eq_inter_mul_prod_of_crossingCount_eq s pairing localPairing _
      (pairing.crossingCount_eq_sum_localCrossingCount_add_inter localPairing e position hmono hpair))
    hvalue
  rw [zetaInt_pow_eq_of_mod_two_eq s hpar] at heval
  rw [heval, ← mul_assoc, ← mul_pow]
  have hs : (s.zetaInt : ℂ) * (s.zetaInt : ℂ) = 1 := by
    exact_mod_cast s.zeta_sq
  rw [hs, one_pow, one_mul]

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
