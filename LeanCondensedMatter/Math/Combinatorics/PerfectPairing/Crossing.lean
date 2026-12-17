import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Crossings and crossing counts

Two normalized pairs cross when their endpoints alternate. `OrientedCrosses` selects the
orientation with the left endpoint of the first pair preceding that of the second; `Crosses`
is the symmetric geometric relation. Counting the oriented relation over ordered pairs counts
each geometric crossing once.
-/

namespace Combinatorics

/-- The oriented crossing test `a < c < b < d` for normalized arcs. -/
def OrientedCrosses {α : Type*} [LT α] (left right : α × α) : Prop :=
  left.1 < right.1 ∧ right.1 < left.2 ∧ left.2 < right.2

instance decidableOrientedCrosses {α : Type*} [LT α] [DecidableLT α]
    (left right : α × α) : Decidable (OrientedCrosses left right) :=
  inferInstanceAs (Decidable (
    left.1 < right.1 ∧ right.1 < left.2 ∧ left.2 < right.2))

/-- Geometric crossing of two normalized arcs: their endpoints alternate.
See Chen, Deng, Du, Stanley and Yan, *Crossings and Nestings of Matchings
and Partitions* (2007), https://arxiv.org/abs/math/0501230. -/
def Crosses {α : Type*} [LT α] (left right : α × α) : Prop :=
  OrientedCrosses left right ∨ OrientedCrosses right left

instance decidableCrosses {α : Type*} [LT α] [DecidableLT α]
    (left right : α × α) : Decidable (Crosses left right) :=
  inferInstanceAs (Decidable (OrientedCrosses left right ∨ OrientedCrosses right left))

theorem crosses_comm {α : Type*} [LT α] (left right : α × α) :
    Crosses left right ↔ Crosses right left := or_comm

/-- The two oriented crossing indicators are disjoint, so their sum counts geometric crossings
without double counting. -/
theorem orientedCrossesIndicator_add {α : Type*} [Preorder α] [DecidableLT α]
    (left right : α × α) :
    (if OrientedCrosses left right then (1 : ℕ) else 0) +
      (if OrientedCrosses right left then 1 else 0) =
        (if Crosses left right then 1 else 0) := by
  by_cases hleft : OrientedCrosses left right
  · have hright : ¬ OrientedCrosses right left := fun h => lt_asymm hleft.1 h.1
    simp [Crosses, hleft, hright]
  · simp [Crosses, hleft]

/-- A strictly monotone embedding preserves and reflects the crossing relation. -/
theorem orientedCrosses_map_iff {α β : Type*} [LinearOrder α] [Preorder β]
    (f : α → β) (hf : StrictMono f) (a b c e : α) :
    OrientedCrosses (f a, f b) (f c, f e) ↔ OrientedCrosses (a, b) (c, e) := by
  simp only [OrientedCrosses, hf.lt_iff_lt]

/-- The number of unordered crossing pairs of arcs (`cross(M)` in Eisenkölbl, Ishikawa
and Zeng, https://arxiv.org/abs/1311.6691). This is not the maximum size of a
mutually crossing family (`cr(M)` in Chen et al., https://arxiv.org/abs/math/0501230). -/
def PairingOn.crossingCount {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) : ℕ :=
  ((pairing.pairs.product pairing.pairs).filter fun pairPair =>
    OrientedCrosses pairPair.1 pairPair.2).card

/-- The crossing-weighted sum over all perfect pairings. No involutivity of `ζ` or
symmetry of the ordered pair kernel is assumed. -/
noncomputable def pairingSum {R : Type*} [CommSemiring R] (ζ : R)
    (pv : Fin (2 * n) → Fin (2 * n) → R) : R :=
  ∑ P : Pairing n, P.evaluation (ζ ^ P.crossingCount) pv

/-- `crossingCount` as a `0`-or-`1` sum over all ordered normalized-pair pairs. -/
theorem PairingOn.crossingCount_eq_sum_orientedCrosses {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) :
    pairing.crossingCount =
      ∑ x : pairing.NormalizedPair × pairing.NormalizedPair,
        if OrientedCrosses x.1.1 x.2.1 then 1 else 0 := by
  rw [Fintype.sum_prod_type]
  refine
    (Finset.sum_boole (R := ℕ) (fun x : (α × α) × (α × α) => OrientedCrosses x.1 x.2)
      (pairing.pairs ×ˢ pairing.pairs)).symm.trans ?_
  rw [Finset.sum_product, Finset.sum_subtype pairing.pairs (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Finset.sum_subtype pairing.pairs (fun _ => Iff.rfl)
    (fun q => if OrientedCrosses p.1 q then (1 : ℕ) else 0)

/-- Any equivalence presenting the normalized pairs reindexes the crossing count. -/
theorem PairingOn.crossingCount_eq_sum_sum_orientedCrosses_of_equiv
    {α A : Type*} [Fintype α] [LinearOrder α] [Fintype A]
    (pairing : PairingOn α) (e : A ≃ pairing.NormalizedPair) :
    pairing.crossingCount =
      ∑ p : A, ∑ q : A, if OrientedCrosses (e p).1 (e q).1 then 1 else 0 := by
  rw [pairing.crossingCount_eq_sum_orientedCrosses, Fintype.sum_prod_type, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun p _ => (Equiv.sum_comp e _).symm

/-- Reindex the double crossing sum through a finite presentation of a pairing's normalized
pairs whose endpoints are mapped by a strictly increasing position map. -/
theorem PairingOn.sum_sum_orientedCrosses_map_eq_crossingCount
    {α β A : Type*} [Fintype α] [LinearOrder α] [LinearOrder β] [Fintype A]
    (pairing : PairingOn α) (f : α → β) (hmono : StrictMono f)
    (pairImage : A → β × β) (e : A ≃ pairing.NormalizedPair)
    (himage : ∀ p, pairImage p = (f (e p).1.1, f (e p).1.2)) :
    (∑ p : A, ∑ q : A, if OrientedCrosses (pairImage p) (pairImage q) then 1 else 0) =
      pairing.crossingCount := by
  rw [pairing.crossingCount_eq_sum_sum_orientedCrosses_of_equiv e]
  simp_rw [himage, orientedCrosses_map_iff f hmono]

/-- Summing both crossing orientations counts one crossing indicator for each indexed
pair in the product of the two families. No disjointness or normalization is required;
if the families overlap, a geometric crossing of two arcs may occur more than once. -/
theorem sum_sum_orientedCrosses_add {α A B : Type*}
    [Preorder α] [DecidableLT α] [Fintype A] [Fintype B]
    (left : A → α × α) (right : B → α × α) :
    (∑ p : A, ∑ q : B, if OrientedCrosses (left p) (right q) then 1 else 0) +
      (∑ q : B, ∑ p : A, if OrientedCrosses (right q) (left p) then 1 else 0) =
      ∑ x : A × B, if Crosses (left x.1) (right x.2) then 1 else 0 := by
  classical
  rw [Fintype.sum_prod_type,
    Finset.sum_comm (f := fun q : B => fun p : A =>
      if OrientedCrosses (right q) (left p) then (1 : ℕ) else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun q _ => orientedCrossesIndicator_add _ _

/-- Merely changing the natural-number index of a finite perfect
pairing by equality leaves its geometric crossing count unchanged.  In
particular, casting the pair count during canonical interaction-slot
standardization introduces no extra fermionic crossing sign. -/
theorem Pairing.cast_crossingCount {m n : ℕ} (h : m = n)
    (pairing : Pairing m) :
    (Equiv.cast (congrArg Pairing h) pairing).crossingCount =
      pairing.crossingCount := by
  cases h
  rfl

/-- Increasing relabellings act on both endpoints directly. No normalization or
symmetry of the pair kernel is needed. -/
private def PairingOn.orderedPairEquiv
    {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) : source.NormalizedPair ≃ target.NormalizedPair :=
  (e.prodCongr e).subtypeEquiv fun pr =>
    (source.mem_pairs_map_iff target (OrderEmbedding.ofStrictMono e hmono)
      hpartner pr.1 pr.2).symm

/-- An order-preserving equivalence that intertwines the **actual**
perfect-pairing partners preserves the geometric crossing count exactly.
The induced map on normalized pairs cannot exchange their endpoints,
so the proof does not assume any symmetry of oriented contractions. -/
theorem PairingOn.crossingCount_eq_of_partnerEquiv_strictMono
    {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) :
    source.crossingCount = target.crossingCount := by
  let pairEquiv := source.orderedPairEquiv target e hpartner hmono
  rw [target.crossingCount_eq_sum_sum_orientedCrosses_of_equiv pairEquiv]
  exact (source.sum_sum_orientedCrosses_map_eq_crossingCount e hmono
    (fun p => (pairEquiv p).1) (Equiv.refl _) (fun _ => rfl)).symm

/-- An order-preserving equivalence intertwining partners preserves a crossing-weighted
evaluation with the target kernel pulled back to the source. No condition on the weight base
is needed. -/
theorem PairingOn.evaluation_pow_crossingCount_eq_of_partnerEquiv_strictMono
    {R : Type*} [CommMonoid R] (ζ : R) {α β : Type*} [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) (value : β → β → R) :
    source.evaluation (ζ ^ source.crossingCount) (fun a b => value (e a) (e b)) =
      target.evaluation (ζ ^ target.crossingCount) value := by
  unfold PairingOn.evaluation
  rw [source.crossingCount_eq_of_partnerEquiv_strictMono target e hpartner hmono,
    ← source.prod_normalizedPair_eq_prod_pairs (fun a b => value (e a) (e b)),
    ← target.prod_normalizedPair_eq_prod_pairs value]
  exact congrArg (ζ ^ target.crossingCount * ·)
    ((source.orderedPairEquiv target e hpartner hmono).prod_comp
      (fun pr => value pr.1.1 pr.1.2))

/-- Transport along the inverse of an increasing equivalence preserves the
crossing-weighted evaluation, with the kernel pulled back along the equivalence. -/
theorem PairingOn.evaluation_pow_crossingCount_transport_eq_of_strictMono
    {R α β : Type*} [CommMonoid R] [Fintype α] [LinearOrder α]
    [Fintype β] [LinearOrder β]
    (ζ : R) (P : PairingOn α) (e : α ≃ β) (hmono : StrictMono e)
    (value : β → β → R) :
    (P.transport e.symm).evaluation (ζ ^ (P.transport e.symm).crossingCount) value =
      P.evaluation (ζ ^ P.crossingCount) (fun a b => value (e a) (e b)) := by
  symm
  apply P.evaluation_pow_crossingCount_eq_of_partnerEquiv_strictMono
    ζ (P.transport e.symm) e _ hmono value
  intro p
  rw [PairingOn.transport_partner, Equiv.symm_symm, Equiv.symm_apply_apply]

/-- The number of pairs crossing `firstPair`. -/
def Pairing.crossingsWithFirstPair {n : ℕ} (pairing : Pairing (n + 1)) : ℕ :=
  (pairing.pairs.filter fun p => OrientedCrosses pairing.firstPair p).card

theorem not_orientedCrosses_self {α : Type*} [Preorder α] (p : α × α) : ¬ OrientedCrosses p p := by
  rintro ⟨h, -, -⟩
  exact absurd h (lt_irrefl _)

end Combinatorics
