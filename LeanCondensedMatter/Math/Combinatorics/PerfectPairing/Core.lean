import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sets
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Hom.Basic

set_option linter.style.header false

/-!
# Perfect pairings on arbitrary types and ordered finite positions

`PairingOn α` bundles a fixed-point-free involution on an arbitrary type `α`.
`Pairing n` is its ordered finite specialization to `Fin (2 * n)`, where the linear order supports
crossings and recursive finite combinatorics. Normalized pairs are available on any finite
linear order.

Mathlib supplies finite permutations but no naturally suitable bundled fixed-point-free involution
for this use. The finite specialization enumerates permutations of `Fin (2 * n)` and filters the
valid ones, while the generic bundle remains independent of finiteness and ordering.

Pairings can be transported along arbitrary equivalences and assembled over disjoint sums.
Order-dependent quantities must be recomputed after arbitrary transport.

`PairingOn.pairs` normalizes each finite ordered partner orbit to `(a, b)` with `a < b`, one per
orbit. The endpoint equivalence identifies normalized pairs times `Fin 2` with the ambient
positions. It transports normalized pairs along partner-preserving maps and reindexes products
and evaluations over component families.
-/

namespace Combinatorics

/-- A permutation represents pairing data when it is involutive and has no fixed point. -/
def IsPairing {α : Type*} (partner : Equiv.Perm α) : Prop :=
  Function.Involutive partner ∧ ∀ i, partner i ≠ i

instance decidableIsPairing {α : Type*} [Fintype α] [DecidableEq α]
    (partner : Equiv.Perm α) : Decidable (IsPairing partner) :=
  inferInstanceAs (Decidable (
    (∀ i, partner (partner i) = i) ∧ ∀ i, partner i ≠ i))

/-- A perfect pairing on an arbitrary type: a fixed-point-free involutive permutation. -/
structure PairingOn (α : Type*) where
  /-- The fixed-point-free involution sending each element to its paired partner. -/
  partner : Equiv.Perm α
  partner_involutive : Function.Involutive partner
  partner_ne : ∀ i, partner i ≠ i

/-- A perfect pairing of the ordered positions `Fin (2 * n)`. The finite specialization supports first-pair recursion and position-indexed permutation signs. -/
abbrev Pairing (n : ℕ) := PairingOn (Fin (2 * n))

/-- The internal equivalence used to enumerate finite `PairingOn` values through permutations. -/
private def pairingOnEquivSubtype (α : Type*) :
    PairingOn α ≃ {partner : Equiv.Perm α // IsPairing partner} where
  toFun pairing :=
    ⟨pairing.partner, pairing.partner_involutive, pairing.partner_ne⟩
  invFun pairing :=
    { partner := pairing.1
      partner_involutive := pairing.2.1
      partner_ne := pairing.2.2 }
  left_inv pairing := by
    cases pairing
    rfl
  right_inv pairing := Subtype.ext rfl

instance {α : Type*} [Fintype α] [DecidableEq α] : Fintype (PairingOn α) :=
  Fintype.ofEquiv {partner : Equiv.Perm α // IsPairing partner}
    (pairingOnEquivSubtype α).symm

instance {α : Type*} [Fintype α] [DecidableEq α] : DecidableEq (PairingOn α) :=
  Equiv.decidableEq (pairingOnEquivSubtype α)

@[ext]
theorem PairingOn.ext {α : Type*} {left right : PairingOn α}
    (h : left.partner = right.partner) : left = right := by
  cases left
  cases right
  cases h
  rfl

@[simp]
theorem PairingOn.partner_partner {α : Type*} (pairing : PairingOn α) (i : α) :
    pairing.partner (pairing.partner i) = i :=
  pairing.partner_involutive i

/-- Construct a pairing bundle from an internally checked fixed-point-free involution. -/
def PairingOn.ofPartner {α : Type*} (partner : Equiv.Perm α) (hpartner : IsPairing partner) :
    PairingOn α where
  partner := partner
  partner_involutive := hpartner.1
  partner_ne := hpartner.2

/-- Pair corresponding elements of two copies of an arbitrary type. -/
def PairingOn.sumSwap (α : Type*) : PairingOn (α ⊕ α) :=
  PairingOn.ofPartner (Equiv.sumComm α α) (by
    constructor
    · rintro (i | i) <;> rfl
    · rintro (i | i) <;> simp)

/-- The disjoint sum of two pairings. -/
def PairingOn.sumCongr {α β : Type*} (left : PairingOn α) (right : PairingOn β) :
    PairingOn (α ⊕ β) :=
  PairingOn.ofPartner (Equiv.sumCongr left.partner right.partner) (by
    constructor
    · rintro (x | x)
      · exact congrArg Sum.inl (left.partner_involutive x)
      · exact congrArg Sum.inr (right.partner_involutive x)
    · rintro (x | x)
      · exact fun h => left.partner_ne x (Sum.inl.inj h)
      · exact fun h => right.partner_ne x (Sum.inr.inj h))

@[simp]
theorem PairingOn.sumCongr_partner_inl {α β : Type*}
    (left : PairingOn α) (right : PairingOn β) (x : α) :
    (left.sumCongr right).partner (Sum.inl x) = Sum.inl (left.partner x) := by
  rfl

@[simp]
theorem PairingOn.sumCongr_partner_inr {α β : Type*}
    (left : PairingOn α) (right : PairingOn β) (x : β) :
    (left.sumCongr right).partner (Sum.inr x) = Sum.inr (right.partner x) := by
  rfl

/-- The dependent sum of a family of pairings. -/
def PairingOn.sigmaCongrRight {ι : Type*} {β : ι → Type*}
    (F : ∀ i, PairingOn (β i)) : PairingOn (Σ i, β i) :=
  PairingOn.ofPartner (Equiv.sigmaCongrRight fun i => (F i).partner) (by
    constructor
    · rintro ⟨i, x⟩
      simp [(F i).partner_involutive x]
    · rintro ⟨i, x⟩
      simp only [Equiv.sigmaCongrRight_apply, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and]
      exact (F i).partner_ne x)

@[simp]
theorem PairingOn.sigmaCongrRight_partner {ι : Type*} {β : ι → Type*}
    (F : ∀ i, PairingOn (β i)) (i : ι) (x : β i) :
    (PairingOn.sigmaCongrRight F).partner ⟨i, x⟩ = ⟨i, (F i).partner x⟩ := by
  rfl

/-- Transport a pairing along an ambient equivalence `e`, where `e` maps new positions to old
positions. -/
def PairingOn.transport {α β : Type*} (P : PairingOn β) (e : α ≃ β) : PairingOn α :=
  PairingOn.ofPartner (e.symm.permCongr P.partner) (by
    constructor
    · intro x
      simp [Equiv.permCongr_apply, P.partner_involutive (e x)]
    · intro x hx
      rw [Equiv.permCongr_apply] at hx
      apply P.partner_ne (e x)
      apply e.symm.injective
      simpa using hx)

@[simp]
theorem PairingOn.transport_partner {α β : Type*} (P : PairingOn β)
    (e : α ≃ β) (i : α) :
    (P.transport e).partner i = e.symm (P.partner (e i)) := by
  change (e.symm.permCongr P.partner) i = _
  rw [Equiv.permCongr_apply]
  rfl

/-- Casting a pair count is transport along the induced equality of flattened positions. -/
theorem Pairing.cast_eq_transport {m n : ℕ} (h : m = n) (P : Pairing m) :
    Equiv.cast (congrArg Pairing h) P =
      P.transport (finCongr (congrArg (fun k : ℕ => 2 * k) h)).symm := by
  subst n
  apply PairingOn.ext
  apply Equiv.ext
  intro p
  rw [PairingOn.transport_partner]
  rfl

@[simp]
theorem PairingOn.transport_symm_transport {α β : Type*} (P : PairingOn β)
    (e : α ≃ β) :
    (P.transport e).transport e.symm = P := by
  ext i
  simp

/-- Transport is an equivalence between perfect pairings on equivalent position types. -/
def PairingOn.transportEquiv {α β : Type*} (e : α ≃ β) : PairingOn β ≃ PairingOn α where
  toFun P := P.transport e
  invFun P := P.transport e.symm
  left_inv P := P.transport_symm_transport e
  right_inv P := P.transport_symm_transport e.symm

theorem PairingOn.transport_trans {α β γ : Type*} (P : PairingOn γ)
    (e : β ≃ γ) (f : α ≃ β) :
    (P.transport e).transport f = P.transport (f.trans e) := by
  ext i
  simp

/-- Conjugating each local perfect pairing by its own slot equivalence
commutes with assembling the complete independent block pairing. -/
theorem PairingOn.sigmaCongrRight_transport
    {ι : Type*} {β γ : ι → Type*}
    (P : ∀ i, PairingOn (β i))
    (e : ∀ i, β i ≃ γ i) :
    PairingOn.sigmaCongrRight
        (fun i => (P i).transport (e i).symm) =
      (PairingOn.sigmaCongrRight P).transport
        (Equiv.sigmaCongrRight e).symm := by
  apply PairingOn.ext
  apply Equiv.ext
  rintro ⟨i, x⟩
  have hsymm :
      (Equiv.sigmaCongrRight e).symm ⟨i, x⟩ =
        ⟨i, (e i).symm x⟩ := by
    apply (Equiv.sigmaCongrRight e).injective
    simp only [Equiv.apply_symm_apply, Equiv.sigmaCongrRight_apply]
  simp [PairingOn.transport_partner,
    PairingOn.sigmaCongrRight_partner, hsymm]

/-- Transporting independent fiber pairings to an ambient type preserves the fiber index
of each partner. -/
theorem PairingOn.sigmaCongrRight_transport_partner_fst
    {α ι : Type*} {β : ι → Type*}
    (P : ∀ i, PairingOn (β i)) (e : α ≃ (Σ i, β i)) (x : α) :
    (e (((PairingOn.sigmaCongrRight P).transport e).partner x)).1 = (e x).1 := by
  rw [PairingOn.transport_partner, Equiv.apply_symm_apply]
  cases h : e x with
  | mk i y =>
    simp only [PairingOn.sigmaCongrRight_partner]

/-- The normalized ordered pairs `(i, partner i)` with `i < partner i`, one per partner orbit. -/
def PairingOn.pairs {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α) :
    Finset (α × α) :=
  ((Finset.univ : Finset α).filter fun i => i < pairing.partner i).image fun i =>
    (i, pairing.partner i)

/-- Membership in `pairs` is characterized entirely through the stable `partner` interface. -/
theorem PairingOn.mem_pairs_iff {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) (i j : α) :
    (i, j) ∈ pairing.pairs ↔ i < j ∧ pairing.partner i = j := by
  simp only [PairingOn.pairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hpair⟩
    have hki : k = i := congrArg Prod.fst hpair
    subst k
    have hp : pairing.partner i = j := congrArg Prod.snd hpair
    exact ⟨by simpa [hp] using hk, hp⟩
  · rintro ⟨hij, hp⟩
    refine ⟨i, ?_, ?_⟩
    · simpa [hp] using hij
    · simp [hp]

/-- If an order embedding intertwines two pairing partner maps, mapping both endpoints preserves and
reflects normalized pair membership. -/
theorem PairingOn.mem_pairs_map_iff {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (small : PairingOn α) (big : PairingOn β)
    (e : α ↪o β)
    (hpartner : ∀ i, big.partner (e i) = e (small.partner i))
    (a b : α) :
    (e a, e b) ∈ big.pairs ↔ (a, b) ∈ small.pairs := by
  rw [PairingOn.mem_pairs_iff, PairingOn.mem_pairs_iff, e.lt_iff_lt, hpartner,
    e.injective.eq_iff]

/-- Every pair emitted by `PairingOn.pairs` is normalized. -/
theorem PairingOn.pairs_normalized {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) {pair : α × α} (hpair : pair ∈ pairing.pairs) :
    pair.1 < pair.2 := by
  exact ((pairing.mem_pairs_iff pair.1 pair.2).1 hpair).1

open scoped BigOperators

/-- Evaluate a perfect pairing from a global scalar weight and a scalar kernel on its pair
endpoints. -/
def PairingOn.evaluation {R α : Type*} [CommMonoid R] [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) (weight : R) (pairValue : α → α → R) : R :=
  weight * ∏ pr ∈ pairing.pairs, pairValue pr.1 pr.2

/-- The pair containing position `0`, i.e. `(0, partner 0)`. -/
def Pairing.firstPair {n : ℕ} (pairing : Pairing (n + 1)) :
    Fin (2 * (n + 1)) × Fin (2 * (n + 1)) :=
  (0, pairing.partner 0)

theorem Pairing.firstPair_mem_pairs {n : ℕ} (pairing : Pairing (n + 1)) :
    pairing.firstPair ∈ pairing.pairs := by
  apply (pairing.mem_pairs_iff 0 (pairing.partner 0)).2
  exact ⟨lt_of_le_of_ne (Fin.zero_le _) (Ne.symm (pairing.partner_ne 0)), rfl⟩

/-- Pairing transport along an equality cast is only a change in the
dependent pair-count index; it does not change any Wick partners. -/
theorem Pairing.heq_of_finCongr_transport
    {a b : ℕ} (h : a = b) (P : Pairing a)
    (Q : Pairing b)
    (hpair : P.transport
      (finCongr (congrArg (fun k : ℕ => 2 * k) h)).symm = Q) :
    HEq P Q := by
  rw [← Pairing.cast_eq_transport h P] at hpair
  cases h
  exact heq_of_eq hpair

section PairEndpoints

/-- A normalized pair belonging to a fixed pairing. -/
abbrev PairingOn.NormalizedPair {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) :=
  {pair : α × α // pair ∈ pairing.pairs}

/-- The product over the normalized-pair type equals the product over the underlying finset. -/
theorem PairingOn.prod_normalizedPair_eq_prod_pairs {α R : Type*}
    [Fintype α] [LinearOrder α] [CommMonoid R] (pairing : PairingOn α)
    (value : α → α → R) :
    (∏ pr : pairing.NormalizedPair, value pr.1.1 pr.1.2) =
      ∏ pr ∈ pairing.pairs, value pr.1 pr.2 :=
  (Finset.prod_subtype pairing.pairs (fun _ => Iff.rfl)
    (fun pr => value pr.1 pr.2)).symm

/-- Reindex the product over a pairing's normalized pairs through any finite presentation
of those pairs, using the corresponding local values. -/
theorem PairingOn.prod_pairs_eq_prod_of_equiv {α A R : Type*}
    [Fintype α] [LinearOrder α] [Fintype A] [CommMonoid R] (pairing : PairingOn α)
    (e : A ≃ pairing.NormalizedPair) (value : α → α → R)
    (f : A → R) (hvalue : ∀ a, value (e a).1.1 (e a).1.2 = f a) :
    (∏ pr ∈ pairing.pairs, value pr.1 pr.2) = ∏ a, f a := by
  classical
  rw [← pairing.prod_normalizedPair_eq_prod_pairs value]
  exact (Fintype.prod_equiv e f (fun pr => value pr.1.1 pr.1.2)
    (fun x => (hvalue x).symm)).symm

/-- Select endpoint `0` or endpoint `1` of an ordered pair. -/
def pairEndpointAt {α : Type*} (pair : α × α) (k : Fin 2) : α :=
  if k = 0 then pair.1 else pair.2

@[simp]
theorem pairEndpointAt_zero {α : Type*} (p : α × α) :
    pairEndpointAt p 0 = p.1 := by
  simp [pairEndpointAt]

@[simp]
theorem pairEndpointAt_one {α : Type*} (p : α × α) :
    pairEndpointAt p 1 = p.2 := by
  simp [pairEndpointAt]

/-- The two endpoints of all normalized pairs are equivalent to the ambient paired positions. -/
noncomputable def PairingOn.pairEndpointEquiv {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) : pairing.NormalizedPair × Fin 2 ≃ α := by
  classical
  let inverse : α → pairing.NormalizedPair × Fin 2 := fun i => by
    by_cases h : i < pairing.partner i
    · exact (⟨(i, pairing.partner i),
        (pairing.mem_pairs_iff i (pairing.partner i)).2 ⟨h, rfl⟩⟩, 0)
    · exact (⟨(pairing.partner i, i),
        (pairing.mem_pairs_iff (pairing.partner i) i).2
          ⟨lt_of_le_of_ne (le_of_not_gt h) (pairing.partner_ne i),
            pairing.partner_partner i⟩⟩, 1)
  refine
    { toFun := fun x => pairEndpointAt x.1.1 x.2
      invFun := inverse
      left_inv := ?_
      right_inv := ?_ }
  · rintro ⟨⟨⟨a, b⟩, hab⟩, k⟩
    have hpair := (pairing.mem_pairs_iff a b).1 hab
    have hablt : a < b := hpair.1
    have hpartnera : pairing.partner a = b := hpair.2
    have hpartnerb : pairing.partner b = a := by
      rw [← hpartnera, pairing.partner_partner]
    fin_cases k
    · simp [inverse, pairEndpointAt, hablt, hpartnera]
    · have hba : ¬ b < a := not_lt_of_ge (le_of_lt hablt)
      simp [inverse, pairEndpointAt, hba, hpartnerb]
  · intro i
    by_cases h : i < pairing.partner i <;> simp [inverse, pairEndpointAt, h]

@[simp]
theorem PairingOn.pairEndpointEquiv_apply {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α)
    (x : pairing.NormalizedPair × Fin 2) :
    pairing.pairEndpointEquiv x = pairEndpointAt x.1.1 x.2 :=
  rfl

/-- The normalized endpoint equivalence counts each pair exactly twice. -/
theorem PairingOn.card_eq_two_mul_card_normalizedPair {α : Type*} [Fintype α] [LinearOrder α]
    (pairing : PairingOn α) : Fintype.card α = 2 * Fintype.card pairing.NormalizedPair := by
  simpa only [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] using
    (Fintype.card_congr pairing.pairEndpointEquiv).symm

private theorem PairingOn.pairEndpointEquiv_symm_pair_eq_or_swap
    {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (x y : α) (hpartner : pairing.partner x = y) :
    (pairing.pairEndpointEquiv.symm x).1.1 = (x, y) ∨
      (pairing.pairEndpointEquiv.symm x).1.1 = (y, x) := by
  classical
  by_cases horder : x < y <;>
    simp [PairingOn.pairEndpointEquiv, hpartner, horder]

/-- Transport an abstract family of paired endpoint fibers to the normalized pairs of `pairing`.

The source type `A` need not itself be a `Pairing`. The endpoint equivalence exhausts the ambient
positions, and the partner of transported endpoint zero is transported endpoint one. The inverse
reads the source pair index of the first normalized endpoint. -/
noncomputable def PairingOn.normalizedPairEquivOfEndpointEquiv
    {A α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (E : A × Fin 2 ≃ α)
    (hpartner : ∀ a : A,
      pairing.partner (E (a, 0)) = E (a, 1)) :
    A ≃ pairing.NormalizedPair := by
  refine {
    toFun := fun a => (pairing.pairEndpointEquiv.symm (E (a, 0))).1
    invFun := fun pr => (E.symm pr.1.1).1
    left_inv := ?_
    right_inv := ?_ }
  · intro a
    change (E.symm (pairing.pairEndpointEquiv.symm (E (a, 0))).1.1.1).1 = a
    rcases pairing.pairEndpointEquiv_symm_pair_eq_or_swap
        (E (a, 0)) (E (a, 1)) (hpartner a) with h | h <;>
      rw [congrArg Prod.fst h, Equiv.symm_apply_apply]
  · intro pr
    obtain ⟨⟨a, k⟩, hk⟩ := E.surjective pr.1.1
    change (pairing.pairEndpointEquiv.symm (E ((E.symm pr.1.1).1, 0))).1 = pr
    rw [← hk, Equiv.symm_apply_apply]
    fin_cases k
    · change E (a, 0) = pr.1.1 at hk
      rw [hk]
      exact congrArg Prod.fst (pairing.pairEndpointEquiv.left_inv (pr, 0))
    · change E (a, 1) = pr.1.1 at hk
      have hfirst : E (a, 0) = pr.1.2 := by
        simpa only [pairing.partner_partner, hk,
          ((pairing.mem_pairs_iff pr.1.1 pr.1.2).1 pr.2).2] using
          congrArg pairing.partner (hpartner a)
      rw [hfirst]
      exact congrArg Prod.fst (pairing.pairEndpointEquiv.left_inv (pr, 1))

/-- The induced normalized-pair equivalence preserves transported endpoints up to their order. -/
theorem PairingOn.normalizedPairEquivOfEndpointEquiv_pair_eq_or_swap
    {A α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (E : A × Fin 2 ≃ α)
    (hpartner : ∀ a : A, pairing.partner (E (a, 0)) = E (a, 1)) (a : A) :
    (pairing.normalizedPairEquivOfEndpointEquiv E hpartner a).1 =
        (E (a, 0), E (a, 1)) ∨
      (pairing.normalizedPairEquivOfEndpointEquiv E hpartner a).1 =
        (E (a, 1), E (a, 0)) :=
  pairing.pairEndpointEquiv_symm_pair_eq_or_swap (E (a, 0)) (E (a, 1)) (hpartner a)

/-- A partner-intertwining map sends the endpoints of a normalized pair to partnered positions. -/
theorem PairingOn.partner_map_normalizedPair {α β : Type*} [Fintype α] [LinearOrder α]
    (source : PairingOn α) (target : PairingOn β) (f : α → β)
    (hpartner : ∀ i, target.partner (f i) = f (source.partner i))
    (pr : source.NormalizedPair) : target.partner (f pr.1.1) = f pr.1.2 := by
  rw [hpartner, ((source.mem_pairs_iff pr.1.1 pr.1.2).1 pr.2).2]

/-- A partner-intertwining equivalence of positions induces an equivalence of normalized pairs.
The order of pair endpoints may be reversed by the position map. -/
noncomputable def PairingOn.normalizedPairEquivOfPartnerEquiv
    {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p)) :
    source.NormalizedPair ≃ target.NormalizedPair :=
  target.normalizedPairEquivOfEndpointEquiv (source.pairEndpointEquiv.trans e)
    (source.partner_map_normalizedPair target e hpartner)

/-- If the transported endpoint order is already increasing, normalization does not swap the two
endpoints. -/
theorem PairingOn.normalizedPairEquivOfEndpointEquiv_pair_eq_of_lt
    {A α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (E : A × Fin 2 ≃ α)
    (hpartner : ∀ a : A,
      pairing.partner (E (a, 0)) = E (a, 1))
    (a : A)
    (horder : E (a, 0) < E (a, 1)) :
    (pairing.normalizedPairEquivOfEndpointEquiv E hpartner a).1 =
      (E (a, 0), E (a, 1)) := by
  let pr : pairing.NormalizedPair :=
    ⟨(E (a, 0), E (a, 1)), (pairing.mem_pairs_iff _ _).2 ⟨horder, hpartner a⟩⟩
  exact congrArg (fun p : pairing.NormalizedPair × Fin 2 => p.1.1)
    (pairing.pairEndpointEquiv.left_inv (pr, 0))

/-- An order-preserving equivalence of paired positions transports each
**normalized pair with its two endpoints in their original order**.
Unlike a general partner-intertwining equivalence, no endpoint swap is
needed. This is the common bridge for crossing-sign and oriented-kernel
preservation. -/
theorem PairingOn.normalizedPairEquivOfPartnerEquiv_apply_of_strictMono
    {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (source : PairingOn α) (target : PairingOn β) (e : α ≃ β)
    (hpartner : ∀ p, target.partner (e p) = e (source.partner p))
    (hmono : StrictMono e) (pr : source.NormalizedPair) :
    (source.normalizedPairEquivOfPartnerEquiv target e hpartner pr).1 =
      (e pr.1.1, e pr.1.2) := by
  exact target.normalizedPairEquivOfEndpointEquiv_pair_eq_of_lt
    (source.pairEndpointEquiv.trans e) (source.partner_map_normalizedPair target e hpartner) pr
    (hmono (source.pairs_normalized pr.2))

/-- Endpoints selected from distinct normalized pairs are distinct. -/
theorem PairingOn.pairEndpoint_ne_of_normalizedPair_ne {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (p q : pairing.NormalizedPair) (hpq : p ≠ q) (i j : Fin 2) :
    pairEndpointAt p.1 i ≠ pairEndpointAt q.1 j := by
  intro h
  have hargs : (p, i) = (q, j) :=
    pairing.pairEndpointEquiv.injective (by
      simpa only [pairing.pairEndpointEquiv_apply] using h)
  exact hpq (congrArg Prod.fst hargs)

/-- A partner-intertwining order embedding sends normalized pairs injectively to normalized pairs. -/
noncomputable def PairingOn.normalizedPairEmbedding {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (small : PairingOn α) (big : PairingOn β) (e : α ↪o β)
    (hpartner : ∀ i, big.partner (e i) = e (small.partner i)) :
    small.NormalizedPair ↪ big.NormalizedPair :=
  (e.toEmbedding.prodMap e.toEmbedding).subtypeMap
    (fun {pr} hpr => (small.mem_pairs_map_iff big e hpartner pr.1 pr.2).2 hpr)

/-- A normalized pair whose first endpoint lies in the range of a partner-preserving
order embedding comes from a unique local normalized pair. This is the image
characterization of the pairing restriction, without a cardinality argument. -/
theorem PairingOn.exists_normalizedPairEmbedding_eq_of_firstEndpoint
    {α β : Type*}
    [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    (small : PairingOn α) (big : PairingOn β) (e : α ↪o β)
    (hpartner : ∀ i, big.partner (e i) = e (small.partner i))
    (pr : big.NormalizedPair)
    (hfirst : ∃ i, e i = pr.1.1) :
    ∃ q : small.NormalizedPair,
      small.normalizedPairEmbedding big e hpartner q = pr := by
  obtain ⟨a, ha⟩ := hfirst
  have hpr := (big.mem_pairs_iff pr.1.1 pr.1.2).mp pr.2
  have hb : e (small.partner a) = pr.1.2 := by
    rw [← hpartner, ha, hpr.2]
  have hmem : (a, small.partner a) ∈ small.pairs := by
    rw [← small.mem_pairs_map_iff big e hpartner, ha, hb]
    exact pr.2
  refine ⟨⟨(a, small.partner a), hmem⟩, ?_⟩
  apply Subtype.ext
  exact Prod.ext ha hb

section ComponentDecomposition

variable {ι α : Type*} {β : ι → Type*}
  [Fintype α] [LinearOrder α] [∀ B, Fintype (β B)] [∀ B, LinearOrder (β B)]

private noncomputable def PairingOn.componentPairEndpointEquiv
    (componentPairing : ∀ B, PairingOn (β B)) (positionEquiv : (Σ B, β B) ≃ α) :
    (Σ B, (componentPairing B).NormalizedPair) × Fin 2 ≃ α :=
  ((Equiv.sigmaProdDistrib (fun B => (componentPairing B).NormalizedPair) (Fin 2)).trans
    (Equiv.sigmaCongrRight fun B => (componentPairing B).pairEndpointEquiv)).trans positionEquiv

/-- Component-local normalized pairs are equivalent to the normalized pairs of a global pairing
when the component position fibers partition the ambient positions and intertwine partner maps. -/
noncomputable def PairingOn.normalizedPairSigmaEquiv
    (global : PairingOn α) (componentPairing : ∀ B, PairingOn (β B))
    (positionEquiv : (Σ B, β B) ≃ α)
    (hpartner : ∀ B p,
      global.partner (positionEquiv ⟨B, p⟩) =
        positionEquiv ⟨B, (componentPairing B).partner p⟩) :
    (Σ B, (componentPairing B).NormalizedPair) ≃ global.NormalizedPair :=
  global.normalizedPairEquivOfEndpointEquiv
    (PairingOn.componentPairEndpointEquiv componentPairing positionEquiv)
    (fun ⟨B, pr⟩ => (componentPairing B).partner_map_normalizedPair global
      (fun p => positionEquiv ⟨B, p⟩) (hpartner B) pr)

/-- If each component position map is strictly monotone, the component-pair equivalence preserves
normalized endpoint order exactly. -/
theorem PairingOn.normalizedPairSigmaEquiv_apply_of_strictMono
    (global : PairingOn α) (componentPairing : ∀ B, PairingOn (β B))
    (positionEquiv : (Σ B, β B) ≃ α)
    (hpartner : ∀ B p,
      global.partner (positionEquiv ⟨B, p⟩) =
        positionEquiv ⟨B, (componentPairing B).partner p⟩)
    (hmono : ∀ B, StrictMono (fun p => positionEquiv ⟨B, p⟩))
    (B : ι) (pr : (componentPairing B).NormalizedPair) :
    (global.normalizedPairSigmaEquiv componentPairing positionEquiv hpartner ⟨B, pr⟩).1 =
      (positionEquiv ⟨B, pr.1.1⟩, positionEquiv ⟨B, pr.1.2⟩) := by
  unfold PairingOn.normalizedPairSigmaEquiv
  exact global.normalizedPairEquivOfEndpointEquiv_pair_eq_of_lt
    (PairingOn.componentPairEndpointEquiv componentPairing positionEquiv) _
    ⟨B, pr⟩ (hmono B ((componentPairing B).pairs_normalized pr.2))


/-- A product over the pairs of a global pairing factors over component pairings whenever a
component-pair equivalence identifies the normalized endpoints and the pair kernel is local under
that identification. -/
theorem PairingOn.prod_pairs_eq_prod_components [Fintype ι]
    {R : Type*} [CommMonoid R] (global : PairingOn α)
    (componentPairing : ∀ B, PairingOn (β B))
    (componentPairEquiv : (Σ B, (componentPairing B).NormalizedPair) ≃ global.NormalizedPair)
    (pairValue : α → α → R)
    (localPairValue : ∀ B, β B → β B → R)
    (hvalue : ∀ B pr,
      pairValue (componentPairEquiv ⟨B, pr⟩).1.1
          (componentPairEquiv ⟨B, pr⟩).1.2 =
        localPairValue B pr.1.1 pr.1.2) :
    (∏ pr ∈ global.pairs, pairValue pr.1 pr.2) =
      ∏ B, ∏ pr ∈ (componentPairing B).pairs,
        localPairValue B pr.1 pr.2 := by
  simpa only [Fintype.prod_sigma, PairingOn.prod_normalizedPair_eq_prod_pairs] using
    global.prod_pairs_eq_prod_of_equiv componentPairEquiv pairValue
      (fun pr => localPairValue pr.1 pr.2.1.1 pr.2.1.2)
      (fun pr => hvalue pr.1 pr.2)

/-- Scalar pairing evaluation factors into a residual factor and component evaluations when both
its weight and its pair kernel respect the component-pair decomposition. -/
theorem PairingOn.evaluation_eq_mul_prod_components [Fintype ι]
    {R : Type*} [CommMonoid R] (global : PairingOn α)
    (componentPairing : ∀ B, PairingOn (β B))
    (componentPairEquiv : (Σ B, (componentPairing B).NormalizedPair) ≃ global.NormalizedPair)
    (weight factor : R) (localWeight : ι → R)
    (pairValue : α → α → R)
    (localPairValue : ∀ B, β B → β B → R)
    (hweight : weight = factor * ∏ B, localWeight B)
    (hvalue : ∀ B pr,
      pairValue (componentPairEquiv ⟨B, pr⟩).1.1
          (componentPairEquiv ⟨B, pr⟩).1.2 =
        localPairValue B pr.1.1 pr.1.2) :
    global.evaluation weight pairValue =
      factor * ∏ B, (componentPairing B).evaluation (localWeight B) (localPairValue B) := by
  classical
  simp only [PairingOn.evaluation, Finset.prod_mul_distrib]
  rw [hweight, global.prod_pairs_eq_prod_components componentPairing componentPairEquiv
    pairValue localPairValue hvalue, mul_assoc]

end ComponentDecomposition

end PairEndpoints

end Combinatorics
