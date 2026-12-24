import Mathlib.Logic.Embedding.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Sigma

set_option linter.style.header false

/-!
# Order-preserving shuffles of a finite family of slot blocks

`FamilySlotShuffleTo size total` interleaves one ordered block `Fin (size i)` for every index `i`
into `Fin total`, preserving the order inside each block.  The canonical `FamilySlotShuffle size`
specializes the ambient cardinality to `∑ i, size i` when the index type is finite.

This module owns the shuffle structure, finite instances, index reindexing, and cardinality transport.
Inter-block inversion counts live in `FamilySlotShuffleInversions`; permutation signs live in
`FamilySlotShuffleSign`. Shuffled integrands and continuity live in
`Analysis/OrderedSimplex/FamilyShuffle.lean`.
-/

open scoped BigOperators

namespace Combinatorics

variable {ι : Type*}

/-- An order-preserving interleaving of a family of local slot blocks into `Fin total`. -/
@[ext] structure FamilySlotShuffleTo (size : ι → ℕ) (total : ℕ) where
  /-- Equivalence between tagged local slots and ambient slots. -/
  slotEquiv : (Σ i : ι, Fin (size i)) ≃ Fin total
  strictMono : ∀ i, StrictMono (fun j => slotEquiv ⟨i, j⟩)

/-- The block containing an ambient slot. -/
def FamilySlotShuffleTo.owner {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (v : Fin total) : ι :=
  (σ.slotEquiv.symm v).1

@[simp]
theorem FamilySlotShuffleTo.owner_slotEquiv {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (x : Σ i, Fin (size i)) :
    σ.owner (σ.slotEquiv x) = x.1 := by
  simp [FamilySlotShuffleTo.owner]

/-- A slot shuffle reindexes arbitrary dependent local leg fibers. -/
def FamilySlotShuffleTo.legEquiv {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) {K : Fin total → Type*}
    {L : ∀ B, Fin (size B) → Type*}
    (e : ∀ B i, L B i ≃ K (σ.slotEquiv ⟨B, i⟩)) :
    (Σ B, Lex (Σ i : Fin (size B), L B i)) ≃ Lex (Σ i : Fin total, K i) :=
  (Equiv.sigmaCongrRight fun B => (ofLex.trans (Equiv.sigmaCongrRight (e B)))).trans
    ((Equiv.sigmaAssoc (fun B i => K (σ.slotEquiv ⟨B, i⟩))).symm.trans
      ((Equiv.sigmaCongrLeft σ.slotEquiv).trans toLex))

/-- The induced leg map preserves the lexicographic order inside each block
when its local fiber equivalences preserve order. -/
theorem FamilySlotShuffleTo.strictMono_legEquiv {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) {K : Fin total → Type*}
    {L : ∀ B, Fin (size B) → Type*}
    [∀ i, LinearOrder (K i)] [∀ B i, LinearOrder (L B i)]
    (e : ∀ B i, L B i ≃ K (σ.slotEquiv ⟨B, i⟩))
    (he : ∀ B i, StrictMono (e B i)) (B : ι) :
    StrictMono (fun p : Lex (Σ i : Fin (size B), L B i) => σ.legEquiv e ⟨B, p⟩) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change Sigma.Lex (· < ·) (fun _ => (· < ·)) ⟨i, x⟩ ⟨j, y⟩ at h
  rcases h with ⟨_, _, hij⟩ | ⟨_, _, hxy⟩
  · exact Sigma.Lex.left _ _ (σ.strictMono B hij)
  · exact Sigma.Lex.right _ _ (he B i hxy)

/-- Ambient family shuffles form a finite type when the block index type is finite. -/
noncomputable instance FamilySlotShuffleTo.instFintype [Fintype ι]
    (size : ι → ℕ) (total : ℕ) : Fintype (FamilySlotShuffleTo size total) := by
  classical
  exact Fintype.ofInjective (fun shuffle : FamilySlotShuffleTo size total => shuffle.slotEquiv)
    (fun _ _ h => FamilySlotShuffleTo.ext h)

/-- Transport only the ambient finite cardinality of a family shuffle. -/
noncomputable def FamilySlotShuffleTo.castTotalEquiv {size : ι → ℕ} {m n : ℕ} (h : m = n) :
    FamilySlotShuffleTo size m ≃ FamilySlotShuffleTo size n where
  toFun shuffle :=
    { slotEquiv := shuffle.slotEquiv.trans (Fin.castOrderIso h).toEquiv
      strictMono := by
        intro i a b hab
        exact (Fin.castOrderIso h).strictMono (shuffle.strictMono i hab) }
  invFun shuffle :=
    { slotEquiv := shuffle.slotEquiv.trans (Fin.castOrderIso h).symm.toEquiv
      strictMono := by
        intro i a b hab
        exact (Fin.castOrderIso h).symm.strictMono (shuffle.strictMono i hab) }
  left_inv shuffle := FamilySlotShuffleTo.ext (Equiv.ext fun x =>
    (Fin.castOrderIso h).symm_apply_apply (shuffle.slotEquiv x))
  right_inv shuffle := FamilySlotShuffleTo.ext (Equiv.ext fun x =>
    (Fin.castOrderIso h).apply_symm_apply (shuffle.slotEquiv x))

/-- A family shuffle whose ambient cardinality is exactly the sum of its local block sizes. -/
abbrev FamilySlotShuffle [Fintype ι] (size : ι → ℕ) :=
  FamilySlotShuffleTo size (∑ i, size i)

/-- A shuffle of an empty family is unique. -/
noncomputable instance FamilySlotShuffle.instUniqueZero (size : Fin 0 → ℕ) :
    Unique (FamilySlotShuffle size) where
  default :=
    { slotEquiv := Fintype.equivOfCardEq (by simp)
      strictMono := fun i => Fin.elim0 i }
  uniq shuffle := by
    apply FamilySlotShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, _⟩
    exact Fin.elim0 i


/-- Relabel ambient interaction slots from one shuffle of a fixed
family of local slot sizes to another. The local block identifier and
local slot index are unchanged; only their ambient positions move. -/
def FamilySlotShuffleTo.ambientRelabel
    {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) :
    Fin total ≃ Fin total :=
  σ.slotEquiv.symm.trans τ.slotEquiv

/-- Relabeling the ambient slots preserves their block labels. -/
@[simp]
theorem FamilySlotShuffleTo.owner_ambientRelabel
    {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total)
    (v : Fin total) :
    τ.owner (σ.ambientRelabel τ v) = σ.owner v :=
  τ.owner_slotEquiv (σ.slotEquiv.symm v)


/-- The ambient slots with a specified owner are equivalent to that owner's local slots. -/
def FamilySlotShuffleTo.ownerFiberEquiv
    {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (i : ι) :
    {v : Fin total // σ.owner v = i} ≃ Fin (size i) :=
  (σ.slotEquiv.symm.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i)

open Classical in
/-- Every shuffle has exactly the prescribed number of ambient slots
owned by each block, including empty blocks. -/
theorem FamilySlotShuffleTo.card_ownerFiber
    {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (i : ι) :
    Fintype.card {v : Fin total // σ.owner v = i} = size i := by
  classical
  simpa using Fintype.card_congr (σ.ownerFiberEquiv i)

/-- The actual ambient positions occupied by one block of a finite-family
shuffle. This set is independent of how the block's local slots are named. -/
def FamilySlotShuffleTo.blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (shuffle : FamilySlotShuffleTo size total) (i : ι) :
    Finset (Fin total) :=
  Finset.univ.map ((Function.Embedding.sigmaMk (β := fun j => Fin (size j)) i).trans
    shuffle.slotEquiv.toEmbedding)

@[simp]
theorem FamilySlotShuffleTo.card_blockSlotSet {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (i : ι) :
    (σ.blockSlotSet i).card = size i := by
  rw [FamilySlotShuffleTo.blockSlotSet, Finset.card_map, Finset.card_fin]

/-- A slot belongs to the occupied set of its unique shuffle owner. -/
theorem FamilySlotShuffleTo.mem_blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (i : ι) (v : Fin total) :
    v ∈ σ.blockSlotSet i ↔ σ.owner v = i := by
  simp only [FamilySlotShuffleTo.blockSlotSet, Finset.mem_map, Finset.mem_univ, true_and]
  obtain ⟨⟨j, p⟩, rfl⟩ := σ.slotEquiv.surjective v
  rw [σ.owner_slotEquiv]
  constructor
  · rintro ⟨q, h⟩
    exact congrArg Sigma.fst (σ.slotEquiv.injective h).symm
  · intro h
    change j = i at h
    subst j
    exact ⟨p, rfl⟩

/-- A fixed local owner fiber is relabeled in increasing order by the
permutation between two order-preserving family shuffles. This is
stronger than owner preservation: it identifies local increasing
enumerations without an extra within-block permutation. -/
theorem FamilySlotShuffleTo.strictMono_ambientRelabel_ownerFiber
    {size : ι → ℕ} {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) (i : ι) :
    StrictMono (fun v : {v : Fin total // σ.owner v = i} =>
      σ.ambientRelabel τ v.1) := by
  intro a b hab
  obtain ⟨j, rfl⟩ := (σ.ownerFiberEquiv i).symm.surjective a
  obtain ⟨k, rfl⟩ := (σ.ownerFiberEquiv i).symm.surjective b
  change σ.slotEquiv ⟨i, j⟩ < σ.slotEquiv ⟨i, k⟩ at hab
  have hj := (σ.strictMono i).lt_iff_lt.mp hab
  change τ.slotEquiv (σ.slotEquiv.symm (σ.slotEquiv ⟨i, j⟩)) <
    τ.slotEquiv (σ.slotEquiv.symm (σ.slotEquiv ⟨i, k⟩))
  simpa only [Equiv.symm_apply_apply] using τ.strictMono i hj


/-- Relabel the *names* of the blocks in an order-preserving
shuffle without changing any ambient slot. Unlike reindexing a shuffle
with an ambient size equal to a finite sum, this works for an arbitrary
fixed ambient cardinality and introduces no cast on the global slots. -/
noncomputable def FamilySlotShuffleTo.reindexEquiv
    {κ : Type*} (e : ι ≃ κ) (size : κ → ℕ) {total : ℕ} :
    FamilySlotShuffleTo size total ≃
      FamilySlotShuffleTo (fun i => size (e i)) total where
  toFun σ :=
    { slotEquiv := (e.sigmaCongrLeft (β := fun j => Fin (size j))).trans σ.slotEquiv
      strictMono := by
        intro i a b hab
        simpa [Equiv.sigmaCongrLeft, Equiv.trans_apply] using σ.strictMono (e i) hab }
  invFun τ :=
    { slotEquiv :=
        (e.sigmaCongrLeft (β := fun j => Fin (size j))).symm.trans τ.slotEquiv
      strictMono := by
        intro j
        obtain ⟨i, rfl⟩ := e.surjective j
        intro a b hab
        let localEquiv : (Σ k : ι, Fin (size (e k))) ≃
            (Σ k : κ, Fin (size k)) :=
          e.sigmaCongrLeft (β := fun k => Fin (size k))
        have cancel (x : Fin (size (e i))) : localEquiv.symm ⟨e i, x⟩ = ⟨i, x⟩ :=
          localEquiv.symm_apply_apply ⟨i, x⟩
        change τ.slotEquiv (localEquiv.symm ⟨e i, a⟩) <
          τ.slotEquiv (localEquiv.symm ⟨e i, b⟩)
        rw [cancel, cancel]
        exact τ.strictMono i hab }
  left_inv σ := by
    ext v
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  right_inv τ := by
    ext v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Recover the original incident vertex and its local leg from an ordered
dependent block. No pairing, finiteness or common arity is required. -/
def VertexDiagram.orderedLegEquiv {V I Label : Type*} {Leg : Label → Type*}
    (q : V → Label) (order : I ≃ V) :
    Lex (Σ i : I, Leg (q (order i))) ≃ (Σ v : V, Leg (q v)) :=
  ofLex.trans (order.sigmaCongrLeft (β := fun v => Leg (q v)))

/-- Sizes of a family of singletons and a family of uniform blocks. -/
abbrev VertexDiagram.singletonBlockSize {A B : Type*} (k : ℕ) : A ⊕ B → ℕ
  | .inl _ => 1
  | .inr _ => k

/-- When one sector has singleton fibers and the other has constant arity,
drop the unique local coordinate and retain the other sector's local indices. -/
def VertexDiagram.singletonBlockLegEquiv {A B : Type*} (k : ℕ) :
    (Σ v : A ⊕ B, Fin (VertexDiagram.singletonBlockSize k v)) ≃ A ⊕ (B × Fin k) :=
  (Equiv.sumSigmaDistrib _).trans
    (Equiv.sumCongr (Equiv.sigmaUnique A (fun _ => Fin 1)) (Equiv.sigmaEquivProd B (Fin k)))

/-- Concatenate the blocks in the given order, keeping each block's local order.
The enumeration of the lexicographic sum fixes the ambient size and allows empty blocks. -/
noncomputable def FamilySlotShuffleTo.ofBlockOrder {κ : Type*} [Preorder κ] {total : ℕ}
    (size : ι → ℕ) (order : κ ≃ ι)
    (slots : Fin total ≃o Lex (Σ i : κ, Fin (size (order i)))) :
    FamilySlotShuffleTo size total where
  slotEquiv := (VertexDiagram.orderedLegEquiv (Leg := Fin) size order).symm.trans slots.symm.toEquiv
  strictMono := ((reindexEquiv order size).symm
    ⟨toLex.trans slots.symm.toEquiv, fun _ _ _ hpq => slots.symm.strictMono (Sigma.Lex.right _ _ hpq)⟩).strictMono

/-- Slots from distinct contiguous blocks compare by block order alone. -/
theorem FamilySlotShuffleTo.ofBlockOrder_lt_iff {κ : Type*} [Preorder κ] {total : ℕ}
    (size : ι → ℕ) (order : κ ≃ ι)
    (slots : Fin total ≃o Lex (Σ i : κ, Fin (size (order i))))
    (a b : ι) (hab : a ≠ b) (p : Fin (size a)) (q : Fin (size b)) :
    (ofBlockOrder size order slots).slotEquiv ⟨a, p⟩ <
      (ofBlockOrder size order slots).slotEquiv ⟨b, q⟩ ↔ order.symm a < order.symm b := by
  let e := order.sigmaCongrLeft (β := fun i => Fin (size i))
  change slots.symm (toLex (e.symm ⟨a, p⟩)) < slots.symm (toLex (e.symm ⟨b, q⟩)) ↔ _
  rw [slots.symm.lt_iff_lt, Sigma.Lex.lt_def]
  exact or_iff_left (fun ⟨h, _⟩ => hab (order.symm.injective h))

/-- Renaming the block-index type of both shuffles leaves their ambient
slot relabeling literally unchanged. Thus all ordered integrals are
transported by the same permutation, independently of block names. -/
theorem FamilySlotShuffleTo.reindexEquiv_ambientRelabel
    {κ : Type*} (e : ι ≃ κ) (size : κ → ℕ) {total : ℕ}
    (σ τ : FamilySlotShuffleTo size total) :
    ((FamilySlotShuffleTo.reindexEquiv e size) σ).ambientRelabel
        ((FamilySlotShuffleTo.reindexEquiv e size) τ) =
      σ.ambientRelabel τ := by
  ext v
  simp [FamilySlotShuffleTo.ambientRelabel,
    FamilySlotShuffleTo.reindexEquiv, Equiv.trans_apply]

/-- After a block renaming the inverse shuffle returns the renamed
owner at each fixed global slot. -/
theorem FamilySlotShuffleTo.owner_reindexEquiv
    {κ : Type*} (e : ι ≃ κ) (size : κ → ℕ) {total : ℕ}
    (σ : FamilySlotShuffleTo size total) (v : Fin total) :
    ((FamilySlotShuffleTo.reindexEquiv e size) σ).owner v =
      e.symm (σ.owner v) := by
  simp [FamilySlotShuffleTo.owner, FamilySlotShuffleTo.reindexEquiv, Equiv.sigmaCongrLeft,
    Equiv.trans_apply]

/-- Changing the ambient cardinality proof only casts slot numbers;
it does not modify the family owner of an ambient slot. -/
theorem FamilySlotShuffleTo.owner_castTotalEquiv
    {size : ι → ℕ} {m n : ℕ} (h : m = n)
    (σ : FamilySlotShuffleTo size m) (v : Fin n) :
    ((FamilySlotShuffleTo.castTotalEquiv h) σ).owner v =
      σ.owner (Fin.cast h.symm v) := by
  cases h
  rfl

/-- Simultaneously casting both shuffles' ambient cardinalities
conjugates their ambient permutation by the same Fin cast. -/
theorem FamilySlotShuffleTo.castTotalEquiv_ambientRelabel
    {size : ι → ℕ} {m n : ℕ} (h : m = n)
    (σ τ : FamilySlotShuffleTo size m) :
    (((FamilySlotShuffleTo.castTotalEquiv h) σ).ambientRelabel
      ((FamilySlotShuffleTo.castTotalEquiv h) τ)) =
      ((Fin.castOrderIso h).symm.toEquiv.trans
        (σ.ambientRelabel τ)).trans (Fin.castOrderIso h).toEquiv := by
  cases h
  ext v
  simp [FamilySlotShuffleTo.ambientRelabel, FamilySlotShuffleTo.castTotalEquiv]

end Combinatorics
