import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import Mathlib.Data.Finset.Sort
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
# Order-preserving shuffles of a finite family

`ShuffleTo size total` interleaves one ordered block `Fin (size i)` for every index `i`
into `Fin total`, preserving the order inside each block.  The canonical `Shuffle size`
specializes the ambient cardinality to `∑ i, size i` when the index type is finite.

This module owns the shuffle structure, owner assignments, and reindexing.
Inter-block inversion counts live in `Shuffle.Inversions`; permutation signs live in
`Shuffle.Sign`. Shuffled integrands and continuity live in
`Analysis/OrderedSimplex/FamilyShuffle.lean`.
-/

open scoped BigOperators

namespace Combinatorics

variable {ι : Type*}

/-- An order-preserving interleaving of a family of local slot blocks into `Fin total`. -/
@[ext] structure ShuffleTo (size : ι → ℕ) (total : ℕ) where
  /-- Equivalence between tagged local slots and ambient slots. -/
  toEquiv : (Σ i : ι, Fin (size i)) ≃ Fin total
  strictMono : ∀ i, StrictMono (fun j => toEquiv ⟨i, j⟩)

/-- Identify Boolean-tagged blocks with a disjoint sum, left block first. -/
def binaryBlockTagEquiv (m n : ℕ) :
    (Σ b : Bool, Fin (if b then n else m)) ≃ Fin m ⊕ Fin n := by
  refine (Equiv.sigmaCongrRight ?_).trans (Equiv.sumEquivSigmaBool (Fin m) (Fin n)).symm
  intro b
  cases b <;> exact Equiv.refl _

/-- The block containing an ambient slot. -/
def ShuffleTo.owner {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (v : Fin total) : ι :=
  (σ.toEquiv.symm v).1

@[simp]
theorem ShuffleTo.owner_toEquiv {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (x : Σ i, Fin (size i)) :
    σ.owner (σ.toEquiv x) = x.1 := by
  simp [ShuffleTo.owner]

/-- A slot shuffle reindexes arbitrary dependent local leg fibers. -/
def ShuffleTo.legEquiv {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) {K : Fin total → Type*}
    {L : ∀ B, Fin (size B) → Type*}
    (e : ∀ B i, L B i ≃ K (σ.toEquiv ⟨B, i⟩)) :
    (Σ B, Lex (Σ i : Fin (size B), L B i)) ≃ Lex (Σ i : Fin total, K i) :=
  (Equiv.sigmaCongrRight fun B => (ofLex.trans (Equiv.sigmaCongrRight (e B)))).trans
    ((Equiv.sigmaAssoc (fun B i => K (σ.toEquiv ⟨B, i⟩))).symm.trans
      ((Equiv.sigmaCongrLeft σ.toEquiv).trans toLex))

/-- The induced leg map preserves the lexicographic order inside each block
when its local fiber equivalences preserve order. -/
theorem ShuffleTo.strictMono_legEquiv {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) {K : Fin total → Type*}
    {L : ∀ B, Fin (size B) → Type*}
    [∀ i, LinearOrder (K i)] [∀ B i, LinearOrder (L B i)]
    (e : ∀ B i, L B i ≃ K (σ.toEquiv ⟨B, i⟩))
    (he : ∀ B i, StrictMono (e B i)) (B : ι) :
    StrictMono (fun p : Lex (Σ i : Fin (size B), L B i) => σ.legEquiv e ⟨B, p⟩) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  change Sigma.Lex (· < ·) (fun _ => (· < ·)) ⟨i, x⟩ ⟨j, y⟩ at h
  rcases h with ⟨_, _, hij⟩ | ⟨_, _, hxy⟩
  · exact Sigma.Lex.left _ _ (σ.strictMono B hij)
  · exact Sigma.Lex.right _ _ (he B i hxy)

/-- Ambient family shuffles form a finite type when the block index type is finite. -/
noncomputable instance ShuffleTo.instFintype [Fintype ι]
    (size : ι → ℕ) (total : ℕ) : Fintype (ShuffleTo size total) := by
  classical
  exact Fintype.ofInjective (fun shuffle : ShuffleTo size total => shuffle.toEquiv)
    (fun _ _ h => ShuffleTo.ext h)

/-- Transport only the ambient finite cardinality of a family shuffle. -/
noncomputable def ShuffleTo.castTotalEquiv {size : ι → ℕ} {m n : ℕ} (h : m = n) :
    ShuffleTo size m ≃ ShuffleTo size n where
  toFun shuffle :=
    { toEquiv := shuffle.toEquiv.trans (Fin.castOrderIso h).toEquiv
      strictMono := by
        intro i a b hab
        exact (Fin.castOrderIso h).strictMono (shuffle.strictMono i hab) }
  invFun shuffle :=
    { toEquiv := shuffle.toEquiv.trans (Fin.castOrderIso h).symm.toEquiv
      strictMono := by
        intro i a b hab
        exact (Fin.castOrderIso h).symm.strictMono (shuffle.strictMono i hab) }
  left_inv shuffle := ShuffleTo.ext (Equiv.ext fun x =>
    (Fin.castOrderIso h).symm_apply_apply (shuffle.toEquiv x))
  right_inv shuffle := ShuffleTo.ext (Equiv.ext fun x =>
    (Fin.castOrderIso h).apply_symm_apply (shuffle.toEquiv x))

/-- A family shuffle whose ambient cardinality is exactly the sum of its local block sizes. -/
abbrev Shuffle [Fintype ι] (size : ι → ℕ) :=
  ShuffleTo size (∑ i, size i)

/-- A shuffle of an empty family is unique. -/
noncomputable instance Shuffle.instUnique [Fintype ι] [IsEmpty ι] (size : ι → ℕ) :
    Unique (Shuffle size) where
  default :=
    { toEquiv := Fintype.equivOfCardEq (by simp)
      strictMono := fun i => isEmptyElim i }
  uniq shuffle := by
    apply ShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, _⟩
    exact (IsEmpty.false i).elim


/-- Relabel ambient interaction slots from one shuffle of a fixed
family of local slot sizes to another. The local block identifier and
local slot index are unchanged; only their ambient positions move. -/
def ShuffleTo.ambientRelabel
    {size : ι → ℕ} {total : ℕ}
    (σ τ : ShuffleTo size total) :
    Fin total ≃ Fin total :=
  σ.toEquiv.symm.trans τ.toEquiv

/-- The ambient slots with a specified owner are equivalent to that owner's local slots. -/
def ShuffleTo.ownerFiberEquiv
    {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (i : ι) :
    {v : Fin total // σ.owner v = i} ≃ Fin (size i) :=
  (σ.toEquiv.symm.subtypeEquiv (fun _ => Iff.rfl)).trans (Equiv.sigmaSubtype i)

open Classical in
/-- Every shuffle has exactly the prescribed number of ambient slots
owned by each block, including empty blocks. -/
theorem ShuffleTo.card_ownerFiber
    {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (i : ι) :
    Fintype.card {v : Fin total // σ.owner v = i} = size i := by
  classical
  simpa using Fintype.card_congr (σ.ownerFiberEquiv i)

/-- The actual ambient positions occupied by one block of a finite-family
shuffle. This set is independent of how the block's local slots are named. -/
def ShuffleTo.blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (shuffle : ShuffleTo size total) (i : ι) :
    Finset (Fin total) :=
  Finset.univ.map ((Function.Embedding.sigmaMk (β := fun j => Fin (size j)) i).trans
    shuffle.toEquiv.toEmbedding)

@[simp]
theorem ShuffleTo.card_blockSlotSet {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (i : ι) :
    (σ.blockSlotSet i).card = size i := by
  rw [ShuffleTo.blockSlotSet, Finset.card_map, Finset.card_fin]

/-- A slot belongs to the occupied set of its unique shuffle owner. -/
theorem ShuffleTo.mem_blockSlotSet
    {size : ι → ℕ} {total : ℕ}
    (σ : ShuffleTo size total) (i : ι) (v : Fin total) :
    v ∈ σ.blockSlotSet i ↔ σ.owner v = i := by
  simp only [ShuffleTo.blockSlotSet, Finset.mem_map, Finset.mem_univ, true_and]
  obtain ⟨⟨j, p⟩, rfl⟩ := σ.toEquiv.surjective v
  rw [σ.owner_toEquiv]
  constructor
  · rintro ⟨q, h⟩
    exact congrArg Sigma.fst (σ.toEquiv.injective h).symm
  · intro h
    change j = i at h
    subst j
    exact ⟨p, rfl⟩

/-- Relabel the *names* of the blocks in an order-preserving
shuffle without changing any ambient slot. Unlike reindexing a shuffle
with an ambient size equal to a finite sum, this works for an arbitrary
fixed ambient cardinality and introduces no cast on the global slots. -/
noncomputable def ShuffleTo.reindexEquiv
    {κ : Type*} (e : ι ≃ κ) (size : κ → ℕ) {total : ℕ} :
    ShuffleTo size total ≃
      ShuffleTo (fun i => size (e i)) total where
  toFun σ :=
    { toEquiv := (e.sigmaCongrLeft (β := fun j => Fin (size j))).trans σ.toEquiv
      strictMono := by
        intro i a b hab
        simpa [Equiv.sigmaCongrLeft, Equiv.trans_apply] using σ.strictMono (e i) hab }
  invFun τ :=
    { toEquiv :=
        (e.sigmaCongrLeft (β := fun j => Fin (size j))).symm.trans τ.toEquiv
      strictMono := by
        intro j
        obtain ⟨i, rfl⟩ := e.surjective j
        intro a b hab
        let localEquiv : (Σ k : ι, Fin (size (e k))) ≃
            (Σ k : κ, Fin (size k)) :=
          e.sigmaCongrLeft (β := fun k => Fin (size k))
        have cancel (x : Fin (size (e i))) : localEquiv.symm ⟨e i, x⟩ = ⟨i, x⟩ :=
          localEquiv.symm_apply_apply ⟨i, x⟩
        change τ.toEquiv (localEquiv.symm ⟨e i, a⟩) <
          τ.toEquiv (localEquiv.symm ⟨e i, b⟩)
        rw [cancel, cancel]
        exact τ.strictMono i hab }
  left_inv σ := by
    ext v
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  right_inv τ := by
    ext v
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]

/-- Concatenate the blocks in the given order, keeping each block's local order.
The enumeration of the lexicographic sum fixes the ambient size and allows empty blocks. -/
noncomputable def ShuffleTo.ofBlockOrder {κ : Type*} [Preorder κ] {total : ℕ}
    (size : ι → ℕ) (order : κ ≃ ι)
    (slots : Fin total ≃o Lex (Σ i : κ, Fin (size (order i)))) :
    ShuffleTo size total :=
  (reindexEquiv order size).symm
    ⟨toLex.trans slots.symm.toEquiv, fun _ _ _ hpq => slots.symm.strictMono (Sigma.Lex.right _ _ hpq)⟩

/-- Slots from distinct contiguous blocks compare by block order alone. -/
theorem ShuffleTo.ofBlockOrder_lt_iff {κ : Type*} [Preorder κ] {total : ℕ}
    (size : ι → ℕ) (order : κ ≃ ι)
    (slots : Fin total ≃o Lex (Σ i : κ, Fin (size (order i))))
    (a b : ι) (hab : a ≠ b) (p : Fin (size a)) (q : Fin (size b)) :
    (ofBlockOrder size order slots).toEquiv ⟨a, p⟩ <
      (ofBlockOrder size order slots).toEquiv ⟨b, q⟩ ↔ order.symm a < order.symm b := by
  let e := order.sigmaCongrLeft (β := fun i => Fin (size i))
  change slots.symm (toLex (e.symm ⟨a, p⟩)) < slots.symm (toLex (e.symm ⟨b, q⟩)) ↔ _
  rw [slots.symm.lt_iff_lt, Sigma.Lex.lt_def]
  exact or_iff_left (fun ⟨h, _⟩ => hab (order.symm.injective h))

/-- Enumerate a finite fiber in the order induced by its ambient positions. -/
noncomputable def increasingEnumeration {X : Type*} [Fintype X] {n total : ℕ}
    (hc : Fintype.card X = n) (pos : X → Fin total) (hinj : Function.Injective pos) :
    {e : Fin n ≃ X // StrictMono (fun j => pos (e j))} := by
  letI := LinearOrder.lift' pos hinj
  exact ⟨(Fintype.orderIsoFinOfCardEq X hc).toEquiv, (Fintype.orderIsoFinOfCardEq X hc).strictMono⟩

/-- An increasing enumeration of the prescribed size is the canonical local
shuffle embedding as soon as every enumerated slot belongs to that owner. -/
theorem ShuffleTo.toEquiv_eq_of_strictMono_of_owner
    {ι : Type*} {size : ι → ℕ} {total n : ℕ}
    (σ : ShuffleTo size total) (i : ι) (hsize : size i = n)
    (f : Fin n → Fin total) (hf : StrictMono f)
    (howner : ∀ j, σ.owner (f j) = i) :
    (fun j => σ.toEquiv ⟨i, (finCongr hsize).symm j⟩) = f := by
  subst n
  change (fun j => σ.toEquiv ⟨i, j⟩) = f
  apply StrictMono.eq_of_fin_range_subset (σ.strictMono i) hf
  intro j
  let v : {v : Fin total // σ.owner v = i} := ⟨f j, howner j⟩
  exact ⟨σ.ownerFiberEquiv i v, congrArg Subtype.val ((σ.ownerFiberEquiv i).symm_apply_apply v)⟩

open Classical in
/-- Construct the unique order-preserving shuffle of a fixed prescribed
local size from an owner assignment with those fiber cardinalities. -/
noncomputable def ShuffleTo.ofOwner
    {ι : Type*} {size : ι → ℕ} {total : ℕ}
    (owner : Fin total → ι)
    (hcard : ∀ i, Fintype.card {v : Fin total // owner v = i} = size i) :
    ShuffleTo size total where
  toEquiv := (Equiv.sigmaCongrRight fun i =>
    (increasingEnumeration (hcard i) Subtype.val Subtype.val_injective).1).trans
      (Equiv.sigmaFiberEquiv owner)
  strictMono i := (increasingEnumeration (hcard i) Subtype.val Subtype.val_injective).2

open Classical in
/-- At fixed block sizes, assignments of all ambient slots to named
blocks, each with exactly its prescribed size, are equivalent to
order-preserving family shuffles. This includes empty blocks. -/
noncomputable def ShuffleTo.equivOwner
    {ι : Type*} {size : ι → ℕ} {total : ℕ} :
    ShuffleTo size total ≃
      {owner : Fin total → ι //
        ∀ i, Fintype.card {v : Fin total // owner v = i} = size i} where
  toFun σ :=
    ⟨σ.owner, fun i => σ.card_ownerFiber i⟩
  invFun o := ShuffleTo.ofOwner o.1 o.2
  left_inv σ := by
    let τ := ShuffleTo.ofOwner σ.owner
      (fun i => σ.card_ownerFiber i)
    change τ = σ
    apply ShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact congrFun (τ.toEquiv_eq_of_strictMono_of_owner i rfl _ (σ.strictMono i)
      (fun k => σ.owner_toEquiv ⟨i, k⟩)) j
  right_inv _ := Subtype.ext rfl

open Classical in
/-- Any assignment of a finite sequence of slots to named blocks is uniquely
encoded by its realized fiber sizes and their increasing interleaving shuffle.
The equivalence also retains blocks whose fiber has size zero. -/
noncomputable def ownerSizeShuffleEquiv
    {ι : Type*} {total : ℕ} :
    (Fin total → ι) ≃
      Σ size : ι → ℕ, ShuffleTo size total := by
  classical
  let sizes (owner : Fin total → ι) (i : ι) :=
    Fintype.card {v : Fin total // owner v = i}
  refine (Equiv.sigmaFiberEquiv sizes).symm.trans (Equiv.sigmaCongrRight fun size => ?_)
  refine (Equiv.subtypeEquivRight ?_).trans
    (ShuffleTo.equivOwner (size := size) (total := total)).symm
  intro owner
  exact funext_iff

end Combinatorics
