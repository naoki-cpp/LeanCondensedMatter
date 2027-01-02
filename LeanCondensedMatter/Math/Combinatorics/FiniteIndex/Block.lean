import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Order.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option linter.style.header false

/-!
# Fixed-width finite block indexing

Mathlib supplies `finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)`. This module packages its
inverse together with an arbitrary equality for the total cardinality and records the coordinate and
order facts needed when a flat finite index is viewed as a block index plus a local index.
-/

open scoped BigOperators

namespace Combinatorics
namespace FiniteIndex

/-- Identify a flat finite index with a block index and a fixed-width local index. -/
def blockEquiv {total n k : ℕ} (h : total = n * k) : Fin total ≃ Fin n × Fin k :=
  (finCongr h).trans (finProdFinEquiv (m := n) (n := k)).symm

/-- Enumerating a fixed-width block family in row-major order concatenates its block lists. -/
theorem ofFn_blockEquiv {α : Type*} {total n k : ℕ} (h : total = n * k)
    (f : Fin n → Fin k → α) :
    List.ofFn (fun p => f (blockEquiv h p).1 (blockEquiv h p).2) =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  subst total
  rw [List.ofFn_mul]
  have coord (i : Fin n) (j : Fin k) (hij : i.val * k + j.val < n * k) :
      blockEquiv (show n * k = n * k from rfl) ⟨i.val * k + j.val, hij⟩ = (i, j) := by
    apply (blockEquiv rfl).symm.injective
    rw [Equiv.symm_apply_apply]
    exact Fin.ext (by change i.val * k + j.val = j.val + k * i.val; ac_rfl)
  simp only [coord]

/-- Increasing enumeration of a dependent block family with the specified total size. -/
noncomputable def dependentBlockOrderIso {n total : ℕ} (size : Fin n → ℕ)
    (h : (∑ i, size i) = total) : Fin total ≃o Lex (Σ i : Fin n, Fin (size i)) :=
  Fintype.orderIsoFinOfCardEq (Lex (Σ i : Fin n, Fin (size i))) (by
    rw [Fintype.card_congr (ofLex : Lex (Σ i : Fin n, Fin (size i)) ≃
      (Σ i : Fin n, Fin (size i))), Fintype.card_sigma]
    simpa only [Fintype.card_fin] using h)

/-- Enumerating a dependent block family in lexicographic order concatenates its local
lists. The result is independent of the increasing enumeration used, including empty blocks. -/
theorem ofFn_dependentBlockOrderIso {α : Type*} {n total : ℕ} {size : Fin n → ℕ}
    (e : Fin total ≃o Lex (Σ i : Fin n, Fin (size i)))
    (f : ∀ i, Fin (size i) → α) :
    List.ofFn (fun p => f (ofLex (e.toEquiv p)).1 (ofLex (e.toEquiv p)).2) =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  classical
  let I := Lex (Σ i : Fin n, Fin (size i))
  let block (i : Fin n) : List I :=
    List.ofFn (fun j : Fin (size i) => toLex (⟨i, j⟩ : Σ i : Fin n, Fin (size i)))
  let lhs : List I := List.ofFn e.toEquiv
  let rhs : List I := (List.ofFn block).flatten
  have hl : lhs.Pairwise (· < ·) := by
    change (List.ofFn e.toEquiv).Pairwise (· < ·)
    rw [List.pairwise_ofFn]
    exact e.strictMono
  have hr : rhs.Pairwise (· < ·) := by
    change ((List.ofFn block).flatten).Pairwise (· < ·)
    rw [List.pairwise_flatten]
    constructor
    · intro l hl
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
      dsimp only [block]
      rw [List.pairwise_ofFn]
      intro a b hab
      exact Sigma.Lex.right _ _ hab
    · rw [List.pairwise_ofFn]
      intro i j hij x hx y hy
      obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hx
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp hy
      exact Sigma.Lex.left _ _ hij
  have hm (x : I) : x ∈ rhs := by
    change x ∈ (List.ofFn block).flatten
    exact List.mem_flatten.mpr ⟨block x.1, List.mem_ofFn.mpr ⟨x.1, rfl⟩,
      List.mem_ofFn.mpr ⟨x.2, by cases x; rfl⟩⟩
  have hp : lhs.Perm rhs :=
    (List.perm_ext_iff_of_nodup
      (hl.imp fun h => ne_of_lt h) (hr.imp fun h => ne_of_lt h)).mpr
      (fun x => iff_of_true (List.mem_ofFn.mpr (e.toEquiv.surjective x)) (hm x))
  have he : lhs = rhs :=
    List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => (lt_asymm hab hba).elim) hl hr hp
  let g : I → α := fun x => f (ofLex x).1 (ofLex x).2
  calc
    _ = lhs.map g := by
      dsimp only [lhs]
      rw [List.map_ofFn]
      rfl
    _ = rhs.map g := congrArg (List.map g) he
    _ = _ := by
      dsimp only [rhs]
      rw [List.map_flatten, List.map_ofFn]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      change (block i).map g = List.ofFn (f i)
      dsimp only [block]
      rw [List.map_ofFn]
      rfl

/-- The ordered product of a dependent block family equals the product of its block
products, without commutativity of the factors. -/
theorem prod_ofFn_dependentBlockOrderIso {α : Type*} [Monoid α] {n total : ℕ}
    {size : Fin n → ℕ} (e : Fin total ≃o Lex (Σ i : Fin n, Fin (size i)))
    (f : ∀ i, Fin (size i) → α) :
    (List.ofFn fun p => f (ofLex (e.toEquiv p)).1 (ofLex (e.toEquiv p)).2).prod =
      (List.ofFn fun i => (List.ofFn (f i)).prod).prod := by
  rw [ofFn_dependentBlockOrderIso e f, List.prod_flatten, List.map_ofFn]
  rfl

private theorem local_add_block_mul_lt_of_block_lt {n k : ℕ}
    (i j : Fin n) (a b : Fin k) (hij : i < j) :
    (a : ℕ) + k * (i : ℕ) < (b : ℕ) + k * (j : ℕ) := by
  calc
    (a : ℕ) + k * (i : ℕ) < k + k * (i : ℕ) := Nat.add_lt_add_right a.isLt _
    _ = ((i : ℕ) + 1) * k := by
      rw [Nat.succ_mul]
      ac_rfl
    _ ≤ (j : ℕ) * k := Nat.mul_le_mul_right k hij
    _ = k * (j : ℕ) := Nat.mul_comm _ _
    _ ≤ (b : ℕ) + k * (j : ℕ) := Nat.le_add_left _ _

/-- Row-major coordinates are ordered lexicographically by block and local index. -/
theorem local_add_block_mul_lt_iff {n k : ℕ} (i j : Fin n) (a b : Fin k) :
    (a : ℕ) + k * (i : ℕ) < (b : ℕ) + k * (j : ℕ) ↔
      i < j ∨ (i = j ∧ a < b) := by
  constructor
  · intro h
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact Or.inl hlt
    · subst j
      exact Or.inr ⟨rfl, Nat.add_lt_add_iff_right.mp h⟩
    · exact (lt_asymm h (local_add_block_mul_lt_of_block_lt j i b a hgt)).elim
  · rintro (hlt | ⟨heq, hlocal⟩)
    · exact local_add_block_mul_lt_of_block_lt i j a b hlt
    · subst j
      exact Nat.add_lt_add_right hlocal _

/-- Flat order is the lexicographic order on the block index followed by the local index. -/
theorem blockEquiv_lt_iff {total n k : ℕ} (h : total = n * k) (p q : Fin total) :
    p < q ↔
      (blockEquiv h p).1 < (blockEquiv h q).1 ∨
        ((blockEquiv h p).1 = (blockEquiv h q).1 ∧
          (blockEquiv h p).2 < (blockEquiv h q).2) := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (blockEquiv h).symm.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := (blockEquiv h).symm.surjective q
  simp only [Equiv.apply_symm_apply]
  exact local_add_block_mul_lt_iff i j a b

/-- Reindex the blocks of a flattened fixed-width family without changing local coordinates. -/
def blockMap {total₁ total₂ n₁ n₂ k : ℕ}
    (h₁ : total₁ = n₁ * k) (h₂ : total₂ = n₂ * k)
    (f : Fin n₁ → Fin n₂) : Fin total₁ → Fin total₂ :=
  fun p => (blockEquiv h₂).symm (f (blockEquiv h₁ p).1, (blockEquiv h₁ p).2)

/-- An increasing map of block indices preserves the flattened row-major order
when the local index in each block is unchanged. -/
theorem blockMap_strictMono {total₁ total₂ n₁ n₂ k : ℕ}
    (h₁ : total₁ = n₁ * k) (h₂ : total₂ = n₂ * k)
    (f : Fin n₁ → Fin n₂) (hf : StrictMono f) :
    StrictMono (blockMap h₁ h₂ f) := by
  intro p q hpq
  apply (blockEquiv_lt_iff h₂ _ _).2
  simp only [blockMap, Equiv.apply_symm_apply]
  rcases (blockEquiv_lt_iff h₁ p q).1 hpq with hblock | ⟨hsame, hlocal⟩
  · exact Or.inl (hf hblock)
  · exact Or.inr ⟨congrArg f hsame, hlocal⟩

/-- Flat coordinates in distinct blocks are ordered exactly by their block indices. -/
theorem blockEquiv_symm_lt_symm_iff_fst_lt_of_ne {total n k : ℕ}
    (h : total = n * k) (i j : Fin n) (a b : Fin k) (hij : i ≠ j) :
    (blockEquiv h).symm (i, a) < (blockEquiv h).symm (j, b) ↔ i < j := by
  simpa [hij] using blockEquiv_lt_iff h
    ((blockEquiv h).symm (i, a)) ((blockEquiv h).symm (j, b))

/-- Flat coordinates in the same block are ordered exactly by their local indices. -/
theorem blockEquiv_symm_lt_symm_iff_snd_lt_of_fst_eq {total n k : ℕ}
    (hcard : total = n * k) (p q : Fin n × Fin k) (h : p.1 = q.1) :
    (blockEquiv hcard).symm p < (blockEquiv hcard).symm q ↔ p.2 < q.2 := by
  simpa [h] using blockEquiv_lt_iff hcard ((blockEquiv hcard).symm p) ((blockEquiv hcard).symm q)

/-- Row-major coordinates for blocks of any even width, in pair-count notation. -/
def evenBlockEquiv (r n : ℕ) : Fin (2 * (r * n)) ≃ Fin n × Fin (2 * r) :=
  blockEquiv (by ac_rfl)

/-- The flattened even-width block positions in lexicographic dependent-sum coordinates. -/
def evenBlockLexOrderIso (r n : ℕ) :
    Fin (2 * (r * n)) ≃o Lex (Σ _ : Fin n, Fin (2 * r)) := by
  let e := (evenBlockEquiv r n).trans
    ((Equiv.sigmaEquivProd (Fin n) (Fin (2 * r))).symm.trans toLex)
  suffices h : StrictMono e from ⟨e, fun {_ _} => h.le_iff_le⟩
  intro p q hpq
  change Sigma.Lex (· < ·) (fun _ : Fin n => (· < ·))
    (⟨(evenBlockEquiv r n p).1, (evenBlockEquiv r n p).2⟩ : Σ _ : Fin n, Fin (2 * r))
    (⟨(evenBlockEquiv r n q).1, (evenBlockEquiv r n q).2⟩ : Σ _ : Fin n, Fin (2 * r))
  rcases (blockEquiv_lt_iff (show 2 * (r * n) = n * (2 * r) by ac_rfl) p q).mp hpq with h | ⟨h, hl⟩
  · exact Sigma.Lex.left _ _ h
  · change (evenBlockEquiv r n p).1 = (evenBlockEquiv r n q).1 at h
    rw [h]
    exact Sigma.Lex.right _ _ hl

section SingletonBlock

/-- Sizes of a family of singletons and a family of uniform blocks. -/
abbrev singletonBlockSize {A B : Type*} (k : ℕ) : A ⊕ B → ℕ
  | .inl _ => 1
  | .inr _ => k

/-- When one sector has singleton fibers and the other has constant arity,
drop the unique local coordinate and retain the other sector's local indices. -/
def singletonBlockSigmaEquiv {A B : Type*} (k : ℕ) :
    (Σ v : A ⊕ B, Fin (singletonBlockSize k v)) ≃ A ⊕ (B × Fin k) :=
  (Equiv.sumSigmaDistrib _).trans
    (Equiv.sumCongr (Equiv.sigmaUnique A (fun _ => Fin 1)) (Equiv.sigmaEquivProd B (Fin k)))

variable {r E N : ℕ}

/-- Flatten singletons and even-width blocks into an ordered finite type.

Singletons come first in their `Fin (2 * E)` order. Block positions follow, ordered by
increasing ambient block and then by local index. -/
noncomputable def singletonBlockEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (r * S.card + E)) ≃ Fin (2 * E) ⊕ (↥S × Fin (2 * r)) :=
  (finCongr (by omega)).trans <|
    finSumFinEquiv.symm.trans <|
      Equiv.sumCongr (Equiv.refl (Fin (2 * E))) <|
        (evenBlockEquiv r S.card).trans
          ((S.orderIsoOfFin rfl).toEquiv.prodCongr (Equiv.refl (Fin (2 * r))))

/-- At full support, use the ambient finite indices directly. -/
noncomputable def singletonBlockUnivEquiv (E n : ℕ) :
    Fin (2 * (r * (Finset.univ : Finset (Fin n)).card + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin (2 * r)) :=
  (singletonBlockEquiv (r := r) E (Finset.univ : Finset (Fin n))).trans
    (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)).prodCongr (Equiv.refl _)))

/-- The flattened leg belonging to singleton `e`. -/
noncomputable def singletonIndex (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) : Fin (2 * (r * S.card + E)) :=
  (singletonBlockEquiv (r := r) E S).symm (Sum.inl e)

/-- The flattened local leg `l` belonging to block `v`. -/
noncomputable def blockIndex {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin (2 * r)) : Fin (2 * (r * S.card + E)) :=
  (singletonBlockEquiv (r := r) E S).symm (Sum.inr (v, l))

/-- Reason about a flattened leg by its external index or its block
and local block index. Neither sector needs to be nonempty. -/
theorem singletonBlock_cases {S : Finset (Fin N)}
    {motive : Fin (2 * (r * S.card + E)) → Prop} (p : Fin (2 * (r * S.card + E)))
    (external : ∀ e, motive (singletonIndex (r := r) E S e))
    (interaction : ∀ (v : ↥S) (l : Fin (2 * r)), motive (blockIndex (r := r) (E := E) v l)) :
    motive p := by
  obtain ⟨e | ⟨v, l⟩, rfl⟩ := (singletonBlockEquiv (r := r) E S).symm.surjective p
  · exact external e
  · exact interaction v l

@[simp]
theorem singletonIndex_val (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    (singletonIndex (r := r) E S e).val = e.val := by
  simp [singletonIndex, singletonBlockEquiv]

@[simp]
theorem blockIndex_val {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin (2 * r)) :
    (blockIndex (r := r) (E := E) v l).val =
      2 * E + l.val + (2 * r) * ((S.orderIsoOfFin rfl).symm v).val := by
  simp [blockIndex, singletonBlockEquiv,
    FiniteIndex.evenBlockEquiv, FiniteIndex.blockEquiv,
    finProdFinEquiv]
  ac_rfl

/-- Every singleton position precedes every block position in the canonical order. -/
theorem singletonIndex_lt_blockIndex {S : Finset (Fin N)}
    (e : Fin (2 * E)) (v : ↥S) (l : Fin (2 * r)) :
    singletonIndex (r := r) E S e < blockIndex (r := r) (E := E) v l := by
  simp only [Fin.lt_def, singletonIndex_val, blockIndex_val]
  have h := e.isLt
  omega

/-- The fixed block position order is lexicographic in vertex and local leg. -/
theorem blockIndex_lt_iff {S : Finset (Fin N)}
    (v w : ↥S) (l k : Fin (2 * r)) :
    blockIndex (r := r) (E := E) v l <
      blockIndex (r := r) (E := E) w k ↔
      v < w ∨ (v = w ∧ l < k) := by
  have heq : (S.orderIsoOfFin rfl).symm v = (S.orderIsoOfFin rfl).symm w ↔ v = w :=
    ⟨fun h => (S.orderIsoOfFin rfl).symm.injective h,
      fun h => congrArg (fun x => (S.orderIsoOfFin rfl).symm x) h⟩
  change (blockIndex (r := r) (E := E) v l).val <
    (blockIndex (r := r) (E := E) w k).val ↔ _
  simp only [blockIndex_val, Nat.add_assoc, Nat.add_lt_add_iff_left,
    FiniteIndex.local_add_block_mul_lt_iff, (S.orderIsoOfFin rfl).symm.lt_iff_lt, heq]

/-- Including blocks into a larger sector preserves the order of their
flattened block legs, independently of the number of singletons. -/
private theorem blockIndex_lt_of_subset
    {E' : ℕ} {T S : Finset (Fin N)} (hTS : T ⊆ S)
    (v w : ↥T) (l k : Fin (2 * r))
    (h : blockIndex (r := r) (E := E) v l <
      blockIndex (r := r) (E := E) w k) :
    blockIndex (r := r) (E := E')
        (⟨v.1, hTS v.2⟩ : ↥S) l <
      blockIndex (r := r) (E := E')
        (⟨w.1, hTS w.2⟩ : ↥S) k := by
  rw [blockIndex_lt_iff] at h ⊢
  rcases h with h | ⟨h, hlocal⟩
  · exact Or.inl h
  · subst w
    exact Or.inr ⟨rfl, hlocal⟩

/-- A flattened-leg map preserving increasing singleton slots and including blocks into the ambient support preserves the entire canonical leg order. -/
theorem singletonBlockMap_strictMono
    {E' : ℕ} {T S : Finset (Fin N)} (hTS : T ⊆ S)
    (f : Fin (2 * (r * T.card + E)) → Fin (2 * (r * S.card + E')))
    (g : Fin (2 * E) → Fin (2 * E')) (hg : StrictMono g)
    (hext : ∀ e, f (singletonIndex (r := r) E T e) =
      singletonIndex (r := r) E' S (g e))
    (hint : ∀ (v : ↥T) (l : Fin (2 * r)), f (blockIndex (r := r) (E := E) v l) =
      blockIndex (r := r) (E := E') (⟨v.1, hTS v.2⟩ : ↥S) l) :
    StrictMono f := by
  intro a b hab
  cases a using singletonBlock_cases (r := r) (S := T) (E := E) <;>
    cases b using singletonBlock_cases (r := r) (S := T) (E := E)
  · rw [hext, hext]
    simp only [Fin.lt_def, singletonIndex_val] at hab ⊢
    exact hg hab
  · rw [hext, hint]
    exact singletonIndex_lt_blockIndex _ _ _
  · exact (not_lt_of_ge (singletonIndex_lt_blockIndex _ _ _).le hab).elim
  · rw [hint, hint]
    exact blockIndex_lt_of_subset hTS _ _ _ _ hab

variable {T : Finset (Fin N)} {M : ℕ} {U : Finset (Fin M)}

/-- Relabeling the blocks relabels the flattened legs. -/
noncomputable def singletonBlockCongr (e : ↥T ≃ ↥U) :
    Fin (2 * (r * T.card + E)) ≃ Fin (2 * (r * U.card + E)) :=
  (singletonBlockEquiv (r := r) E T).trans
    ((Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (e.prodCongr (Equiv.refl (Fin (2 * r))))).trans
      (singletonBlockEquiv (r := r) E U).symm)

/-- Relabeling blocks leaves every singleton at
its original singleton index. -/
@[simp]
theorem singletonBlockCongr_singletonIndex
    (e : ↥T ≃ ↥U) (x : Fin (2 * E)) :
    singletonBlockCongr (r := r) (E := E) e
      (singletonIndex (r := r) E T x) =
      singletonIndex (r := r) E U x := by
  apply (singletonBlockEquiv (r := r) E U).injective
  simp [singletonBlockCongr, singletonIndex]

/-- Relabeling an even-width block does not change the
corresponding local block leg number. -/
@[simp]
theorem singletonBlockCongr_blockIndex
    (e : ↥T ≃ ↥U) (v : ↥T) (i : Fin (2 * r)) :
    singletonBlockCongr (r := r) (E := E) e
      (blockIndex (r := r) (E := E) v i) =
      blockIndex (r := r) (E := E) (e v) i := by
  apply (singletonBlockEquiv (r := r) E U).injective
  simp [singletonBlockCongr, blockIndex]

/-- The vertex incident to a flattened singleton/block position. -/
noncomputable abbrev singletonBlockVertex {E : ℕ} {S : Finset (Fin N)}
    (leg : Fin (2 * (r * S.card + E))) : (Fin (2 * E) ⊕ ↥S) :=
  Sum.map id Prod.fst (singletonBlockEquiv (r := r) E S leg)

@[simp]
theorem singletonBlockVertex_singletonIndex (E : ℕ) (S : Finset (Fin N))
    (e : Fin (2 * E)) :
    singletonBlockVertex (r := r) (singletonIndex (r := r) E S e) =
      (Sum.inl e : (Fin (2 * E) ⊕ ↥S)) := by
  simp [singletonBlockVertex, singletonIndex]

@[simp]
theorem singletonBlockVertex_blockIndex {E : ℕ} {S : Finset (Fin N)}
    (v : ↥S) (l : Fin (2 * r)) :
    singletonBlockVertex (r := r) (blockIndex (r := r) (E := E) v l) =
      (Sum.inr v : (Fin (2 * E) ⊕ ↥S)) := by
  simp [singletonBlockVertex, blockIndex]

/-- Split flattened singleton/block coordinates at a subset of the blocks.
All singleton coordinates remain in the left sector. -/
noncomputable def singletonBlockSplitEquiv
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Fin (2 * (r * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin (2 * r)) ≃ Fin (2 * (r * S.card + E)) :=
  (Equiv.sumCongr (singletonBlockEquiv (r := r) E T)
    (Equiv.sigmaEquivProd ↥(S \ T) (Fin (2 * r)))).trans
    (((Equiv.sumAssoc (Fin (2 * E)) (↥T × Fin (2 * r)) (↥(S \ T) × Fin (2 * r))).trans
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
        ((Equiv.sumProdDistrib (↥T) (↥(S \ T)) (Fin (2 * r))).symm.trans
          (Equiv.prodCongr (Combinatorics.subsetSumSdiffEquiv h) (Equiv.refl (Fin (2 * r))))))).trans
      (singletonBlockEquiv (r := r) E S).symm)

/-- Inclusion of either singleton or block coordinates in the left side of the split. -/
@[simp]
theorem singletonBlockSplitEquiv_inl
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (x : Fin (2 * E) ⊕ (↥T × Fin (2 * r))) :
    singletonBlockSplitEquiv (r := r) (E := E) h
        (Sum.inl ((singletonBlockEquiv (r := r) E T).symm x)) =
      (singletonBlockEquiv (r := r) E S).symm
        (Sum.map id (Prod.map (fun v : ↥T => (⟨v.1, h v.2⟩ : ↥S)) id) x) := by
  rcases x with e | ⟨v, l⟩ <;> simp [singletonBlockSplitEquiv]

/-- The right sector preserves both the ambient block and its local index. -/
@[simp]
theorem singletonBlockSplitEquiv_inr
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥(S \ T)) (l : Fin (2 * r)) :
    singletonBlockSplitEquiv (r := r) (E := E) h (Sum.inr ⟨v, l⟩) =
      blockIndex (r := r) (E := E)
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ l := by
  simp [singletonBlockSplitEquiv, blockIndex]

section Family

variable {ι : Type*} {S : Finset (Fin N)}
    {pairs : ι → ℕ} {slots : ι → Finset (Fin N)}
    (source : Fin (2 * E) ≃ Σ B : ι, Fin (2 * pairs B))
    (interaction : ↥S ≃ Σ B : ι, ↥(slots B))

/-- Flatten arbitrary independently assigned sectors. In particular, a block
may contain only uniform blocks or only singletons. -/
noncomputable def singletonBlockFamilyEquiv :
    Fin (2 * (r * S.card + E)) ≃
      Σ B : ι, Fin (2 * (r * (slots B).card + pairs B)) := by
  classical
  let eInt := (interaction.prodCongr (Equiv.refl (Fin (2 * r)))).trans
    (Equiv.sigmaProdDistrib (fun B : ι => ↥(slots B)) (Fin (2 * r)))
  exact ((singletonBlockEquiv (r := r) E S).trans
    (Equiv.sumCongr source eInt)).trans <|
    (Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight (fun B =>
      (singletonBlockEquiv (r := r) (pairs B) (slots B)).symm))

/-- Vertex coordinates associated with the same arbitrary family of sectors. -/
noncomputable def singletonBlockFamilyVertexEquiv :
    (Fin (2 * E) ⊕ ↥S) ≃ Σ B : ι, (Fin (2 * pairs B) ⊕ ↥(slots B)) :=
  (Equiv.sumCongr source interaction).trans (Equiv.sigmaSumDistrib _ _).symm

@[simp]
theorem singletonBlockFamilyEquiv_singletonIndex (e : Fin (2 * E)) :
    singletonBlockFamilyEquiv (r := r) source interaction (singletonIndex (r := r) E S e) =
      ⟨(source e).1,
        singletonIndex (r := r) (pairs (source e).1) (slots (source e).1) (source e).2⟩ := by
  simp [singletonBlockFamilyEquiv, singletonIndex, Equiv.sigmaSumDistrib, Sigma.map]

@[simp]
theorem singletonBlockFamilyEquiv_blockIndex (v : ↥S) (i : Fin (2 * r)) :
    singletonBlockFamilyEquiv (r := r) source interaction (blockIndex (r := r) (E := E) v i) =
      ⟨(interaction v).1,
        blockIndex (r := r) (E := pairs (interaction v).1) (interaction v).2 i⟩ := by
  simp [singletonBlockFamilyEquiv, blockIndex, Equiv.sigmaSumDistrib, Sigma.map]

@[simp]
theorem singletonBlockFamilyEquiv_symm_singletonIndex (B : ι) (e : Fin (2 * pairs B)) :
    (singletonBlockFamilyEquiv (r := r) source interaction).symm
      ⟨B, singletonIndex (r := r) (pairs B) (slots B) e⟩ =
      singletonIndex (r := r) E S (source.symm ⟨B, e⟩) := by
  rw [Equiv.symm_apply_eq, singletonBlockFamilyEquiv_singletonIndex, Equiv.apply_symm_apply]

@[simp]
theorem singletonBlockFamilyEquiv_symm_blockIndex (B : ι) (v : ↥(slots B)) (l : Fin (2 * r)) :
    (singletonBlockFamilyEquiv (r := r) source interaction).symm
      ⟨B, blockIndex (r := r) (E := pairs B) v l⟩ =
      blockIndex (r := r) (E := E) (interaction.symm ⟨B, v⟩) l := by
  rw [Equiv.symm_apply_eq, singletonBlockFamilyEquiv_blockIndex, Equiv.apply_symm_apply]

/-- The family leg and vertex equivalences retain the same incident vertex. -/
theorem singletonBlockFamilyVertexEquiv_vertex (leg : Fin (2 * (r * S.card + E))) :
    singletonBlockFamilyVertexEquiv source interaction (singletonBlockVertex (r := r) leg) =
      ⟨(singletonBlockFamilyEquiv (r := r) source interaction leg).1,
        singletonBlockVertex (r := r) (singletonBlockFamilyEquiv (r := r) source interaction leg).2⟩ := by
  cases leg using singletonBlock_cases (r := r) (S := S) (E := E)
  · rw [singletonBlockFamilyEquiv_singletonIndex]
    simp [singletonBlockFamilyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]
  · rw [singletonBlockFamilyEquiv_blockIndex]
    simp [singletonBlockFamilyVertexEquiv, Equiv.sigmaSumDistrib, Sigma.map]

end Family

/-- The increasing support-slot standardization preserves the actual flattened
leg positions. Neither the singleton positions nor the even-width blocks are
permuted within their sectors. -/
theorem singletonBlockCongr_standardize
    (T : Finset (Fin N)) :
    singletonBlockCongr (r := r) (E := E)
      (standardSlotEquiv T rfl) =
      finCongr (by simp) := by
  refine Equiv.ext fun p => Fin.ext ?_
  cases p using singletonBlock_cases (r := r) (S := T) (E := E)
  · rw [singletonBlockCongr_singletonIndex, finCongr_apply_coe,
      singletonIndex_val, singletonIndex_val]
  · rw [singletonBlockCongr_blockIndex, finCongr_apply_coe,
      blockIndex_val, blockIndex_val,
      univ_orderIsoOfFin_symm_val]
    rfl

end SingletonBlock

end FiniteIndex
end Combinatorics
