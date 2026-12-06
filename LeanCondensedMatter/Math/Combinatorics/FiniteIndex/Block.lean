import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.OfFn
import Mathlib.Order.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option linter.style.header false

/-!
# Fixed-width finite block indexing

Mathlib supplies `finProdFinEquiv : Fin n × Fin k ≃ Fin (n * k)`. This module packages its
inverse together with an arbitrary equality for the total cardinality and records the coordinate and
order facts needed when a flat finite index is viewed as a block index plus a local index.
-/

namespace Combinatorics
namespace FiniteIndex

/-- Identify a flat finite index with a block index and a fixed-width local index. -/
def blockEquiv {total n k : ℕ} (h : total = n * k) : Fin total ≃ Fin n × Fin k :=
  (finCongr h).trans (finProdFinEquiv (m := n) (n := k)).symm

/-- The row-major coordinate `i * k + j` lies in the `n * k` flattened block range. -/
theorem blockCoordinate_lt {n k : ℕ} (i : Fin n) (j : Fin k) :
    (i : ℕ) * k + (j : ℕ) < n * k := by
  calc
    (i : ℕ) * k + (j : ℕ) < (i : ℕ) * k + k := Nat.add_lt_add_left j.isLt _
    _ = ((i : ℕ) + 1) * k := by rw [Nat.succ_mul]
    _ ≤ n * k := Nat.mul_le_mul_right k i.isLt

/-- The block equivalence sends the flat coordinate `i * k + j` to `(i, j)`. -/
theorem blockEquiv_cast_mul_add {total n k : ℕ} (h : total = n * k)
    (i : Fin n) (j : Fin k) :
    blockEquiv h
        (Fin.cast h.symm ⟨(i : ℕ) * k + (j : ℕ), blockCoordinate_lt i j⟩) = (i, j) := by
  simp only [blockEquiv, Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  simp only [finProdFinEquiv, Equiv.coe_fn_mk]
  ac_rfl

/-- Enumerating a fixed-width block family in row-major order concatenates its block lists. -/
theorem ofFn_blockEquiv {α : Type*} {total n k : ℕ} (h : total = n * k)
    (f : Fin n → Fin k → α) :
    List.ofFn (fun p => f (blockEquiv h p).1 (blockEquiv h p).2) =
      (List.ofFn fun i => List.ofFn (f i)).flatten := by
  rw [List.ofFn_congr h, List.ofFn_mul]
  simp only [blockEquiv_cast_mul_add h]

/-- Row-major flattening preserves the ordered product of the block products, without
commutativity of the factors. -/
theorem prod_ofFn_blockEquiv {α : Type*} [Monoid α] {total n k : ℕ}
    (h : total = n * k) (f : Fin n → Fin k → α) :
    (List.ofFn fun p => f (blockEquiv h p).1 (blockEquiv h p).2).prod =
      (List.ofFn fun i => (List.ofFn (f i)).prod).prod := by
  rw [ofFn_blockEquiv h, List.prod_flatten, List.map_ofFn]
  rfl

/-- Increasing enumeration of a dependent block family with the specified total size. -/
noncomputable def dependentBlockOrderIso {n total : ℕ} (size : Fin n → ℕ)
    (h : (∑ i, size i) = total) : Fin total ≃o Lex (Σ i : Fin n, Fin (size i)) :=
  let I := Lex (Σ i : Fin n, Fin (size i))
  let S : Finset I := Finset.univ
  (S.orderIsoOfFin (by
    change (Finset.univ : Finset I).card = total
    rw [Finset.card_univ,
      Fintype.card_congr (ofLex : I ≃ (Σ i : Fin n, Fin (size i))), Fintype.card_sigma]
    simpa only [Fintype.card_fin] using h)).trans
    { toEquiv := Equiv.subtypeUnivEquiv (fun x : I => Finset.mem_univ x)
      map_rel_iff' := Iff.rfl }

/-- Enumerating a dependent block family in lexicographic order concatenates its local
lists. The result is independent of the increasing enumeration used, including empty blocks. -/
theorem ofFn_dependentBlockOrderIso {α : Type*} {n total : ℕ} {size : Fin n → ℕ}
    (e : Fin total ≃o Lex (Σ i : Fin n, Fin (size i)))
    (f : ∀ i, Fin (size i) → α) :
    List.ofFn (fun p => f (e.toEquiv p).1 (e.toEquiv p).2) =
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
      rw [lhs, List.map_ofFn]
      rfl
    _ = rhs.map g := congrArg (List.map g) he
    _ = _ := by
      rw [rhs, List.map_flatten, List.map_ofFn]
      apply congrArg List.flatten
      apply congrArg List.ofFn
      funext i
      change (block i).map g = List.ofFn (f i)
      rw [block, List.map_ofFn]
      rfl

/-- The ordered product of a dependent block family equals the product of its block
products, without commutativity of the factors. -/
theorem prod_ofFn_dependentBlockOrderIso {α : Type*} [Monoid α] {n total : ℕ}
    {size : Fin n → ℕ} (e : Fin total ≃o Lex (Σ i : Fin n, Fin (size i)))
    (f : ∀ i, Fin (size i) → α) :
    (List.ofFn fun p => f (e.toEquiv p).1 (e.toEquiv p).2).prod =
      (List.ofFn fun i => (List.ofFn (f i)).prod).prod := by
  rw [ofFn_dependentBlockOrderIso e f, List.prod_flatten, List.map_ofFn]
  rfl

/-- Every flat finite index is the block coordinate obtained from its block/local projections. -/
theorem eq_cast_mul_add_blockEquiv {total n k : ℕ} (h : total = n * k) (p : Fin total) :
    p = Fin.cast h.symm
      ⟨(blockEquiv h p).1 * k + (blockEquiv h p).2,
        blockCoordinate_lt (blockEquiv h p).1 (blockEquiv h p).2⟩ := by
  have heq := blockEquiv_cast_mul_add h (blockEquiv h p).1 (blockEquiv h p).2
  rw [Prod.mk.eta] at heq
  exact ((blockEquiv h).injective heq).symm

private theorem blockEquiv_reconstruct_val {total n k : ℕ} (h : total = n * k)
    (p : Fin total) :
    p.val = (blockEquiv h p).2.val + k * (blockEquiv h p).1.val := by
  have hp := congrArg Fin.val (eq_cast_mul_add_blockEquiv h p)
  simpa [Nat.mul_comm, Nat.add_comm] using hp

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
  change p.val < q.val ↔ _
  rw [blockEquiv_reconstruct_val h p, blockEquiv_reconstruct_val h q]
  exact local_add_block_mul_lt_iff _ _ _ _

/-- Reindex the blocks of a flattened fixed-width family without changing local coordinates. -/
def blockMap {total₁ total₂ n₁ n₂ k : ℕ}
    (h₁ : total₁ = n₁ * k) (h₂ : total₂ = n₂ * k)
    (f : Fin n₁ → Fin n₂) : Fin total₁ → Fin total₂ :=
  fun p => (blockEquiv h₂).symm (f (blockEquiv h₁ p).1, (blockEquiv h₁ p).2)

@[simp]
theorem blockEquiv_blockMap {total₁ total₂ n₁ n₂ k : ℕ}
    (h₁ : total₁ = n₁ * k) (h₂ : total₂ = n₂ * k)
    (f : Fin n₁ → Fin n₂) (p : Fin total₁) :
    blockEquiv h₂ (blockMap h₁ h₂ f p) =
      (f (blockEquiv h₁ p).1, (blockEquiv h₁ p).2) := by
  simp only [blockMap, Equiv.apply_symm_apply]

/-- An increasing map of block indices preserves the flattened row-major order
when the local index in each block is unchanged. -/
theorem blockMap_strictMono {total₁ total₂ n₁ n₂ k : ℕ}
    (h₁ : total₁ = n₁ * k) (h₂ : total₂ = n₂ * k)
    (f : Fin n₁ → Fin n₂) (hf : StrictMono f) :
    StrictMono (blockMap h₁ h₂ f) := by
  intro p q hpq
  apply (blockEquiv_lt_iff h₂ _ _).2
  simp only [blockEquiv_blockMap]
  rcases (blockEquiv_lt_iff h₁ p q).1 hpq with hblock | ⟨hsame, hlocal⟩
  · exact Or.inl (hf hblock)
  · exact Or.inr ⟨congrArg f hsame, hlocal⟩

/-- Flat coordinates in distinct blocks are ordered exactly by their block indices. -/
theorem blockEquiv_symm_lt_symm_iff_fst_lt_of_ne {total n k : ℕ}
    (h : total = n * k) (i j : Fin n) (a b : Fin k) (hij : i ≠ j) :
    (blockEquiv h).symm (i, a) < (blockEquiv h).symm (j, b) ↔ i < j := by
  have hlex := blockEquiv_lt_iff h
    ((blockEquiv h).symm (i, a)) ((blockEquiv h).symm (j, b))
  simpa [hij] using hlex

/-- Flat coordinates in the same block are ordered exactly by their local indices. -/
theorem blockEquiv_symm_lt_symm_iff_snd_lt_of_fst_eq {total n k : ℕ}
    (hcard : total = n * k) (p q : Fin n × Fin k) (h : p.1 = q.1) :
    (blockEquiv hcard).symm p < (blockEquiv hcard).symm q ↔ p.2 < q.2 := by
  have hlex := blockEquiv_lt_iff hcard ((blockEquiv hcard).symm p) ((blockEquiv hcard).symm q)
  simpa [h] using hlex

/-- Row-major coordinates for blocks of any even width, in pair-count notation. -/
def evenBlockEquiv (r n : ℕ) : Fin (2 * (r * n)) ≃ Fin n × Fin (2 * r) :=
  blockEquiv (by ac_rfl)

/-- Flatten a family with even local width in row-major order. -/
def evenBlockFamily {α : Type*} (r : ℕ) {n : ℕ}
    (f : Fin n → Fin (2 * r) → α) : Fin (2 * (r * n)) → α :=
  fun p => f (evenBlockEquiv r n p).1 (evenBlockEquiv r n p).2

/-- Flatten blocks over an arbitrary finite set, using its chosen finite enumeration. -/
noncomputable def evenBlockFinsetEquiv {α : Type*} (r : ℕ) (S : Finset α) :
    Fin (2 * (r * S.card)) ≃ ↥S × Fin (2 * r) :=
  (evenBlockEquiv r S.card).trans (((finCongr (Fintype.card_coe S)).symm.trans
    (Fintype.equivFin (↥S)).symm).prodCongr (Equiv.refl (Fin (2 * r))))

/-- Reindex the blocks by a given enumeration of the finite set. -/
noncomputable def evenBlockReindex {α : Type*} (r : ℕ) (S : Finset α) {k : ℕ}
    (order : Fin k ≃ ↥S) : Fin (2 * (r * k)) ≃ Fin (2 * (r * S.card)) :=
  (evenBlockEquiv r k).trans
    ((order.prodCongr (Equiv.refl (Fin (2 * r)))).trans (evenBlockFinsetEquiv r S).symm)

end FiniteIndex
end Combinatorics
