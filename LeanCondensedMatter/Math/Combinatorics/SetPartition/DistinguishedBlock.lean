import LeanCondensedMatter.Math.Combinatorics.SetPartition.FinpartitionProduct
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum

set_option linter.style.header false

/-!
# Decomposing a set partition at a distinguished block

A partition of a finite set with a distinguished element is equivalent to the block containing that
element together with a partition of its complement. These results are pure set-partition
combinatorics and support recurrence arguments such as the power-series/cumulant bridge.
-/

open scoped BigOperators

namespace Finpartition

variable {α : Type*} [DecidableEq α]

/-- A subset of `s` containing the distinguished element `a`. -/
def BlockContaining (s : Finset α) (a : α) :=
  {B : Finset α // B ⊆ s ∧ a ∈ B}

noncomputable instance blockContainingFintype (s : Finset α) (a : α) :
    Fintype (BlockContaining s a) := by
  classical
  have hsub : {B : Finset α | B ⊆ s ∧ a ∈ B} ⊆ (↑s.powerset : Set (Finset α)) := by
    intro B hB
    change B ⊆ s ∧ a ∈ B at hB
    exact Finset.mem_powerset.mpr hB.1
  exact (s.powerset.finite_toSet.subset hsub).fintype

/-- Blocks containing `a` correspond to subsets of `s.erase a`. -/
def blockContainingEquivPowerset (s : Finset α) (a : α) (ha : a ∈ s) :
    BlockContaining s a ≃ {T : Finset α // T ∈ (s.erase a).powerset} where
  toFun B := ⟨B.1.erase a,
    Finset.mem_powerset.mpr (Finset.erase_subset_erase a B.2.1)⟩
  invFun T := ⟨insert a T.1, by
    constructor
    · rw [Finset.insert_subset_iff]
      exact ⟨ha, (Finset.mem_powerset.mp T.2).trans (Finset.erase_subset _ _)⟩
    · exact Finset.mem_insert_self _ _⟩
  left_inv B := Subtype.ext (Finset.insert_erase B.2.2)
  right_inv T := Subtype.ext <| Finset.erase_insert <|
    fun h => Finset.notMem_erase a s ((Finset.mem_powerset.mp T.2) h)

private theorem insert_part_parts_avoid {s : Finset α} (P : Finpartition s) {a : α}
    (ha : a ∈ s) :
    insert (P.part a) (P.avoid (P.part a)).parts = P.parts := by
  classical
  have hp : P.part a ∈ P.parts := P.part_mem.mpr ha
  have hmap :
      (P.parts.erase (P.part a)).image (· \ P.part a) =
        P.parts.erase (P.part a) :=
    (Finset.image_congr (g := id) (fun B hB =>
      (P.disjoint (Finset.mem_of_mem_erase hB) hp
        (Finset.ne_of_mem_erase hB)).sdiff_eq_left)).trans Finset.image_id
  change insert (P.part a) ((P.parts.image (· \ P.part a)).erase ∅) = P.parts
  rw [← Finset.insert_erase hp, Finset.image_insert, hmap]
  simp [hp]

private theorem avoid_extend_eq {s B : Finset α} {a : α}
    (hBsub : B ⊆ s) (haB : a ∈ B) (Q : Finpartition (s \ B)) :
    (Q.extend (Finset.ne_empty_of_mem haB) disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset hBsub)).avoid B = Q := by
  classical
  have hmap : Q.parts.image (· \ B) = Q.parts :=
    (Finset.image_congr (g := id) (fun D hD =>
      (disjoint_sdiff_self_left.mono_left (Q.le hD)).sdiff_eq_left)).trans
      Finset.image_id
  apply Finpartition.ext
  change ((insert B Q.parts).image (· \ B)).erase ∅ = Q.parts
  simp [Finset.image_insert, hmap]

/-- A partition is equivalent to its distinguished block and a partition of the complement. -/
def distinguishedBlockEquiv (s : Finset α) (a : α) (ha : a ∈ s) :
    Finpartition s ≃ Σ B : BlockContaining s a, Finpartition (s \ B.1) where
  toFun P := ⟨⟨P.part a, P.part_subset a, P.mem_part ha⟩, P.avoid (P.part a)⟩
  invFun x := x.2.extend (Finset.ne_empty_of_mem x.1.2.2) disjoint_sdiff_self_left
    (Finset.sdiff_union_of_subset x.1.2.1)
  left_inv P := by
    apply Finpartition.ext
    change insert (P.part a) (P.avoid (P.part a)).parts = P.parts
    exact insert_part_parts_avoid P ha
  right_inv x := by
    rcases x with ⟨B, Q⟩
    let P := Q.extend (Finset.ne_empty_of_mem B.2.2) disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset B.2.1)
    have hpart : P.part a = B.1 :=
      P.part_eq_of_mem (Finset.mem_insert_self _ _) B.2.2
    apply Sigma.ext (Subtype.ext hpart)
    change HEq (P.avoid (P.part a)) Q
    rw [hpart]
    exact heq_of_eq (avoid_extend_eq B.2.1 B.2.2 Q)


private theorem card_parts_distinguishedBlockEquiv_symm
    {s : Finset α} {a : α} (ha : a ∈ s)
    (x : Σ B : BlockContaining s a, Finpartition (s \ B.1)) :
    ((distinguishedBlockEquiv s a ha).symm x).parts.card = x.2.parts.card + 1 := by
  rcases x with ⟨B, Q⟩
  change
    (Q.extend (Finset.ne_empty_of_mem B.2.2) disjoint_sdiff_self_left
      (Finset.sdiff_union_of_subset B.2.1)).parts.card = Q.parts.card + 1
  exact card_extend Q B.1 s

/-- Partitions of `s` with `k + 1` blocks are equivalent to a choice of the block containing
`a` together with a `k`-block partition of its complement. -/
def partsCardSuccEquiv
    {s : Finset α} {a : α} (ha : a ∈ s) (k : ℕ) :
    {P : Finpartition s // P.parts.card = k + 1} ≃
      Σ B : BlockContaining s a,
        {Q : Finpartition (s \ B.1) // Q.parts.card = k} := by
  let e := distinguishedBlockEquiv s a ha
  refine (Equiv.subtypeEquiv e (q := fun x => x.2.parts.card = k) ?_).trans {
    toFun := fun x => ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
    invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    left_inv := by
      rintro ⟨⟨i, b⟩, hb⟩
      rfl
    right_inv := by
      rintro ⟨i, ⟨b, hb⟩⟩
      rfl
  }
  intro P
  have hcard : P.parts.card = (e P).2.parts.card + 1 := by
    simpa [e] using card_parts_distinguishedBlockEquiv_symm ha (e P)
  omega

section Monoid

variable {M : Type*} [CommMonoid M]

/-- The product over partition blocks splits at the distinguished block. -/
theorem partitionProduct_distinguishedBlockEquiv_symm
    (κ : Finset α → M) {s : Finset α} {a : α} (ha : a ∈ s)
    (x : Σ B : BlockContaining s a, Finpartition (s \ B.1)) :
    partitionProduct κ ((distinguishedBlockEquiv s a ha).symm x) =
      κ x.1.1 * partitionProduct κ x.2 := by
  classical
  rcases x with ⟨B, Q⟩
  change (∏ C ∈ insert B.1 Q.parts, κ C) =
    κ B.1 * ∏ C ∈ Q.parts, κ C
  rw [Finset.prod_insert]
  intro hB
  have haDiff : a ∈ s \ B.1 := Q.le hB B.2.2
  exact (Finset.mem_sdiff.mp haDiff).2 B.2.2

end Monoid

section Semiring

variable {R : Type*} [CommSemiring R]

omit [DecidableEq α] in
/-- Reindex a cardinality-dependent sum over distinguished blocks by their size. -/
theorem sum_blockContaining_card (s : Finset α) (a : α) (ha : a ∈ s)
    (f : ℕ → R) :
    (∑ B : BlockContaining s a, f B.1.card) =
      ∑ k ∈ Finset.range s.card,
        (Nat.choose (s.card - 1) k : R) * f (k + 1) := by
  classical
  rw [← Equiv.sum_comp (blockContainingEquivPowerset s a ha).symm]
  change (∑ T : {T : Finset α // T ∈ (s.erase a).powerset},
      f (insert a T.1).card) = _
  rw [← Finset.sum_subtype (s.erase a).powerset (fun _ => Iff.rfl)
    (fun T => f (insert a T).card)]
  calc
    (∑ T ∈ (s.erase a).powerset, f (insert a T).card) =
        ∑ T ∈ (s.erase a).powerset, f (T.card + 1) := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.card_insert_of_notMem (fun haT =>
        Finset.notMem_erase a s ((Finset.mem_powerset.mp hT) haT))]
    _ = _ := by
      have hcard : s.card - 1 + 1 = s.card := by
        simpa only [Finset.card_erase_of_mem ha] using Finset.card_erase_add_one ha
      rw [Finset.sum_powerset_apply_card (f := fun n => f (n + 1)),
        Finset.card_erase_of_mem ha, hcard]
      simp only [nsmul_eq_mul]

/-- A cardinality-dependent weighted sum over distinguished blocks, with the complement
entering only through its cardinality. -/
theorem sum_blockContaining_card_mul
    {s : Finset α} {a : α} (ha : a ∈ s) (f g : ℕ → R) :
    (∑ B : BlockContaining s a, f B.1.card * g (s \ B.1).card) =
      ∑ j ∈ Finset.range s.card,
        (Nat.choose (s.card - 1) j : R) *
          f (j + 1) * g (s.card - (j + 1)) := by
  classical
  calc
    _ = ∑ B : BlockContaining s a, f B.1.card * g (s.card - B.1.card) := by
      apply Fintype.sum_congr
      intro B
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr B.2.1]
    _ = _ := by
      simpa only [mul_assoc] using
        sum_blockContaining_card s a ha (fun j => f j * g (s.card - j))

private theorem partitionProduct_partsCardSuccEquiv_symm
    (m : Finset α → R) {s : Finset α} {a : α} (ha : a ∈ s) (k : ℕ)
    (x : Σ B : BlockContaining s a,
      {Q : Finpartition (s \ B.1) // Q.parts.card = k}) :
    partitionProduct m
        ((partsCardSuccEquiv ha k).symm x).1 =
      m x.1.1 * partitionProduct m x.2.1 := by
  rcases x with ⟨B, Q⟩
  change
    partitionProduct m
      ((distinguishedBlockEquiv s a ha).symm ⟨B, Q.1⟩) =
        m B.1 * partitionProduct m Q.1
  exact partitionProduct_distinguishedBlockEquiv_symm m ha ⟨B, Q.1⟩

/-- Characterization of evaluated partial exponential Bell polynomials by their standard
recurrence (Comtet, *Advanced Combinatorics*, §3.3). A cardinality-indexed family satisfying
the recurrence equals the sum of block weights over partitions with the prescribed block count. -/
theorem sum_partitionProduct_partsCard_eq_of_recurrence
    (f : ℕ → R) (g : ℕ → ℕ → R)
    (h00 : g 0 0 = 1) (h0s : ∀ k, g 0 (k + 1) = 0)
    (hs0 : ∀ n, g (n + 1) 0 = 0)
    (hstep : ∀ n k, g (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * f (j + 1) * g (n - j) k)
    (s : Finset α) (k : ℕ) :
    g s.card k =
      ∑ π : {π : Finpartition s // π.parts.card = k},
        partitionProduct (fun T : Finset α => f T.card) π.1 := by
  classical
  revert k
  refine Finset.strongInductionOn s ?_
  intro s ih k
  by_cases hs : s = ∅
  · subst s
    cases k with
    | zero =>
        letI : Unique (Finpartition (∅ : Finset α)) :=
          inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
        letI : Unique {π : Finpartition (∅ : Finset α) // π.parts.card = 0} := {
          default := ⟨default, by simp⟩
          uniq := by
            intro π
            apply Subtype.ext
            exact Subsingleton.elim _ _
        }
        have hparts :
            (default :
              {π : Finpartition (∅ : Finset α) // π.parts.card = 0}).1.parts = ∅ := by
          exact (parts_eq_empty_iff
            (P := (default :
              {π : Finpartition (∅ : Finset α) // π.parts.card = 0}).1)).2 rfl
        simp [h00, partitionProduct, hparts]
    | succ k =>
        letI : IsEmpty {π : Finpartition (∅ : Finset α) // π.parts.card = k + 1} :=
          ⟨fun π => by
            have hparts : π.1.parts = ∅ :=
              (parts_eq_empty_iff (P := π.1)).2 rfl
            have hcard : π.1.parts.card = 0 := by simp [hparts]
            exact Nat.ne_of_gt (Nat.zero_lt_succ k) (π.2.symm.trans hcard)⟩
        simp [h0s]
  · cases k with
    | zero =>
        letI : IsEmpty {π : Finpartition s // π.parts.card = 0} :=
          ⟨fun π => by
            have hne : π.1.parts.Nonempty := π.1.parts_nonempty hs
            exact (Finset.card_ne_zero.mpr hne) π.2⟩
        have hpos : 0 < s.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
        cases hn : s.card with
        | zero => omega
        | succ n => simp [hs0]
    | succ k =>
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        rw [← Equiv.sum_comp (partsCardSuccEquiv ha k).symm]
        rw [Fintype.sum_sigma]
        simp_rw [partitionProduct_partsCardSuccEquiv_symm
          (fun T : Finset α => f T.card) ha k]
        have hsmall : ∀ B : BlockContaining s a,
            (∑ Q : {Q : Finpartition (s \ B.1) // Q.parts.card = k},
                partitionProduct
                  (fun T : Finset α => f T.card) Q.1) =
              g (s \ B.1).card k := by
          intro B
          exact (ih (s \ B.1) (Finset.sdiff_ssubset B.2.1 ⟨a, B.2.2⟩) k).symm
        simp_rw [← Finset.mul_sum, hsmall]
        symm
        rw [sum_blockContaining_card_mul ha f (fun n => g n k)]
        have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, ha⟩
        let n := s.card - 1
        have hcard : s.card = n + 1 := by
          dsimp [n]
          omega
        rw [hcard]
        simpa [Nat.add_sub_add_right, mul_assoc] using (hstep n k).symm


end Semiring

end Finpartition
