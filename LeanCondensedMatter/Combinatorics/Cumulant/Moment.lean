import LeanCondensedMatter.Combinatorics.SetPartition.FinpartitionProduct
import LeanCondensedMatter.Combinatorics.SetPartition.Refinement
import LeanCondensedMatter.Combinatorics.SetPartition.DistinguishedBlock
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Partition.Finpartition

set_option linter.style.header false

/-!
# Finite-set moment transform on the partition lattice

The moment transform only uses finite sums and products, so it is defined over a commutative
semiring. Möbius inversion, which needs additive inverses, lives separately in
`Combinatorics/Cumulant/Inversion.lean`.

`weightedMomentFromCumulant` additionally retains an arbitrary partition-dependent coefficient.
Unit coefficients recover the ordinary moment; arbitrary coefficients do not imply normalization
or the ordinary Möbius-inversion identities.
-/

variable {α R : Type*} [DecidableEq α] [CommSemiring R]

namespace Finpartition

/-- Moment transform of a finite-set cumulant function. -/
noncomputable def momentFromCumulant (κ : Finset α → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, partitionProduct κ π

/-- A moment formed from connected-block weights with one additional
partition-dependent (e.g. fermionic shuffle) factor. -/
noncomputable def weightedMomentFromCumulant
    (partitionWeight : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, partitionWeight S π * partitionProduct κ π

/-- Unit partition weights recover the ordinary moment transform. -/
theorem weightedMomentFromCumulant_one
    (κ : Finset α → R) (S : Finset α) :
    weightedMomentFromCumulant (fun _ _ => 1) κ S =
      momentFromCumulant κ S := by
  classical
  simp [weightedMomentFromCumulant, momentFromCumulant]


/-- A weighted moment of an empty source set is exactly its weight
on the unique (top) empty partition. The empty block product contributes one,
irrespective of the cumulant's value at the empty set.

In particular, a signed moment transform is normalized as soon as its
empty-partition sign is one. -/
@[simp]
theorem weightedMomentFromCumulant_empty
    (partitionWeight : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R) :
    weightedMomentFromCumulant partitionWeight κ ∅ =
      partitionWeight ∅ ⊤ := by
  classical
  letI : Unique (Finpartition (∅ : Finset α)) :=
    inferInstanceAs (Unique (Finpartition (⊥ : Finset α)))
  rw [weightedMomentFromCumulant, Fintype.sum_unique]
  have htop : (default : Finpartition (∅ : Finset α)) = ⊤ :=
    Subsingleton.elim _ _
  have hparts : (⊤ : Finpartition (∅ : Finset α)).parts = ∅ := by simp
  simp only [htop]
  simp [partitionProduct, hparts]

/-- The moment transform is normalized to `1` on the empty set, independently of the input
cumulant value at the empty set. -/
@[simp]
theorem momentFromCumulant_empty (κ : Finset α → R) :
    momentFromCumulant κ ∅ = 1 := by
  rw [← weightedMomentFromCumulant_one κ ∅, weightedMomentFromCumulant_empty]


/-- The top partition contributes precisely the connected weight;
all other partitions involve proper subsets. -/
theorem weightedMomentFromCumulant_eq_sum_proper_add_top
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅)
    (hTop : w S ⊤ = 1) :
    weightedMomentFromCumulant w κ S =
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) + κ S := by
  classical
  let f : Finpartition S → R := fun π => w S π * partitionProduct κ π
  change (∑ π : Finpartition S, f π) = _
  have htop : f (⊤ : Finpartition S) = κ S := by
    change w S ⊤ * partitionProduct κ (⊤ : Finpartition S) = κ S
    rw [hTop, partitionProduct_top hS, one_mul]
  rw [Fintype.sum_eq_add_sum_subtype_ne f ⊤, htop, add_comm]

/-- Vanishing on all proper subsets reduces a weighted moment to its top term. -/
theorem weightedMomentFromCumulant_eq_of_proper_zero
    (w : ∀ S : Finset α, Finpartition S → R)
    (κ : Finset α → R)
    (S : Finset α) (hS : S ≠ ∅)
    (hTop : w S ⊤ = 1)
    (hzero : ∀ B : Finset α, B ⊂ S → κ B = 0) :
    weightedMomentFromCumulant w κ S = κ S := by
  classical
  rw [weightedMomentFromCumulant_eq_sum_proper_add_top w κ S hS hTop]
  have hrest :
      (∑ π : {π : Finpartition S // π ≠ ⊤},
        w S π.1 * partitionProduct κ π.1) = 0 := by
    apply Finset.sum_eq_zero
    intro π _
    obtain ⟨B, hB⟩ := (Finpartition.parts_nonempty_iff (P := π.1)).2 hS
    have hproper : B ⊂ S := part_ssubset_of_ne_top π.1 π.2 hB
    have hprod : partitionProduct κ π.1 = 0 := by
      unfold partitionProduct
      exact Finset.prod_eq_zero hB (hzero B hproper)
    rw [hprod, mul_zero]
  rw [hrest, zero_add]

/-- Multiplying each connected block by the product of its element weights
multiplies the entire weighted moment by the product over its support.
The partition weight is arbitrary; no restriction on the element weights
(such as nonvanishing) is needed. -/
theorem weightedMomentFromCumulant_mul_elementWeights
    (w : ∀ S : Finset α, Finpartition S → R)
    (a : α → R) (κ : Finset α → R) (S : Finset α) :
    weightedMomentFromCumulant w
        (fun B => (∏ x ∈ B, a x) * κ B) S =
      (∏ x ∈ S, a x) * weightedMomentFromCumulant w κ S := by
  classical
  unfold weightedMomentFromCumulant
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  simp only [partitionProduct, Finset.prod_mul_distrib, prod_prod_parts]
  ac_rfl

theorem partitionProduct_distinguishedBlockEquiv_symm
    (κ : Finset α → R) {s : Finset α} {a : α} (ha : a ∈ s)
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

/-- The moment sum splits by the block containing a distinguished element. -/
theorem momentFromCumulant_eq_sum_blockContaining (κ : Finset α → R)
    {s : Finset α} {a : α} (ha : a ∈ s) :
    momentFromCumulant κ s =
      ∑ B : BlockContaining s a,
        κ B.1 * momentFromCumulant κ (s \ B.1) := by
  classical
  rw [momentFromCumulant, ← Equiv.sum_comp (distinguishedBlockEquiv s a ha).symm,
    Fintype.sum_sigma]
  apply Fintype.sum_congr
  intro B
  simp_rw [partitionProduct_distinguishedBlockEquiv_symm κ ha]
  rw [← Finset.mul_sum]
  rfl


/-- Sum of block products over refinements factors into blockwise moments. -/
theorem sum_Iic_partitionProduct_eq (κ : Finset α → R) {S : Finset α} (π : Finpartition S) :
    (∑ ρ ∈ Finset.Iic π, partitionProduct κ ρ) = partitionProduct (momentFromCumulant κ) π := by
  classical
  calc
    _ = ∏ B : π.parts, momentFromCumulant κ (B : Finset α) := by
      apply sum_Iic_eq_prod_sum_of_bind π (partitionProduct κ)
        (fun _ q => partitionProduct κ q)
      intro Q
      rw [partitionProduct_bind, ← Finset.univ_eq_attach]
    _ = _ := Finset.prod_coe_sort π.parts (momentFromCumulant κ)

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

/-- A cardinality-indexed sequence satisfying the distinguished-block recurrence is the
finite-set moment transform of its block weights. -/
theorem momentFromCumulant_eq_of_card_recurrence
    (f g : ℕ → R) (hzero : g 0 = 1)
    (hstep : ∀ n, g (n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * f (j + 1) * g (n - j)) (s : Finset α) :
    momentFromCumulant (fun T : Finset α => f T.card) s = g s.card := by
  classical
  refine Finset.strongInductionOn s ?_
  intro s ih
  by_cases hs : s = ∅
  · subst s
    simp [hzero]
  · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    rw [momentFromCumulant_eq_sum_blockContaining _ ha]
    have hsmall (B : BlockContaining s a) :
        momentFromCumulant (fun T : Finset α => f T.card) (s \ B.1) =
          g (s \ B.1).card :=
      ih _ (Finset.sdiff_ssubset B.2.1 ⟨a, B.2.2⟩)
    simp_rw [hsmall]
    rw [sum_blockContaining_card_mul ha f g]
    let n := s.card - 1
    have hcard : s.card = n + 1 := by
      have := Finset.card_pos.mpr ⟨a, ha⟩
      dsimp [n]
      omega
    rw [hcard]
    simpa only [Nat.add_sub_cancel, Nat.add_sub_add_right] using (hstep n).symm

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

/-- A cardinality-indexed family satisfying the fixed-block recurrence equals the
sum of products of block weights over partitions of the prescribed block count. -/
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

end Finpartition
