import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

set_option linter.style.header false

/-!
# Permutation signs via finite families of slots

Fiberwise permutations have the product of their fiber signs. The relative sign of two
slot enumerations can also be computed by gathering inversions along the same dependent
sum. Neither the local slots nor the family index need an order.
-/

namespace Equiv.Perm

private theorem sign_sigmaCongrRight_mulSingle
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (i : ι) (p : Equiv.Perm (β i)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight (Pi.mulSingle (M := fun i => Equiv.Perm (β i)) i p)) =
      Equiv.Perm.sign p := by
  classical
  have hperm :
      Equiv.sigmaCongrRight (Pi.mulSingle (M := fun i => Equiv.Perm (β i)) i p) =
        p.extendDomain (Equiv.sigmaSubtype i).symm := by
    apply Equiv.ext
    rintro ⟨j, x⟩
    by_cases hji : j = i
    · subst j
      change
        ⟨i, (Pi.mulSingle (M := fun i => Equiv.Perm (β i)) i p) i x⟩ =
          (p.extendDomain (Equiv.sigmaSubtype i).symm) (((Equiv.sigmaSubtype i).symm x).1)
      rw [Equiv.Perm.extendDomain_apply_image]
      simp [Equiv.sigmaSubtype]
    · rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ (by simpa using hji)]
      simp [hji]
  rw [hperm, Equiv.Perm.sign_extendDomain]

/-- For a finite family of finite types, the sign of the fiberwise permutation is the
product of the signs of its component permutations. -/
theorem sign_sigmaCongrRight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]
    (p : ∀ i, Equiv.Perm (β i)) :
    Equiv.Perm.sign (Equiv.sigmaCongrRight p) =
      ∏ i, Equiv.Perm.sign (p i) := by
  classical
  let rhs : (∀ i, Equiv.Perm (β i)) →* ℤˣ :=
    { toFun := fun q => ∏ i, Equiv.Perm.sign (q i)
      map_one' := by simp
      map_mul' := fun q r => by simp [Finset.prod_mul_distrib] }
  have hhom : Equiv.Perm.sign.comp (Equiv.Perm.sigmaCongrRightHom β) = rhs := by
    apply MonoidHom.pi_ext
    intro i q
    change Equiv.Perm.sign (Equiv.sigmaCongrRight (Pi.mulSingle i q)) =
      ∏ j, Equiv.Perm.sign (Pi.mulSingle (M := fun i => Equiv.Perm (β i)) i q j)
    rw [sign_sigmaCongrRight_mulSingle, Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  exact DFunLike.congr_fun hhom p

end Equiv.Perm

namespace Combinatorics

/-- Changing the source and target coordinates of an equivalence multiplies the signs of
the two coordinate permutations in the relative permutation. -/
theorem sign_relative_equiv_trans {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (fixed : α ≃ β) (localPerm : Equiv.Perm α) (globalPerm : Equiv.Perm β) :
    Equiv.Perm.sign (fixed.symm.trans (localPerm.trans (fixed.trans globalPerm))) =
      Equiv.Perm.sign globalPerm * Equiv.Perm.sign localPerm := by
  change Equiv.Perm.sign (((fixed.symm.trans localPerm).trans fixed).trans globalPerm) = _
  rw [Equiv.Perm.sign_trans, Equiv.Perm.sign_symm_trans_trans]

/-- The inversions of `e.symm.trans f`, grouped by the source blocks of the first and
second element of each inversion. The first element precedes the second in `e` but
follows it in `f`. Diagonal terms count within-block inversions. -/
noncomputable def relativeBlockInversionCount
    {ι : Type*} {F : ι → Type*} [∀ i, Fintype (F i)] {n : ℕ}
    (e f : (Σ i, F i) ≃ Fin n) (i j : ι) : ℕ :=
  ∑ p : F i, ∑ q : F j,
    if e ⟨i, p⟩ < e ⟨j, q⟩ then
      if f ⟨j, q⟩ < f ⟨i, p⟩ then 1 else 0
    else 0

/-- The sign of the relative permutation is `(-1)` to its inversion number,
expressed as a sum over ordered block pairs. -/
theorem sign_relative_eq_pow_relativeBlockInversionCount
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ i, Fintype (F i)] {n : ℕ}
    (e f : (Σ i, F i) ≃ Fin n) :
    Equiv.Perm.sign (e.symm.trans f) = (-1 : ℤˣ) ^
      (∑ i : ι, ∑ j : ι, relativeBlockInversionCount e f i j) := by
  classical
  let π : Equiv.Perm (Fin n) := e.symm.trans f
  change Equiv.Perm.sign π = _
  have hπ (x : Σ i, F i) : π (e x) = f x := by simp [π]
  simp only [relativeBlockInversionCount, ← hπ]
  have hsign : Equiv.Perm.sign π = (-1 : ℤˣ) ^
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, if π j < π i then 1 else 0) := by
    rw [Equiv.Perm.sign_eq_prod_prod_Ioi, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (π.injective.ne (Finset.mem_Ioi.mp hj).ne) with h | h <;>
      simp [h, asymm h]
  rw [hsign]
  congr 1
  simp_rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  exact Finset.sum_comm

/-- If the source enumeration places blocks in increasing order, only diagonal
and strictly upper-triangular block inversion counts contribute to the sign.
No order condition on the target enumeration or local slots is required. -/
theorem sign_relative_eq_pow_orderedFamilyInversions
    {m n : ℕ} {F : Fin m → Type*} [∀ i, Fintype (F i)]
    (e f : (Σ i, F i) ≃ Fin n)
    (h : ∀ i j : Fin m, j < i → ∀ (p : F i) (q : F j),
      ¬ e ⟨i, p⟩ < e ⟨j, q⟩) :
    Equiv.Perm.sign (e.symm.trans f) =
      (-1 : ℤˣ) ^ (∑ i : Fin m, relativeBlockInversionCount e f i i) *
        (-1 : ℤˣ) ^ (∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
          relativeBlockInversionCount e f i j) := by
  classical
  rw [sign_relative_eq_pow_relativeBlockInversionCount, ← pow_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.add_sum_Ioi_eq_sum_Ici]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
  have hji : j < i := lt_of_not_ge (fun hij => hj (Finset.mem_Ici.mpr hij))
  simp [relativeBlockInversionCount, h i j hji]

end Combinatorics
