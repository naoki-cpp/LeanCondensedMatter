import LeanCondensedMatter.Math.Combinatorics.Shuffle.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Binary
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-!
# Recursive decomposition of finite-family slot shuffles

A shuffle of `k + 1` ordered slot blocks decomposes into a binary shuffle of the head block against
all tail slots, together with a shuffle internal to the tail family. This is the combinatorial
recursion needed for the finite-family ordered-simplex product identity.
-/

namespace Combinatorics

variable {k : ℕ}

/-- Separate the head local-slot fiber from the sigma type of tail fibers. -/
private def Shuffle.headTailLocalSlotEquiv (size : Fin (k + 1) → ℕ) :
    (Σ i : Fin (k + 1), Fin (size i)) ≃
      Fin (size 0) ⊕ (Σ i : Fin k, Fin (size i.succ)) where
  toFun x := Fin.cases (fun j => Sum.inl j) (fun i j => Sum.inr ⟨i, j⟩) x.1 x.2
  invFun
    | Sum.inl j => ⟨0, j⟩
    | Sum.inr x => ⟨x.1.succ, x.2⟩
  left_inv := by
    rintro ⟨i, j⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  right_inv := by
    rintro (j | ⟨i, j⟩) <;> rfl

/-- View a family shuffle as an equivalence from the head/tail sum decomposition to ambient slots. -/
private def Shuffle.headTailSlotEquiv {size : Fin (k + 1) → ℕ}
    (shuffle : Shuffle size) :
    Fin (size 0) ⊕ (Σ i : Fin k, Fin (size i.succ)) ≃ Fin (∑ i, size i) :=
  (Shuffle.headTailLocalSlotEquiv size).symm.trans shuffle.toEquiv

/-- Combine a head-versus-tail binary shuffle with an internal tail-family shuffle. -/
noncomputable def Shuffle.cons (size : Fin (k + 1) → ℕ)
    (outer : BinaryShuffle (size 0) (∑ i : Fin k, size i.succ))
    (tail : Shuffle (Fin.tail size)) :
    Shuffle size where
  toEquiv :=
    (Shuffle.headTailLocalSlotEquiv size).trans
      ((Equiv.sumCongr (Equiv.refl _) tail.toEquiv).trans
        (outer.sumEquiv.trans
          (finCongr (Fin.sum_univ_succ size).symm)))
  strictMono := by
    intro i
    refine Fin.cases ?_ (fun r => ?_) i
    · exact (Fin.castOrderIso (Fin.sum_univ_succ size).symm).strictMono.comp (outer.strictMono false)
    · exact (Fin.castOrderIso (Fin.sum_univ_succ size).symm).strictMono.comp
        ((outer.strictMono true).comp (tail.strictMono r))

@[simp]
theorem Shuffle.cons_toEquiv_zero (size : Fin (k + 1) → ℕ)
    (outer : BinaryShuffle (size 0) (∑ i : Fin k, size i.succ))
    (tail : Shuffle (Fin.tail size))
    (j : Fin (size 0)) :
    (Shuffle.cons size outer tail).toEquiv ⟨0, j⟩ =
      finCongr (Fin.sum_univ_succ size).symm
        (outer.sumEquiv (Sum.inl j)) :=
  rfl

@[simp]
theorem Shuffle.cons_toEquiv_succ (size : Fin (k + 1) → ℕ)
    (outer : BinaryShuffle (size 0) (∑ i : Fin k, size i.succ))
    (tail : Shuffle (Fin.tail size))
    (i : Fin k) (j : Fin (size i.succ)) :
    (Shuffle.cons size outer tail).toEquiv ⟨i.succ, j⟩ =
      finCongr (Fin.sum_univ_succ size).symm
        (outer.sumEquiv (Sum.inr (tail.toEquiv ⟨i, j⟩))) :=
  rfl

/-- Ambient slots occupied by all tail blocks. -/
private def Shuffle.tailSlots {size : Fin (k + 1) → ℕ}
    (shuffle : Shuffle size) : Finset (Fin (∑ i, size i)) :=
  SumEquiv.rightImage shuffle.headTailSlotEquiv

private theorem Shuffle.card_tailSlots {size : Fin (k + 1) → ℕ}
    (shuffle : Shuffle size) :
    shuffle.tailSlots.card = ∑ i : Fin k, size i.succ := by
  simpa [Shuffle.tailSlots, Fintype.card_sigma] using
    (SumEquiv.card_rightImage shuffle.headTailSlotEquiv)

/-- Extract the shuffle internal to the tail family. -/
private noncomputable def Shuffle.tailShuffle {size : Fin (k + 1) → ℕ}
    (shuffle : Shuffle size) :
    Shuffle (Fin.tail size) where
  toEquiv := (SumEquiv.rightSubtypeEquiv shuffle.headTailSlotEquiv).trans
    (shuffle.tailSlots.orderIsoOfFin shuffle.card_tailSlots).symm.toEquiv
  strictMono := by
    intro i a b hab
    apply (shuffle.tailSlots.orderIsoOfFin shuffle.card_tailSlots).symm.strictMono
    exact shuffle.strictMono i.succ hab

/-- Extract the binary shuffle of the head block against all tail slots. -/
private noncomputable def Shuffle.outerShuffle {size : Fin (k + 1) → ℕ}
    (shuffle : Shuffle size) :
    BinaryShuffle (size 0) (∑ i : Fin k, size i.succ) := by
  refine binaryBlockShuffle ((Equiv.sumCongr (Equiv.refl _) shuffle.tailShuffle.toEquiv.symm).trans
      (shuffle.headTailSlotEquiv.trans (finCongr (Fin.sum_univ_succ size)))) ?_ ?_
  · exact (Fin.castOrderIso (Fin.sum_univ_succ size)).strictMono.comp (shuffle.strictMono 0)
  · intro a b hab
    let e := SumEquiv.rightSubtypeEquiv shuffle.headTailSlotEquiv
    let o := shuffle.tailSlots.orderIsoOfFin shuffle.card_tailSlots
    have h (r : Fin (∑ i : Fin k, size i.succ)) :
        shuffle.headTailSlotEquiv (Sum.inr (e.symm (o r))) = (o r).val :=
      congrArg Subtype.val (e.apply_symm_apply (o r))
    change finCongr (Fin.sum_univ_succ size)
        (shuffle.headTailSlotEquiv (Sum.inr (e.symm (o a)))) <
      finCongr (Fin.sum_univ_succ size)
        (shuffle.headTailSlotEquiv (Sum.inr (e.symm (o b))))
    rw [h a, h b]
    simpa using o.strictMono hab

/-- Shuffles of `k + 1` blocks are equivalent to a head-versus-tail binary shuffle and a tail-family
shuffle. -/
noncomputable def Shuffle.consEquiv (size : Fin (k + 1) → ℕ) :
    BinaryShuffle (size 0) (∑ i : Fin k, size i.succ) ×
        Shuffle (Fin.tail size) ≃
      Shuffle size := by
  have hr (shuffle : Shuffle size) :
      Shuffle.cons size shuffle.outerShuffle shuffle.tailShuffle = shuffle := by
    apply ShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    cases i using Fin.cases with
    | zero =>
        exact (finCongr (Fin.sum_univ_succ size)).symm_apply_apply
          (shuffle.toEquiv ⟨0, j⟩)
    | succ r =>
        change (finCongr (Fin.sum_univ_succ size)).symm
          (finCongr (Fin.sum_univ_succ size)
            (shuffle.headTailSlotEquiv (Sum.inr
              (shuffle.tailShuffle.toEquiv.symm (shuffle.tailShuffle.toEquiv ⟨r, j⟩))))) = _
        simp only [Equiv.symm_apply_apply]
        rfl
  refine
    { toFun := fun p => Shuffle.cons size p.1 p.2
      invFun := fun shuffle => (shuffle.outerShuffle, shuffle.tailShuffle)
      left_inv := ?_
      right_inv := hr }
  rintro ⟨outer, tail⟩
  let s := Shuffle.cons size outer tail
  have ho : s.outerShuffle = outer := by
    apply BinaryShuffle.eq_of_leftSlots_eq
    change Finset.univ.image (fun i => s.outerShuffle.sumEquiv (Sum.inl i)) =
      Finset.univ.image (fun i => outer.sumEquiv (Sum.inl i))
    apply Finset.image_congr
    intro i _
    exact (finCongr (Fin.sum_univ_succ size)).apply_symm_apply (outer.sumEquiv (Sum.inl i))
  have ht : s.tailShuffle = tail := by
    have h := hr s
    rw [ho] at h
    apply ShuffleTo.ext
    apply Equiv.ext
    intro x
    have hx := congrArg
      (fun shuffle : Shuffle size =>
        shuffle.toEquiv
          ((Shuffle.headTailLocalSlotEquiv size).symm (Sum.inr x))) h
    exact Sum.inr.inj (outer.sumEquiv.injective
      ((finCongr (Fin.sum_univ_succ size).symm).injective hx))
  exact Prod.ext ho ht

end Combinatorics
