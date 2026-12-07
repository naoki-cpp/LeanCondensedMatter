import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffle
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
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

/-- The family obtained by dropping the head block. -/
abbrev FamilySlotShuffle.tailSize (size : Fin (k + 1) → ℕ) : Fin k → ℕ :=
  fun i => size i.succ

/-- The total number of slots in the tail family. -/
abbrev FamilySlotShuffle.tailTotal (size : Fin (k + 1) → ℕ) : ℕ :=
  ∑ i : Fin k, size i.succ

/-- Separate the head local-slot fiber from the sigma type of tail fibers. -/
def FamilySlotShuffle.headTailLocalSlotEquiv (size : Fin (k + 1) → ℕ) :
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
def FamilySlotShuffle.headTailSlotEquiv {size : Fin (k + 1) → ℕ}
    (shuffle : FamilySlotShuffle size) :
    Fin (size 0) ⊕ (Σ i : Fin k, Fin (size i.succ)) ≃ Fin (∑ i, size i) :=
  (FamilySlotShuffle.headTailLocalSlotEquiv size).symm.trans shuffle.slotEquiv

/-- Combine a head-versus-tail binary shuffle with an internal tail-family shuffle. -/
noncomputable def FamilySlotShuffle.cons (size : Fin (k + 1) → ℕ)
    (outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size))
    (tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size)) :
    FamilySlotShuffle size where
  slotEquiv :=
    (FamilySlotShuffle.headTailLocalSlotEquiv size).trans
      ((Equiv.sumCongr (Equiv.refl _) tail.slotEquiv).trans
        (outer.slotEquiv.trans
          (finCongr (Fin.sum_univ_succ size).symm)))
  strictMono := by
    intro i
    refine Fin.cases ?_ (fun r => ?_) i
    · intro a b hab
      change (finCongr (Fin.sum_univ_succ size).symm)
          (outer.slotEquiv (Sum.inl a)) <
        (finCongr (Fin.sum_univ_succ size).symm)
          (outer.slotEquiv (Sum.inl b))
      simpa using outer.strictMonoLeft hab
    · intro a b hab
      change (finCongr (Fin.sum_univ_succ size).symm)
          (outer.slotEquiv (Sum.inr (tail.slotEquiv ⟨r, a⟩))) <
        (finCongr (Fin.sum_univ_succ size).symm)
          (outer.slotEquiv (Sum.inr (tail.slotEquiv ⟨r, b⟩)))
      simpa using outer.strictMonoRight (tail.strictMono r hab)

@[simp]
theorem FamilySlotShuffle.cons_slotEquiv_zero (size : Fin (k + 1) → ℕ)
    (outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size))
    (tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size))
    (j : Fin (size 0)) :
    (FamilySlotShuffle.cons size outer tail).slotEquiv ⟨0, j⟩ =
      finCongr (Fin.sum_univ_succ size).symm
        (outer.slotEquiv (Sum.inl j)) :=
  rfl

@[simp]
theorem FamilySlotShuffle.cons_slotEquiv_succ (size : Fin (k + 1) → ℕ)
    (outer : SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size))
    (tail : FamilySlotShuffle (FamilySlotShuffle.tailSize size))
    (i : Fin k) (j : Fin (size i.succ)) :
    (FamilySlotShuffle.cons size outer tail).slotEquiv ⟨i.succ, j⟩ =
      finCongr (Fin.sum_univ_succ size).symm
        (outer.slotEquiv (Sum.inr (tail.slotEquiv ⟨i, j⟩))) :=
  rfl

/-- Ambient slots occupied by all tail blocks. -/
def FamilySlotShuffle.tailSlots {size : Fin (k + 1) → ℕ}
    (shuffle : FamilySlotShuffle size) : Finset (Fin (∑ i, size i)) :=
  SumEquiv.rightImage shuffle.headTailSlotEquiv

@[simp]
theorem FamilySlotShuffle.card_tailSlots {size : Fin (k + 1) → ℕ}
    (shuffle : FamilySlotShuffle size) :
    shuffle.tailSlots.card = FamilySlotShuffle.tailTotal size := by
  simpa [FamilySlotShuffle.tailSlots, Fintype.card_sigma] using
    (SumEquiv.card_rightImage shuffle.headTailSlotEquiv)

/-- Extract the shuffle internal to the tail family. -/
noncomputable def FamilySlotShuffle.tailShuffle {size : Fin (k + 1) → ℕ}
    (shuffle : FamilySlotShuffle size) :
    FamilySlotShuffle (FamilySlotShuffle.tailSize size) where
  slotEquiv := (SumEquiv.rightSubtypeEquiv shuffle.headTailSlotEquiv).trans
    (shuffle.tailSlots.orderIsoOfFin shuffle.card_tailSlots).symm.toEquiv
  strictMono := by
    intro i a b hab
    apply (shuffle.tailSlots.orderIsoOfFin shuffle.card_tailSlots).symm.strictMono
    change shuffle.slotEquiv
        ((FamilySlotShuffle.headTailLocalSlotEquiv size).symm (Sum.inr ⟨i, a⟩)) <
      shuffle.slotEquiv
        ((FamilySlotShuffle.headTailLocalSlotEquiv size).symm (Sum.inr ⟨i, b⟩))
    exact shuffle.strictMono i.succ hab

/-- Extract the binary shuffle of the head block against all tail slots. -/
noncomputable def FamilySlotShuffle.outerShuffle {size : Fin (k + 1) → ℕ}
    (shuffle : FamilySlotShuffle size) :
    SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size) where
  slotEquiv :=
    (Equiv.sumCongr (Equiv.refl _) shuffle.tailShuffle.slotEquiv.symm).trans
      (shuffle.headTailSlotEquiv.trans (finCongr (Fin.sum_univ_succ size)))
  strictMonoLeft := by
    intro a b hab
    change finCongr (Fin.sum_univ_succ size) (shuffle.slotEquiv ⟨0, a⟩) <
      finCongr (Fin.sum_univ_succ size) (shuffle.slotEquiv ⟨0, b⟩)
    simpa using shuffle.strictMono 0 hab
  strictMonoRight := by
    intro a b hab
    let e := SumEquiv.rightSubtypeEquiv shuffle.headTailSlotEquiv
    let o := shuffle.tailSlots.orderIsoOfFin shuffle.card_tailSlots
    have h (r : Fin (FamilySlotShuffle.tailTotal size)) :
        shuffle.headTailSlotEquiv (Sum.inr (e.symm (o r))) = (o r).val :=
      congrArg Subtype.val (e.apply_symm_apply (o r))
    change finCongr (Fin.sum_univ_succ size)
        (shuffle.headTailSlotEquiv (Sum.inr (e.symm (o a)))) <
      finCongr (Fin.sum_univ_succ size)
        (shuffle.headTailSlotEquiv (Sum.inr (e.symm (o b))))
    rw [h a, h b]
    simpa using o.strictMono hab

/-- Recombining the extracted outer and tail shuffles recovers the original family shuffle. -/
theorem FamilySlotShuffle.cons_outerShuffle_tailShuffle
    {size : Fin (k + 1) → ℕ} (shuffle : FamilySlotShuffle size) :
    FamilySlotShuffle.cons size shuffle.outerShuffle shuffle.tailShuffle = shuffle := by
  apply FamilySlotShuffleTo.ext
  apply Equiv.ext
  rintro ⟨i, j⟩
  cases i using Fin.cases with
  | zero =>
      exact (finCongr (Fin.sum_univ_succ size)).symm_apply_apply
        (shuffle.slotEquiv ⟨0, j⟩)
  | succ r =>
      change (finCongr (Fin.sum_univ_succ size)).symm
        (finCongr (Fin.sum_univ_succ size)
          (shuffle.headTailSlotEquiv (Sum.inr
            (shuffle.tailShuffle.slotEquiv.symm (shuffle.tailShuffle.slotEquiv ⟨r, j⟩))))) = _
      simp only [Equiv.symm_apply_apply]
      rfl

/-- The recursive constructor is injective. -/
theorem FamilySlotShuffle.cons_injective (size : Fin (k + 1) → ℕ) :
    Function.Injective (fun p :
      SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size) ×
        FamilySlotShuffle (FamilySlotShuffle.tailSize size) =>
      FamilySlotShuffle.cons size p.1 p.2) := by
  rintro ⟨outer₁, tail₁⟩ ⟨outer₂, tail₂⟩ h
  have hleft : ∀ j : Fin (size 0),
      outer₁.slotEquiv (Sum.inl j) = outer₂.slotEquiv (Sum.inl j) := by
    intro j
    have hj := congrArg
      (fun shuffle : FamilySlotShuffle size =>
        shuffle.slotEquiv
          (⟨(0 : Fin (k + 1)), j⟩ : Σ i : Fin (k + 1), Fin (size i))) h
    exact (finCongr (Fin.sum_univ_succ size).symm).injective hj
  have houter : outer₁ = outer₂ := by
    apply SlotShuffle.eq_of_leftSlots_eq
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := (SumEquiv.mem_leftImage_iff outer₁.slotEquiv x).1 hx
      exact (SumEquiv.mem_leftImage_iff outer₂.slotEquiv x).2 ⟨j, (hleft j).symm.trans hj⟩
    · intro hx
      obtain ⟨j, hj⟩ := (SumEquiv.mem_leftImage_iff outer₂.slotEquiv x).1 hx
      exact (SumEquiv.mem_leftImage_iff outer₁.slotEquiv x).2 ⟨j, (hleft j).trans hj⟩
  subst outer₂
  have htail : tail₁ = tail₂ := by
    apply FamilySlotShuffleTo.ext
    apply Equiv.ext
    intro x
    have hx := congrArg
      (fun shuffle : FamilySlotShuffle size =>
        shuffle.slotEquiv
          ((FamilySlotShuffle.headTailLocalSlotEquiv size).symm (Sum.inr x))) h
    have hx' := (finCongr (Fin.sum_univ_succ size).symm).injective hx
    have hx'' := outer₁.slotEquiv.injective hx'
    exact Sum.inr.inj hx''
  exact Prod.ext rfl htail

/-- Shuffles of `k + 1` blocks are equivalent to a head-versus-tail binary shuffle and a tail-family
shuffle. -/
noncomputable def FamilySlotShuffle.consEquiv (size : Fin (k + 1) → ℕ) :
    SlotShuffle (size 0) (FamilySlotShuffle.tailTotal size) ×
        FamilySlotShuffle (FamilySlotShuffle.tailSize size) ≃
      FamilySlotShuffle size :=
  Equiv.ofBijective
    (fun p => FamilySlotShuffle.cons size p.1 p.2)
    ⟨FamilySlotShuffle.cons_injective size, by
      intro shuffle
      exact ⟨⟨shuffle.outerShuffle, shuffle.tailShuffle⟩,
        shuffle.cons_outerShuffle_tailShuffle⟩⟩

end Combinatorics
