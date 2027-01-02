import LeanCondensedMatter.Math.Combinatorics.Shuffle.Basic
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Binary
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilyOrderShuffle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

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

/-- Combine a head-versus-tail binary shuffle with an internal tail-family shuffle. -/
noncomputable def Shuffle.cons (size : Fin (k + 1) → ℕ)
    (outer : Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0))
    (tail : Shuffle (Fin.tail size)) :
    Shuffle size where
  toEquiv :=
    (Shuffle.headTailLocalSlotEquiv size).trans
      ((Equiv.sumCongr (Equiv.refl _) tail.toEquiv).trans
        ((BinaryShuffle.sumEquiv outer).trans
          (finCongr (Fin.sum_univ_succ size).symm)))
  strictMono := by
    intro i
    refine Fin.cases ?_ (fun r => ?_) i
    · exact (Fin.castOrderIso (Fin.sum_univ_succ size).symm).strictMono.comp
        (BinaryShuffle.strictMono_inl outer)
    · exact (Fin.castOrderIso (Fin.sum_univ_succ size).symm).strictMono.comp
        ((BinaryShuffle.strictMono_inr outer).comp (tail.strictMono r))

@[simp]
theorem Shuffle.cons_toEquiv_zero (size : Fin (k + 1) → ℕ)
    (outer : Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0))
    (tail : Shuffle (Fin.tail size))
    (j : Fin (size 0)) :
    (Shuffle.cons size outer tail).toEquiv ⟨0, j⟩ =
      finCongr (Fin.sum_univ_succ size).symm
        ((BinaryShuffle.sumEquiv outer) (Sum.inl j)) :=
  rfl

@[simp]
theorem Shuffle.cons_toEquiv_succ (size : Fin (k + 1) → ℕ)
    (outer : Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0))
    (tail : Shuffle (Fin.tail size))
    (i : Fin k) (j : Fin (size i.succ)) :
    (Shuffle.cons size outer tail).toEquiv ⟨i.succ, j⟩ =
      finCongr (Fin.sum_univ_succ size).symm
        ((BinaryShuffle.sumEquiv outer) (Sum.inr (tail.toEquiv ⟨i, j⟩))) :=
  rfl

/-- Shuffles of `k + 1` blocks are equivalent to a head-versus-tail binary shuffle and a tail-family
shuffle. -/
noncomputable def Shuffle.consEquiv (size : Fin (k + 1) → ℕ) :
    Set.powersetCard (Fin ((size 0) + (∑ i : Fin k, size i.succ))) (size 0) ×
        Shuffle (Fin.tail size) ≃
      Shuffle size := by
  refine Equiv.ofBijective (fun p => Shuffle.cons size p.1 p.2) ?_
  apply (Fintype.bijective_iff_injective_and_card _).2
  constructor
  · rintro ⟨outer, tail⟩ ⟨outer', tail'⟩ h
    change Shuffle.cons size outer tail = Shuffle.cons size outer' tail' at h
    have ho : outer = outer' := by
      apply BinaryShuffle.ext_inl
      intro i
      exact (finCongr (Fin.sum_univ_succ size).symm).injective
        (congrArg (fun s : Shuffle size => s.toEquiv ⟨0, i⟩) h)
    subst outer'
    refine Prod.ext rfl ?_
    apply ShuffleTo.ext
    apply Equiv.ext
    rintro ⟨i, j⟩
    exact Sum.inr.inj ((BinaryShuffle.sumEquiv outer).injective
      ((finCongr (Fin.sum_univ_succ size).symm).injective
        (congrArg (fun s : Shuffle size => s.toEquiv ⟨i.succ, j⟩) h)))
  · rw [Fintype.card_prod, BinaryShuffle.card_eq_choose]
    have hp : (∏ i, (size i).factorial) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Nat.factorial_ne_zero _
    apply mul_right_cancel₀ hp
    refine Eq.trans ?_ (ShuffleTo.card_mul_prod_factorial (size := size) rfl).symm
    let n := ∑ i : Fin k, size i.succ
    have ht : Fintype.card (Shuffle (Fin.tail size)) *
        (∏ i : Fin k, (size i.succ).factorial) = n.factorial :=
      ShuffleTo.card_mul_prod_factorial (size := Fin.tail size) rfl
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ size, mul_assoc, mul_left_comm
      (Fintype.card (Shuffle (Fin.tail size))), ht, ← mul_assoc]
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (size 0) n)

end Combinatorics
