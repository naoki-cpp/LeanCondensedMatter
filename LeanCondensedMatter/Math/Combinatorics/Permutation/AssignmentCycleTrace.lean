import LeanCondensedMatter.Math.Combinatorics.Permutation.ConnectedDecomposition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Trace

set_option linter.style.header false

/-!
# Assignment-summed cycle kernels and matrix traces

This file owns the finite bridge from fixed-label single-cycle combinatorics to matrix traces.
Abstract cycle labels are `Fin m`, while `x : Fin m → ι` assigns physical indices to those labels;
repetitions are deliberately allowed. Assignment/counting intermediates remain file-private, and the
public boundary is the assignment-summed connected-contribution / trace theorem. For the
complex-matrix contraction with one cycle and all factors equal, compare Huber,
arXiv:2002.12887, full-trace Eq. (30) after Corollary 3.
A full cycle on `m > 0` labels has `(m - 1)!` realizations, the unsigned Stirling number
`|s(m, 1)|` (NIST DLMF §26.8(i), Eqs. (26.8.1) and (26.8.3)). Mathlib's cycle type
omits fixed points, so the singleton-label case is handled separately from `m ≥ 2`.
-/

namespace Combinatorics

open Finset

variable {ι R : Type*}

private noncomputable def pathKernelWeight [CommSemiring R]
    (K : Matrix ι ι R) (a : ι) {n : ℕ} (v : Fin n → ι) (b : ι) : R :=
  ∏ i : Fin (n + 1),
    K ((Fin.cons a v : Fin (n + 1) → ι) i) ((Fin.snoc v b : Fin (n + 1) → ι) i)

private theorem pathKernelWeight_cons [CommSemiring R]
    (K : Matrix ι ι R) (a c b : ι) {n : ℕ} (v : Fin n → ι) :
    pathKernelWeight K a (Fin.cons c v) b = K a c * pathKernelWeight K c v b := by
  classical
  rw [pathKernelWeight, ← Fin.cons_snoc_eq_snoc_cons c v b, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

variable [Fintype ι]

private noncomputable def cycleAssignmentKernelSum [CommSemiring R]
    (K : Matrix ι ι R) {m : ℕ} (σ : Equiv.Perm (Fin m)) : R :=
  ∑ x : Fin m → ι, ∏ a : Fin m, K (x a) (x (σ a))

private theorem cycleAssignmentKernelSum_conj [CommSemiring R] {m : ℕ}
    (K : Matrix ι ι R) (e σ : Equiv.Perm (Fin m)) :
    cycleAssignmentKernelSum K (e * σ * e⁻¹) = cycleAssignmentKernelSum K σ := by
  unfold cycleAssignmentKernelSum
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl ι)) _ _ fun x => ?_
  refine Fintype.prod_equiv e.symm _ _ fun i => ?_
  simp [Equiv.arrowCongr, Equiv.Perm.mul_apply]

private theorem pathKernelSum_eq_pow [CommSemiring R] [DecidableEq ι]
    (K : Matrix ι ι R) (n : ℕ) (a b : ι) :
    (∑ v : Fin n → ι, pathKernelWeight K a v b) = (K ^ (n + 1)) a b := by
  induction n generalizing a with
  | zero => simp [pathKernelWeight, Fin.snoc_zero]
  | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => ι))
        (fun v => pathKernelWeight K a v b), Fintype.sum_prod_type, pow_succ' K (n + 1),
        Matrix.mul_apply]
      change (∑ c : ι, ∑ v : Fin n → ι, pathKernelWeight K a (Fin.cons c v) b) = _
      simp_rw [pathKernelWeight_cons, ← Finset.mul_sum, ih]

private theorem cycleAssignmentKernelSum_finRotate_eq_trace [CommSemiring R] [DecidableEq ι]
    (K : Matrix ι ι R) (n : ℕ) :
    cycleAssignmentKernelSum K (finRotate (n + 1)) = Matrix.trace (K ^ (n + 1)) := by
  rw [cycleAssignmentKernelSum, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => ι))
    (fun x => ∏ i, K (x i) (x (finRotate (n + 1) i))), Fintype.sum_prod_type, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simpa only [Fin.consEquiv_apply, pathKernelWeight, Fin.snoc_eq_cons_rotate, Matrix.diag_apply]
    using pathKernelSum_eq_pow K n a a

/-- Finite enumeration of full label cycles used in the trace reduction. -/
noncomputable local instance assignmentTraceFullCycleFintype {m : ℕ} :
    Fintype {σ : Equiv.Perm (Fin m) // σ.IsCycleOn (Set.univ : Set (Fin m))} :=
  Fintype.ofFinite _

private theorem cycleAssignmentKernelSum_fullCycle [CommSemiring R] [DecidableEq ι]
    (K : Matrix ι ι R) {n : ℕ}
    (σ : {σ : Equiv.Perm (Fin (n + 1)) // σ.IsCycleOn (Set.univ : Set (Fin (n + 1)))}) :
    cycleAssignmentKernelSum K σ.1 = Matrix.trace (K ^ (n + 1)) := by
  have h : IsConj σ.1 (finRotate (n + 1)) := by
    cases n with
    | zero =>
      have hσ := @Subsingleton.elim (Equiv.Perm (Fin 1)) _ σ.1 (finRotate 1)
      rw [hσ]
    | succ n =>
      rw [Equiv.Perm.isConj_iff_cycleType_eq,
        (Equiv.Perm.isCycleOn_univ_iff_cycleType_eq_singleton_card σ.1).1 σ.2,
        cycleType_finRotate]
      simp
  obtain ⟨e, he⟩ := (_root_.isConj_iff).1 h
  rw [← cycleAssignmentKernelSum_conj K e σ.1, he, cycleAssignmentKernelSum_finRotate_eq_trace]

private noncomputable def fullCycleEquivCycleTypeAddTwo (n : ℕ) :
    {σ : Equiv.Perm (Fin (n + 2)) // σ.IsCycleOn (Set.univ : Set (Fin (n + 2)))} ≃
      ↥({σ : Equiv.Perm (Fin (n + 2)) | σ.cycleType = {n + 2}} :
        Finset (Equiv.Perm (Fin (n + 2)))) :=
  Equiv.subtypeEquivRight fun σ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using Equiv.Perm.isCycleOn_univ_iff_cycleType_eq_singleton_card σ

private theorem fullCycle_card_add_two (n : ℕ) :
    Fintype.card
      {σ : Equiv.Perm (Fin (n + 2)) // σ.IsCycleOn (Set.univ : Set (Fin (n + 2)))} =
      Nat.factorial (n + 1) := by
  classical
  rw [Fintype.card_congr (fullCycleEquivCycleTypeAddTwo n), Fintype.card_coe]
  simpa using
    (Equiv.Perm.card_of_cycleType_singleton (α := Fin (n + 2)) (n := n + 2)
      (by omega) (by simp))

private theorem fullCycle_card_one :
    Fintype.card {σ : Equiv.Perm (Fin 1) // σ.IsCycleOn (Set.univ : Set (Fin 1))} = 1 := by
  classical
  let defaultCycle :
      {σ : Equiv.Perm (Fin 1) // σ.IsCycleOn (Set.univ : Set (Fin 1))} :=
    ⟨1, Equiv.Perm.isCycleOn_one.mpr (fun x _ y _ => Subsingleton.elim x y)⟩
  letI : Unique {σ : Equiv.Perm (Fin 1) // σ.IsCycleOn (Set.univ : Set (Fin 1))} :=
    { default := defaultCycle
      uniq := fun σ => Subsingleton.elim σ defaultCycle }
  exact Fintype.card_unique

/-- Summing the connected single-cycle contribution over all physical-index assignments gives
`ζ^(m-1) (m-1)! tr(K^m)` for positive label count `m`. This is the public trace bridge; the raw
assignment-kernel and cycle-enumeration objects remain implementation details. -/
theorem sum_singleCycleContribution_assignments_eq_factorial_mul_trace
    [CommSemiring R] [DecidableEq ι]
    (ζ : R) (K : Matrix ι ι R) (m : ℕ) (hm : 0 < m) :
    (∑ x : Fin m → ι,
      singleCycleContribution ζ (fun a b : Fin m => K (x a) (x b)) Finset.univ) =
      ζ ^ (m - 1) * ((Nat.factorial (m - 1) : R) * Matrix.trace (K ^ m)) := by
  classical
  obtain _ | m := m
  · omega
  simp_rw [singleCycleContribution_univ_eq_sum_isCycleOn, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  change _ * (∑ σ : {σ : Equiv.Perm (Fin (m + 1)) //
    σ.IsCycleOn (Set.univ : Set (Fin (m + 1)))}, cycleAssignmentKernelSum K σ.1) = _
  simp_rw [cycleAssignmentKernelSum_fullCycle]
  cases m with
  | zero => simp [fullCycle_card_one]
  | succ n => simp [fullCycle_card_add_two]

end Combinatorics
