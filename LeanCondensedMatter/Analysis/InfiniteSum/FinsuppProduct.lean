import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

set_option linter.style.header false

/-!
# A finite product of absolutely convergent series converges as a `Finsupp`-indexed multi-series

A single finite-cardinality induction tracks the sum together with its product-of-norms
majorant, using Mathlib's `finSuccEquiv` and `Finsupp.optionEquiv` in the successor step.
The nonnegative-real and geometric cases specialize the general result.
-/

namespace Finsupp

variable {M : Type*} [Zero M]

private theorem hasSum_prod_equiv
    {α β R : Type*} [Fintype α] [Fintype β] [NormedCommRing R]
    (e : α ≃ β) (f : β → M → R) (a : β → R)
    (h : HasSum (fun n : α →₀ M => ∏ i : α, f (e i) (n i)) (∏ i : α, a (e i))) :
    HasSum (fun n : β →₀ M => ∏ i : β, f i (n i)) (∏ i : β, a i) := by
  have hreindex : (fun n : β →₀ M => ∏ i : β, f i (n i)) =
      (fun m : α →₀ M => ∏ i : α, f (e i) (m i)) ∘ Finsupp.equivMapDomain e.symm := by
    funext n
    simp only [Function.comp_apply, Finsupp.equivMapDomain_apply]
    symm
    exact Fintype.prod_equiv e (fun i => f (e i) (n (e i))) (fun j => f j (n j))
      (fun i => by simp)
  have h' : HasSum (fun n : β →₀ M => ∏ i : β, f i (n i)) (∏ i : α, a (e i)) := by
    rw [hreindex]
    exact (Equiv.hasSum_iff (Finsupp.equivCongrLeft e.symm)).mpr h
  have hprod : (∏ i : α, a (e i)) = ∏ i : β, a i :=
    Fintype.prod_equiv e (fun i => a (e i)) a (fun i => rfl)
  rwa [hprod] at h'

private theorem hasSum_prod_fin_zero
    {R : Type*} [NormedCommRing R] (f : Fin 0 → M → R) (a : Fin 0 → R) :
    HasSum (fun n : Fin 0 →₀ M => ∏ i : Fin 0, f i (n i)) (∏ i : Fin 0, a i) := by
  have hzero : ∀ n : Fin 0 →₀ M, n = 0 := fun n => by ext i; exact i.elim0
  have hsum : HasSum (fun n : Fin 0 →₀ M => ∏ i : Fin 0, f i (n i))
      (∏ i : Fin 0, f i ((0 : Fin 0 →₀ M) i)) :=
    hasSum_single (0 : Fin 0 →₀ M) (fun n hn => absurd (hzero n) hn)
  simpa using hsum

private theorem hasSum_prod_finSucc_option
    {k : ℕ} {R : Type*} [NormedCommRing R] [CompleteSpace R]
    (f : Fin (k + 1) → M → R) (a : Fin (k + 1) → R)
    (hhead : HasSum (f 0) (a 0))
    (htail : HasSum (fun n : Fin k →₀ M => ∏ i : Fin k, f i.succ (n i))
      (∏ i : Fin k, a i.succ))
    (habsHead : Summable (fun n => ‖f 0 n‖))
    (habsTail : Summable (fun n : Fin k →₀ M => ‖∏ i : Fin k, f i.succ (n i)‖)) :
    HasSum (fun n : Option (Fin k) →₀ M =>
      ∏ i : Option (Fin k), f ((finSuccEquiv k).symm i) (n i))
      (∏ i : Option (Fin k), a ((finSuccEquiv k).symm i)) := by
  let tail : (Fin k →₀ M) → R :=
    fun n => ∏ i : Fin k, f i.succ (n i)
  have hmul : Summable
      (fun p : M × (Fin k →₀ M) => f 0 p.1 * tail p.2) :=
    summable_mul_of_summable_norm habsHead habsTail
  have hprod : HasSum
      (fun p : M × (Fin k →₀ M) => f 0 p.1 * tail p.2)
      (a 0 * ∏ i : Fin k, a i.succ) :=
    hhead.mul (show HasSum tail (∏ i : Fin k, a i.succ) from htail) hmul
  convert ((Equiv.hasSum_iff Finsupp.optionEquiv).mpr hprod) using 1
  · funext n
    simp only [Function.comp_apply, Finsupp.optionEquiv_apply, Fintype.prod_option,
      finSuccEquiv_symm_none, finSuccEquiv_symm_some, Finsupp.some_apply, tail]
  · simp only [Fintype.prod_option, finSuccEquiv_symm_none, finSuccEquiv_symm_some]

section General

variable {ι : Type*} {R : Type*} [NormedCommRing R] [NormOneClass R] [CompleteSpace R]

/-- Compute the sum and its product-of-norms majorant in a single cardinality induction. -/
private theorem hasSum_prod_fin (k : ℕ) (f : Fin k → M → R) (a : Fin k → R)
    (hf : ∀ i, HasSum (f i) (a i)) (habs : ∀ i, Summable (fun n => ‖f i n‖)) :
    HasSum (fun n : Fin k →₀ M => ∏ i : Fin k, f i (n i)) (∏ i : Fin k, a i) ∧
      HasSum (fun n : Fin k →₀ M => ∏ i : Fin k, ‖f i (n i)‖)
        (∏ i : Fin k, ∑' n, ‖f i n‖) := by
  induction k with
  | zero =>
      exact ⟨hasSum_prod_fin_zero f a,
        hasSum_prod_fin_zero (fun i n => ‖f i n‖) (fun i => ∑' n, ‖f i n‖)⟩
  | succ k ih =>
      obtain ⟨htail, hnormTail⟩ :=
        ih (fun i => f i.succ) (fun i => a i.succ)
          (fun i => hf i.succ) (fun i => habs i.succ)
      have habsTail : Summable
          (fun n : Fin k →₀ M => ‖∏ i : Fin k, f i.succ (n i)‖) :=
        Summable.of_nonneg_of_le (fun n => norm_nonneg _)
          (fun n => Finset.norm_prod_le Finset.univ (fun i => f i.succ (n i)))
          hnormTail.summable
      constructor
      · exact hasSum_prod_equiv (finSuccEquiv k).symm f a
          (hasSum_prod_finSucc_option f a (hf 0) htail (habs 0) habsTail)
      · let g : Fin (k + 1) → M → ℝ := fun i n => ‖f i n‖
        let b : Fin (k + 1) → ℝ := fun i => ∑' n, g i n
        have hhead : HasSum (g 0) (b 0) := (habs 0).hasSum
        have hnormHead : Summable (fun n : M => ‖g 0 n‖) :=
          (habs 0).congr (fun n => (Real.norm_of_nonneg (norm_nonneg (f 0 n))).symm)
        have hnormTail' : Summable
            (fun n : Fin k →₀ M => ‖∏ i : Fin k, g i.succ (n i)‖) :=
          hnormTail.summable.congr (fun n => (Real.norm_of_nonneg
            (Finset.prod_nonneg fun i _ => norm_nonneg (f i.succ (n i)))).symm)
        exact hasSum_prod_equiv (finSuccEquiv k).symm g b
          (hasSum_prod_finSucc_option g b hhead hnormTail hnormHead hnormTail')

/-- **A finite product of absolutely convergent series converges** as a `Finsupp`-indexed
multi-series. -/
theorem hasSum_prod [Fintype ι] (f : ι → M → R) (a : ι → R) (hf : ∀ i, HasSum (f i) (a i))
    (habs : ∀ i, Summable (fun k => ‖f i k‖)) :
    HasSum (fun n : ι →₀ M => ∏ i : ι, f i (n i)) (∏ i : ι, a i) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  apply hasSum_prod_equiv e.symm f a
  exact (hasSum_prod_fin (Fintype.card ι)
    (fun i => f (e.symm i)) (fun i => a (e.symm i))
    (fun i => hf (e.symm i)) (fun i => habs (e.symm i))).1

/-- **The nonnegative-real finite product of series converges** to the product of the individual
sums, as a `Finsupp`-indexed multi-series. -/
theorem hasSum_prod_nonneg [Fintype ι] (g : ι → M → ℝ) (b : ι → ℝ)
    (hg : ∀ i, HasSum (g i) (b i)) (hnn : ∀ i n, 0 ≤ g i n) :
    HasSum (fun n : ι →₀ M => ∏ i : ι, g i (n i)) (∏ i : ι, b i) :=
  hasSum_prod g b hg (fun i =>
    (hg i).summable.congr (fun n => (Real.norm_of_nonneg (hnn i n)).symm))

/-- **The geometric-series specialization**. -/
theorem hasSum_prod_geometric {R : Type*} [NormedField R] [CompleteSpace R] {ι : Type*}
    [Fintype ι] (q : ι → R) (hq : ∀ i, ‖q i‖ < 1) :
    HasSum (fun n : ι →₀ ℕ => ∏ i : ι, q i ^ n i) (∏ i : ι, (1 - q i)⁻¹) :=
  hasSum_prod (fun i k => q i ^ k) (fun i => (1 - q i)⁻¹)
    (fun i => hasSum_geometric_of_norm_lt_one (hq i))
    (fun i => by
      simp only [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hq i))

end General

end Finsupp
