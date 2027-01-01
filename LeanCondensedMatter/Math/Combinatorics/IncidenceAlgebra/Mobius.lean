import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Pi.Interval

set_option linter.style.header false

/-!
# Structural properties of the incidence-algebra Möbius function

The Möbius function is invariant under order isomorphism, agrees with the ambient order when
computed in a principal interval, and is multiplicative over finite dependent products. The
coefficient ring need only be a ring for invariance and restriction, and a commutative ring for
the product formula; no partition-lattice or complex-number
specialization is built into this module.
-/

open Finset

namespace IncidenceAlgebra

/-- An incidence-algebra element is the Möbius function if its right interval sums
are the Kronecker delta. -/
theorem eq_mu_of_sum_Icc {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (f : IncidenceAlgebra R α)
    (hsum : ∀ a b, a ≤ b → (∑ t ∈ Icc a b, f a t) = if a = b then 1 else 0) :
    f = mu R := by
  classical
  letI : DecidableLE α := Classical.decRel _
  have hleft : f * zeta R = 1 := by
    apply IncidenceAlgebra.ext
    intro a b hab
    rw [mul_apply, one_apply, ← hsum a b hab]
    apply Finset.sum_congr rfl
    intro t ht
    rw [zeta_of_le (Finset.mem_Icc.1 ht).2, mul_one]
  exact left_inv_eq_right_inv hleft (zeta_mul_mu (𝕜 := R) (α := α))

/-- An order embedding preserves Möbius values if its image contains every
interval between image points. -/
private theorem mu_embedding_apply {R α β : Type*} [Ring R]
    [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    (e : α ↪o β) (h : ∀ a b : α, ∀ t : β, e a ≤ t → t ≤ e b → t ∈ Set.range e)
    (x y : α) : mu R (e x) (e y) = mu R x y := by
  classical
  letI : DecidableLE α := Classical.decRel _
  letI : DecidableLE β := Classical.decRel _
  let pulledMu : IncidenceAlgebra R α :=
    { toFun := fun a b => mu R (e a) (e b)
      eq_zero_of_not_le' := fun _ _ hab =>
        apply_eq_zero_of_not_le (fun he => hab (e.le_iff_le.mp he)) (mu R) }
  have hpulled : pulledMu = mu R := by
    apply eq_mu_of_sum_Icc
    intro a b _
    have hmem (t : α) : e t ∈ Icc (e a) (e b) ↔ t ∈ Icc a b := by
      simp only [mem_Icc, e.le_iff_le]
    change (∑ t ∈ Icc a b, mu R (e a) (e t)) = _
    trans ∑ u ∈ Icc (e a) (e b), mu R (e a) u
    swap
    · rw [sum_Icc_mu_right]; simp only [e.injective.eq_iff]
    refine Finset.sum_bij (fun t _ => e t) (fun t ht => (hmem t).mpr ht)
      (fun _ _ _ _ he => e.injective he) ?_ (fun _ _ => rfl)
    intro t ht
    obtain ⟨u, rfl⟩ := h a b t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2
    exact ⟨u, (hmem u).mp ht, rfl⟩
  exact congrArg (fun f : IncidenceAlgebra R α => f x y) hpulled

/-- The Möbius function is invariant under an order isomorphism. -/
theorem mu_orderIso_apply {R α β : Type*} [Ring R]
    [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    mu R (e x) (e y) = mu R x y := by
  exact mu_embedding_apply e.toOrderEmbedding (fun _ _ t _ _ => e.surjective t) x y

/-- Ring homomorphisms preserve the Möbius function. -/
theorem map_mu_apply {R S α : Type*} [Ring R] [Ring S]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    (φ : R →+* S) (x y : α) :
    φ (mu R x y) = mu S x y := by
  classical
  letI : DecidableLE α := Classical.decRel _
  let mappedMu : IncidenceAlgebra S α :=
    { toFun := fun a b => φ (mu R a b)
      eq_zero_of_not_le' := by
        intro a b hab
        have hmu : mu R a b = 0 :=
          apply_eq_zero_of_not_le hab (mu R : IncidenceAlgebra R α)
        simp [hmu] }
  have hmapped : mappedMu = mu S := by
    apply eq_mu_of_sum_Icc
    intro a b _
    change (∑ t ∈ Icc a b, φ (mu R a t)) = _
    rw [← map_sum, sum_Icc_mu_right]
    split_ifs <;> simp
  exact congrArg (fun f : IncidenceAlgebra S α => f x y) hmapped

/-- Restricting the ambient Möbius function to an order-convex subtype gives the subtype Möbius
function. The proof uses uniqueness of the inverse of `zeta`, rather than repeating the recursive
construction of `mu` inside the subtype. -/
private theorem mu_subtype_apply_of_interval_closed {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    {p : α → Prop} [DecidablePred p]
    (hclosed : ∀ {a b : {t : α // p t}} {t : α}, a.1 ≤ t → t ≤ b.1 → p t)
    (x y : {t : α // p t}) :
    mu R x y = mu R x.1 y.1 := by
  exact (mu_embedding_apply (R := R) (OrderEmbedding.subtype p)
    (fun _ _ t ha hb => ⟨⟨t, hclosed ha hb⟩, rfl⟩) x y).symm

/-- The Möbius function computed in a principal lower interval agrees with the ambient
Möbius function. -/
theorem mu_subtype_le_apply {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableLE α]
    [DecidableEq α] {z : α} (x y : {t : α // t ≤ z}) :
    mu R x y = mu R x.1 y.1 :=
  mu_subtype_apply_of_interval_closed (fun {_a b _t} _ htb => htb.trans b.2) x y

/-- The Möbius function computed in a principal upper interval agrees with the ambient
Möbius function. -/
theorem mu_subtype_ge_apply {R α : Type*} [Ring R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableLE α]
    [DecidableEq α] {z : α} (x y : {t : α // z ≤ t}) :
    mu R x y = mu R x.1 y.1 :=
  mu_subtype_apply_of_interval_closed (fun {a _b _t} hat _ => a.2.trans hat) x y

/-- The Möbius function of a finite dependent product is the product of the factor Möbius
functions. The interval in a product is the product of its coordinate intervals. -/
theorem mu_pi_apply {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, PartialOrder (β i)]
    [∀ i, LocallyFiniteOrder (β i)] [∀ i, DecidableEq (β i)]
    (x y : ∀ i, β i) :
    mu R x y = ∏ i, mu R (x i) (y i) := by
  classical
  let f : IncidenceAlgebra R (∀ i, β i) :=
    { toFun := fun a b => ∏ i, mu R (a i) (b i)
      eq_zero_of_not_le' := by
        intro a b hab
        change ¬ ∀ i, a i ≤ b i at hab
        obtain ⟨i, hi⟩ := not_forall.mp hab
        exact Finset.prod_eq_zero (Finset.mem_univ i)
          (apply_eq_zero_of_not_le hi (mu R : IncidenceAlgebra R (β i))) }
  have hf : f = mu R := by
    apply eq_mu_of_sum_Icc
    intro a b _
    change (∑ z ∈ Icc a b, ∏ i, mu R (a i) (z i)) = _
    rw [Pi.Icc_eq, ← Finset.prod_univ_sum (fun i => Icc (a i) (b i))
      (fun i z => mu R (a i) z)]
    simp_rw [sum_Icc_mu_right]
    by_cases h : a = b
    · subst b
      simp
    · rw [ite_eq_right h]
      have hne : ¬ ∀ i, a i = b i := fun he => h (funext he)
      obtain ⟨i, hi⟩ := not_forall.mp hne
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  exact (congrArg (fun g : IncidenceAlgebra R (∀ i, β i) => g x y) hf).symm

/-- Möbius inversion of lower sums along a right adjoint recovers the weight
of each fiber of the left adjoint. Only the source needs to be finite. -/
theorem moebius_inversion_of_galoisConnection {R α β : Type*} [Ring R]
    [Preorder α] [Fintype α] [LocallyFiniteOrderBot α]
    [PartialOrder β] [OrderBot β] [LocallyFiniteOrder β] [DecidableEq β]
    {l : α → β} {u : β → α} (adj : GaloisConnection l u)
    (w : α → R) (g : β → R) (h : ∀ y, (∑ x ∈ Iic (u y), w x) = g y) (b : β) :
    (∑ x ∈ univ.filter (fun x => l x = b), w x) =
      ∑ y ∈ Iic b, mu R y b * g y := by
  classical
  refine moebius_inversion_bot (fun y => ∑ x ∈ univ.filter (fun x => l x = y), w x) g ?_ b
  intro y
  rw [← h y, sum_fiberwise_eq_sum_filter]
  congr 1
  ext x
  simp [adj x y]

/-- Lower sums are invariant under meet with `a` exactly when the summand
vanishes outside the principal ideal of `a`. -/
theorem inf_eq_iff_support_of_sum_Iic {α R : Type*} [SemilatticeInf α]
    [LocallyFiniteOrderBot α] [AddCancelCommMonoid R] {f g : α → R}
    (hsum : ∀ x, (∑ y ∈ Iic x, f y) = g x) (a : α) :
    (∀ x, g (x ⊓ a) = g x) ↔ ∀ x, ¬ x ≤ a → f x = 0 := by
  classical
  constructor
  · intro h x
    refine wellFounded_lt.induction (C := fun b => ¬ b ≤ a → f b = 0) x ?_
    intro b ih hb
    have hlt : b ⊓ a < b := lt_of_le_not_ge inf_le_left fun e => hb (e.trans inf_le_right)
    have he : (∑ y ∈ Iic (b ⊓ a), f y) = ∑ y ∈ Iio b, f y := by
      refine sum_subset (fun y hy => mem_Iio.mpr ((mem_Iic.mp hy).trans_lt hlt)) ?_
      intro y hy hn
      exact ih y (mem_Iio.mp hy) fun ha => hn (mem_Iic.mpr (le_inf (mem_Iio.mp hy).le ha))
    have eq := hsum b
    rw [Iic_eq_cons_Iio, sum_cons, ← he, hsum, h b] at eq
    exact add_right_cancel (eq.trans (zero_add _).symm)
  · intro h x
    rw [← hsum, ← hsum]
    refine sum_subset (Iic_subset_Iic.mpr inf_le_left) fun y hy hn => h y ?_
    exact fun ha => hn (mem_Iic.mpr (le_inf (mem_Iic.mp hy) ha))

end IncidenceAlgebra
