import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Pi.Interval

import Mathlib.Data.Finset.Lattice.Fold

set_option linter.style.header false

/-!
# Structural properties of the incidence-algebra Möbius function

The Möbius function is invariant under order isomorphism, agrees with the ambient order when
computed in a finite principal interval, and is multiplicative over finite dependent products. The
coefficient ring is an arbitrary commutative ring; no partition-lattice or complex-number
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

/-- The Möbius function is invariant under an order isomorphism. -/
theorem mu_orderIso_apply {R α β : Type*} [CommRing R]
    [PartialOrder α] [PartialOrder β]
    [LocallyFiniteOrder α] [LocallyFiniteOrder β] [DecidableEq α] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    mu R (e x) (e y) = mu R x y := by
  classical
  letI : DecidableLE α := Classical.decRel _
  letI : DecidableLE β := Classical.decRel _
  let pulledMu : IncidenceAlgebra R α :=
    { toFun := fun a b => mu R (e a) (e b)
      eq_zero_of_not_le' := by
        intro a b hab
        exact (mu R : IncidenceAlgebra R β).eq_zero_of_not_le'
          (fun h => hab (e.le_iff_le.mp h)) }
  have hpulled : pulledMu = mu R := by
    apply eq_mu_of_sum_Icc
    intro a b _
    have hsum :
        (∑ t ∈ Finset.Icc a b, mu R (e a) (e t)) =
          ∑ u ∈ Finset.Icc (e a) (e b), mu R (e a) u := by
      refine Finset.sum_bij' (fun t _ => e t) (fun u _ => e.symm u) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        exact Finset.mem_Icc.2 ⟨
          e.le_iff_le.2 (Finset.mem_Icc.1 ht).1,
          e.le_iff_le.2 (Finset.mem_Icc.1 ht).2⟩
      · intro u hu
        exact Finset.mem_Icc.2 ⟨
          e.le_iff_le.mp (by simpa using (Finset.mem_Icc.1 hu).1),
          e.le_iff_le.mp (by simpa using (Finset.mem_Icc.1 hu).2)⟩
      · intro t _
        simp
      · intro u _
        simp
      · intro t _
        simp
    change (∑ t ∈ Icc a b, mu R (e a) (e t)) = _
    rw [hsum, sum_Icc_mu_right]
    simp only [e.injective.eq_iff]
  exact congrArg (fun f : IncidenceAlgebra R α => f x y) hpulled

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
private theorem mu_subtype_apply_of_interval_closed {R α : Type*} [CommRing R]
    [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]
    {p : α → Prop} [LocallyFiniteOrder {t : α // p t}]
    (hclosed : ∀ {a b : {t : α // p t}} {t : α}, a.1 ≤ t → t ≤ b.1 → p t)
    (x y : {t : α // p t}) :
    mu R x y = mu R x.1 y.1 := by
  classical
  letI : DecidableLE {t : α // p t} := Classical.decRel _
  let restrictedMu : IncidenceAlgebra R {t : α // p t} :=
    { toFun := fun a b => (mu R : IncidenceAlgebra R α) a.1 b.1
      eq_zero_of_not_le' := by
        intro a b hab
        exact (mu R : IncidenceAlgebra R α).eq_zero_of_not_le'
          (fun h => hab (Subtype.coe_le_coe.2 h)) }
  have hrestricted : restrictedMu = mu R := by
    apply eq_mu_of_sum_Icc
    intro a b _
    have hsum :
        (∑ w ∈ Finset.Icc a b, mu R a.1 w.1) =
          ∑ t ∈ Finset.Icc a.1 b.1, mu R a.1 t := by
      have hIcc : ∀ w : {t : α // p t},
          w ∈ Finset.Icc a b ↔ w.1 ∈ Finset.Icc a.1 b.1 := by
        intro w
        simp only [Finset.mem_Icc, Subtype.coe_le_coe]
      refine Finset.sum_bij' (fun w _ => w.1)
        (fun t ht => (⟨t, hclosed (Finset.mem_Icc.1 ht).1 (Finset.mem_Icc.1 ht).2⟩ :
          {t : α // p t})) ?_ ?_ ?_ ?_ ?_
      · intro w hw
        exact (hIcc w).1 hw
      · intro t ht
        exact (hIcc _).2 (by simpa using ht)
      · intro w _
        rfl
      · intro t _
        rfl
      · intro w _
        rfl
    change (∑ w ∈ Icc a b, mu R a.1 w.1) = _
    rw [hsum, sum_Icc_mu_right]
    by_cases h : a = b
    · subst b
      simp
    · have hv : a.1 ≠ b.1 := fun hv => h (Subtype.ext hv)
      simp [h, hv]
  exact (congrArg (fun f : IncidenceAlgebra R {t : α // p t} => f x y) hrestricted).symm

/-- A finite principal lower interval inherits a locally finite order. -/
noncomputable instance instLocallyFiniteOrderSubtypeLe {α : Type*} [Fintype α]
    [PartialOrder α] {z : α} : LocallyFiniteOrder {t : α // t ≤ z} := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- The Möbius function computed in a finite principal lower interval agrees with the ambient
Möbius function. -/
theorem mu_subtype_le_apply {R α : Type*} [CommRing R]
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] {z : α} (x y : {t : α // t ≤ z}) :
    mu R x y = mu R x.1 y.1 :=
  mu_subtype_apply_of_interval_closed (fun {_a b _t} _ htb => htb.trans b.2) x y

/-- A finite principal upper interval inherits a locally finite order. -/
noncomputable instance instLocallyFiniteOrderSubtypeGe {α : Type*} [Fintype α]
    [PartialOrder α] {z : α} : LocallyFiniteOrder {t : α // z ≤ t} := by
  classical
  exact Fintype.toLocallyFiniteOrder

/-- The Möbius function computed in a finite principal upper interval agrees with the ambient
Möbius function. -/
theorem mu_subtype_ge_apply {R α : Type*} [CommRing R]
    [Fintype α] [PartialOrder α] [LocallyFiniteOrder α]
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

open Classical in
/-- Möbius summation over common upper bounds in a finite meet-semilattice
selects exactly the pairs whose only common upper bound is top. -/
theorem sum_Ici_mu_mul_sum_Iic_eq_sum_common_upper_top
    {P R : Type*} [Fintype P] [SemilatticeInf P] [OrderTop P] [LocallyFiniteOrder P]
    [DecidableEq P] [CommRing R] (ρ : P) (f : P → R) :
    (∑ σ ∈ Finset.Ici ρ, mu R σ ⊤ * ∑ π ∈ Finset.Iic σ, f π) =
      ∑ π ∈ Finset.univ.filter
        (fun π => ∀ σ : P, ρ ≤ σ → π ≤ σ → σ = ⊤), f π := by
  classical
  have hfilter (σ : P) :
      Finset.univ.filter (fun π : P => π ≤ σ) = Finset.Iic σ := by
    ext π
    simp
  calc
    _ = ∑ σ ∈ Finset.Ici ρ, ∑ π : P,
          if π ≤ σ then mu R σ ⊤ * f π else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← hfilter σ, Finset.sum_filter, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    _ = ∑ π : P, ∑ σ ∈ Finset.Ici ρ,
          if π ≤ σ then mu R σ ⊤ * f π else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      rw [← Finset.sum_filter]
      let C := (Finset.Ici ρ).filter (fun σ => π ≤ σ)
      let j := C.inf id
      have hmem (σ : P) : σ ∈ C ↔ ρ ≤ σ ∧ π ≤ σ := by
        simp [C]
      have hjρ : ρ ≤ j :=
        Finset.le_inf fun σ hσ => ((hmem σ).mp hσ).1
      have hjπ : π ≤ j :=
        Finset.le_inf fun σ hσ => ((hmem σ).mp hσ).2
      have hC : C = Finset.Icc j ⊤ := by
        ext σ
        rw [hmem, Finset.mem_Icc]
        exact ⟨fun h => ⟨Finset.inf_le ((hmem σ).mpr h), le_top⟩,
          fun h => ⟨hjρ.trans h.1, hjπ.trans h.1⟩⟩
      have hj : j = ⊤ ↔
          ∀ σ : P, ρ ≤ σ → π ≤ σ → σ = ⊤ := by
        constructor
        · intro h σ hρ hπ
          have hle : j ≤ σ := Finset.inf_le ((hmem σ).mpr ⟨hρ, hπ⟩)
          rw [h] at hle
          exact le_antisymm le_top hle
        · intro h
          exact h j hjρ hjπ
      change (∑ σ ∈ C, mu R σ ⊤ * f π) = _
      rw [hC, ← Finset.sum_mul, sum_Icc_mu_left]
      by_cases h : j = ⊤
      · rw [ite_eq_left h, one_mul, ite_eq_left (hj.mp h)]
      · rw [ite_eq_right h, zero_mul, ite_eq_right (fun h' => h (hj.mpr h'))]

end IncidenceAlgebra
