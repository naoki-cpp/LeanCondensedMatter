import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion
import LeanCondensedMatter.Math.Combinatorics.Cumulant.Moment
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Refinement
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

set_option linter.style.header false

/-!
# Cumulants vanish across independent finite-set regions

If a moment function valued in a commutative ring factors across a disjoint pair of finite sets,
every cumulant that straddles both regions vanishes.
-/

variable {α R : Type*} [DecidableEq α]

namespace Finpartition

section Monoid

variable [CommMonoid R]

/-- `m` factors independently across the disjoint pair `(A, B)`. -/
def IsIndependentAcross (m : Finset α → R) (A B : Finset α) : Prop :=
  Disjoint A B ∧ m ⊥ = 1 ∧ ∀ T ≤ A ⊔ B, m T = m (T ⊓ A) * m (T ⊓ B)

/-- Partition products on any subregion factor across independent regions. -/
theorem partitionProduct_eq_mul_of_isIndependentAcross {m : Finset α → R} {A B T : Finset α}
    (hind : IsIndependentAcross m A B) (hT : T ≤ A ⊔ B) (π : Finpartition T) :
    partitionProduct m π = partitionProduct m (π.restrict (inf_le_left (b := A))) *
      partitionProduct m (π.restrict (inf_le_left (b := B))) := by
  obtain ⟨-, hm0, hfact⟩ := hind
  rw [partitionProduct_restrict_eq_prod_inf π _ hm0,
    partitionProduct_restrict_eq_prod_inf π _ hm0, ← Finset.prod_mul_distrib, partitionProduct]
  refine Finset.prod_congr rfl fun C hC => ?_
  rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 (π.le hC)]
  exact hfact C ((π.le hC).trans hT)

end Monoid

variable [CommRing R]

/-- Moment products are invariant under meeting with a fixed partition exactly when cumulant
products are supported on its refinements (Zwiernik, 2012, Theorem 24, (i) ↔ (iii)). -/
theorem partitionProduct_inf_eq_iff_cumulant_support {m : Finset α → R} {T : Finset α}
    (σ : Finpartition T) :
    (∀ π : Finpartition T, partitionProduct m (π ⊓ σ) = partitionProduct m π) ↔
      ∀ π : Finpartition T, ¬ π ≤ σ → partitionProduct (cumulantFromMoment m) π = 0 := by
  classical
  let f : Finpartition T → R := partitionProduct (cumulantFromMoment m)
  have hsum (π : Finpartition T) : (∑ ρ ∈ Finset.Iic π, f ρ) = partitionProduct m π := by
    unfold f
    rw [sum_Iic_partitionProduct_eq]
    exact Finset.prod_congr rfl fun _ h => momentFromCumulant_cumulantFromMoment m (π.ne_bot h)
  constructor
  · intro h π hπ
    have hcut (τ : Finpartition T) :
        partitionProduct m τ = ∑ ρ ∈ Finset.Iic τ, if ρ ≤ σ then f ρ else 0 := by
      rw [← h τ, ← hsum, ← Finset.sum_filter]
      congr 1
      ext
      simp [le_inf_iff]
    rw [← sum_Iic_mu_partitionProduct_eq, ← IncidenceAlgebra.moebius_inversion_bot
      (fun ρ => if ρ ≤ σ then f ρ else 0) (partitionProduct m) hcut, ite_eq_right hπ]
  · intro h π
    rw [← hsum, ← hsum]
    refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr inf_le_left) fun ρ hρ hn => h ρ ?_
    exact fun hσ => hn (Finset.mem_Iic.mpr (le_inf (Finset.mem_Iic.mp hρ) hσ))

/-- Mixed cumulants vanish across independent regions (Speed, 1983). -/
theorem cumulantFromMoment_eq_zero_of_straddles {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) {T : Finset α} (hT : T ≤ A ⊔ B) (hTA : ¬T ≤ A)
    (hTB : ¬T ≤ B) : cumulantFromMoment m T = 0 := by
  classical
  have hu : T ⊓ A ⊔ T ⊓ B = T := by rw [← inf_sup_left, inf_eq_left.2 hT]
  have hd : Disjoint (T ⊓ A) (T ⊓ B) := hind.1.mono inf_le_right inf_le_right
  have ha : T ⊓ A ≠ ⊥ := fun h => hTB (inf_eq_left.mp (by simpa [h] using hu))
  have hb : T ⊓ B ≠ ⊥ := fun h => hTA (inf_eq_left.mp (by simpa [h] using hu))
  have hne : T ⊓ A ≠ T ⊓ B := fun h => ha (hd.eq_bot_of_le h.le)
  let σ : Finpartition T := ⟨{T ⊓ A, T ⊓ B}, (Finset.supIndep_pair hne).2 hd,
    by simp only [Finset.sup_insert, Finset.sup_singleton, id, hu],
    by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨ha.symm, hb.symm⟩⟩
  have hA : T ⊓ A ∈ σ.parts := Finset.mem_insert_self _ _
  have hB : T ⊓ B ∈ σ.parts := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hT0 : T ≠ ∅ := fun h => hTA (h ▸ bot_le)
  rw [← partitionProduct_top hT0 (cumulantFromMoment m)]
  apply (partitionProduct_inf_eq_iff_cumulant_support σ).mp _ ⊤
  · intro h
    rw [top_le_iff.mp h] at hA hB
    exact hne (parts_top_subsingleton T hA hB)
  · intro π
    rw [partitionProduct_eq_mul_of_isIndependentAcross hind hT (π ⊓ σ),
      partitionProduct_eq_mul_of_isIndependentAcross hind hT π, restrict_inf, restrict_inf,
      σ.restrict_self_part_eq_top hA, σ.restrict_self_part_eq_top hB, inf_top_eq, inf_top_eq]

/-- The cumulant of a union of two nonempty independent regions vanishes. -/
theorem cumulantFromMoment_eq_zero_of_isIndependentAcross {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) (hA : A ≠ ⊥) (hB : B ≠ ⊥) :
    cumulantFromMoment m (A ⊔ B) = 0 := by
  have hAB := hind.1
  refine cumulantFromMoment_eq_zero_of_straddles hind le_rfl ?_ ?_
  · intro h
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hB
    exact (Finset.disjoint_left.1 hAB) (h (Finset.mem_union.2 (Or.inr hx))) hx
  · intro h
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hA
    exact (Finset.disjoint_left.1 hAB) hx (h (Finset.mem_union.2 (Or.inl hx)))

end Finpartition
