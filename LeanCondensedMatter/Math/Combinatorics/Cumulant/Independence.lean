import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion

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

/-- Partition products factor across independent regions. -/
theorem partitionProduct_eq_mul_of_isIndependentAcross {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) (π : Finpartition (A ⊔ B)) :
    partitionProduct m π = partitionProduct m (π.restrict le_sup_left) *
      partitionProduct m (π.restrict le_sup_right) := by
  obtain ⟨-, hm0, hfact⟩ := hind
  rw [partitionProduct_restrict_eq_prod_inf π le_sup_left hm0,
    partitionProduct_restrict_eq_prod_inf π le_sup_right hm0, ← Finset.prod_mul_distrib,
    partitionProduct]
  exact Finset.prod_congr rfl fun C hC => hfact C (π.le hC)

end Monoid

variable [CommRing R]

/-- Mixed cumulants vanish across independent regions (Speed, 1983).
The cumulant function with mixed blocks set to zero reconstructs the same moments,
so uniqueness of the moment transform identifies it with the original cumulants. -/
theorem cumulantFromMoment_eq_zero_of_straddles {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) {T : Finset α} (hT : T ≤ A ⊔ B) (hTA : ¬T ≤ A)
    (hTB : ¬T ≤ B) : cumulantFromMoment m T = 0 := by
  classical
  obtain ⟨hAB, hm0, hfact⟩ := hind
  let κ := cumulantFromMoment m
  let κ' : Finset α → R := fun U => if U ≤ A ∨ U ≤ B then κ U else 0
  have hmoment (U : Finset α) : momentFromCumulant κ U = m U := by
    by_cases h : U = ∅
    · subst U
      exact (momentFromCumulant_empty κ).trans hm0.symm
    · exact momentFromCumulant_cumulantFromMoment m h
  have hrec (U : Finset α) (hU : U ≤ A ⊔ B) (hU0 : U ≠ ∅) :
      momentFromCumulant κ' U = m U := by
    have hunion : U ⊓ A ⊔ U ⊓ B = U := by
      rw [← inf_sup_left, inf_eq_left.2 hU]
    have hd : Disjoint (U ⊓ A) (U ⊓ B) := hAB.mono inf_le_right inf_le_right
    have hne : U ⊓ A ≠ U ⊓ B := by
      intro h
      have hz : U ⊓ A = ⊥ := hd.eq_bot_of_le h.le
      exact hU0 (show U = ⊥ from by simpa only [← h, sup_idem, hz] using hunion.symm)
    let σ : Finpartition U :=
      Finpartition.ofErase {U ⊓ A, U ⊓ B} ((Finset.supIndep_pair hne).2 hd)
        (by simp only [Finset.sup_insert, Finset.sup_singleton, id, hunion])
    have hparts : σ.parts = ({U ⊓ A, U ⊓ B} : Finset (Finset α)).erase ⊥ := rfl
    have hgood (π : Finpartition U) : (∀ C ∈ π.parts, C ≤ A ∨ C ≤ B) ↔ π ≤ σ := by
      constructor
      · intro h C hC
        rcases h C hC with hCA | hCB
        · have hle : C ≤ U ⊓ A := le_inf (π.le hC) hCA
          refine ⟨U ⊓ A, ?_, hle⟩
          rw [hparts]
          exact Finset.mem_erase.mpr ⟨ne_bot_of_le_ne_bot (π.ne_bot hC) hle,
            Finset.mem_insert_self _ _⟩
        · have hle : C ≤ U ⊓ B := le_inf (π.le hC) hCB
          refine ⟨U ⊓ B, ?_, hle⟩
          rw [hparts]
          exact Finset.mem_erase.mpr ⟨ne_bot_of_le_ne_bot (π.ne_bot hC) hle,
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      · intro h C hC
        obtain ⟨D, hD, hCD⟩ := h hC
        rw [hparts] at hD
        have hmem := Finset.mem_of_mem_erase hD
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl
        · exact Or.inl (hCD.trans inf_le_right)
        · exact Or.inr (hCD.trans inf_le_right)
    have hprod (π : Finpartition U) : partitionProduct κ' π =
        if π ≤ σ then partitionProduct κ π else 0 := by
      simp only [partitionProduct, κ', Finset.prod_ite_zero, hgood]
    rw [momentFromCumulant_eq_sum]
    simp_rw [hprod]
    rw [← Finset.sum_filter]
    have hf : (Finset.univ.filter (fun π : Finpartition U => π ≤ σ)) = Finset.Iic σ := by
      ext π
      simp
    have hnot : U ⊓ A ∉ ({U ⊓ B} : Finset (Finset α)) := by
      simpa only [Finset.mem_singleton] using hne
    have hbot : momentFromCumulant κ (⊥ : Finset α) = 1 := momentFromCumulant_empty κ
    rw [hf, sum_Iic_partitionProduct_eq, partitionProduct, hparts,
      Finset.prod_erase _ hbot, Finset.prod_insert hnot,
      Finset.prod_singleton, hmoment, hmoment]
    exact (hfact U hU).symm
  have heq : κ T = κ' T := by
    apply eq_on_nonempty_of_weightedPartitionSum_eq (fun _ _ => 1) (fun _ _ => rfl)
    · intro U hUT hU0
      change momentFromCumulant κ U = momentFromCumulant κ' U
      rw [hmoment, hrec U (hUT.trans hT) hU0]
    · exact fun h => hTA (h ▸ bot_le)
  simpa [κ', κ, hTA, hTB] using heq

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
