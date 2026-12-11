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

/-- Mixed cumulants vanish across independent regions (Speed, 1983). In the moment
expansion, refinements of the two-region partition reproduce the factorized moment.
Every other proper partition has a mixed block, whose cumulant vanishes inductively. -/
theorem cumulantFromMoment_eq_zero_of_straddles {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) {T : Finset α} (hT : T ≤ A ⊔ B) (hTA : ¬T ≤ A)
    (hTB : ¬T ≤ B) : cumulantFromMoment m T = 0 := by
  classical
  obtain ⟨hAB, -, hfact⟩ := hind
  revert hT hTA hTB
  refine Finset.strongInductionOn T ?_
  intro T ih hT hTA hTB
  have hT0 : T ≠ ∅ := fun h => hTA (h ▸ bot_le)
  obtain ⟨x, hxT, hxA⟩ := Finset.not_subset.1 hTA
  have hxB : x ∈ B := (Finset.mem_union.1 (hT hxT)).resolve_left hxA
  have hTB' : T ⊓ B ≠ ⊥ := Finset.ne_empty_of_mem (Finset.mem_inter.2 ⟨hxT, hxB⟩)
  obtain ⟨y, hyT, hyB⟩ := Finset.not_subset.1 hTB
  have hyA : y ∈ A := (Finset.mem_union.1 (hT hyT)).resolve_right hyB
  have hTA' : T ⊓ A ≠ ⊥ := Finset.ne_empty_of_mem (Finset.mem_inter.2 ⟨hyT, hyA⟩)
  have hdisj : Disjoint (T ⊓ A) (T ⊓ B) := hAB.mono inf_le_right inf_le_right
  have hunion : T ⊓ A ⊔ T ⊓ B = T := by
    rw [← inf_sup_left]
    exact inf_eq_left.2 hT
  let σ : Finpartition T := (Finpartition.indiscrete hTA').extend hTB' hdisj hunion
  have hparts : σ.parts = insert (T ⊓ B) {T ⊓ A} := rfl
  have hmemA : T ⊓ A ∈ σ.parts := by rw [hparts]; simp
  have hmemB : T ⊓ B ∈ σ.parts := by rw [hparts]; simp
  have hσ : σ ≠ ⊤ := by
    intro h
    rw [h] at hmemA
    have he := Finset.mem_singleton.mp (Finpartition.parts_top_subset T hmemA)
    exact hTA (calc T = T ⊓ A := he.symm
                    _ ≤ A := inf_le_right)
  let κ := cumulantFromMoment m
  have hzero (π : Finpartition T) (hne : π ≠ ⊤) (hπ : ¬π ≤ σ) :
      partitionProduct κ π = 0 := by
    have hπ' : ¬∀ ⦃b : Finset α⦄, b ∈ π.parts → ∃ c ∈ σ.parts, b ≤ c := hπ
    push Not at hπ'
    obtain ⟨C, hC, hCnot⟩ := hπ'
    have hCnotA : ¬C ≤ A := fun h => hCnot (T ⊓ A) hmemA (le_inf (π.le hC) h)
    have hCnotB : ¬C ≤ B := fun h => hCnot (T ⊓ B) hmemB (le_inf (π.le hC) h)
    exact Finset.prod_eq_zero hC
      (ih C (part_ssubset_of_ne_top π hne hC) ((π.le hC).trans hT) hCnotA hCnotB)
  have hne : T ⊓ B ∉ ({T ⊓ A} : Finset (Finset α)) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hTA' (disjoint_self.1 (h ▸ hdisj.symm))
  have hrefine : (∑ π ∈ Finset.Iic σ, partitionProduct κ π) = m T := by
    rw [sum_Iic_partitionProduct_eq κ σ, partitionProduct, hparts,
      Finset.prod_insert hne, Finset.prod_singleton]
    change momentFromCumulant (cumulantFromMoment m) (T ⊓ B) *
      momentFromCumulant (cumulantFromMoment m) (T ⊓ A) = m T
    rw [momentFromCumulant_cumulantFromMoment m hTB',
      momentFromCumulant_cumulantFromMoment m hTA', mul_comm]
    exact (hfact T hT).symm
  have hproper : (∑ π ∈ (Finset.univ : Finset (Finpartition T)).erase ⊤,
      partitionProduct κ π) = m T := by
    rw [← hrefine]
    symm
    apply Finset.sum_subset
    · intro π hπ
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      subst π
      exact hσ (top_le_iff.mp (Finset.mem_Iic.mp hπ))
    · intro π hπ hn
      exact hzero π (Finset.mem_erase.mp hπ).1 (fun h => hn (Finset.mem_Iic.mpr h))
  have hm := momentFromCumulant_cumulantFromMoment m hT0
  change momentFromCumulant κ T = m T at hm
  rw [momentFromCumulant_eq_sum,
    ← Finset.sum_erase_add Finset.univ (partitionProduct κ) (Finset.mem_univ ⊤),
    hproper, partitionProduct_top hT0] at hm
  exact add_left_cancel (hm.trans (add_zero (m T)).symm)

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
