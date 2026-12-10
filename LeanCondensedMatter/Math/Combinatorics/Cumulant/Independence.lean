import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion

set_option linter.style.header false

/-!
# Cumulants vanish across independent finite-set regions

If a moment function valued in a commutative ring factors across a disjoint pair of finite sets,
every cumulant that straddles both regions vanishes.
-/

open IncidenceAlgebra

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

/-- Candidate cumulant that vanishes on sets straddling both regions. -/
noncomputable def splitCumulant (m : Finset α → R) (A B T : Finset α) : R :=
  if T ≤ A ∨ T ≤ B then cumulantFromMoment m T else 0

private theorem momentFromCumulant_splitCumulant_of_le {m : Finset α → R}
    {A B T : Finset α} (hT : T ≠ ⊥) (hTA : T ≤ A ∨ T ≤ B) :
    momentFromCumulant (splitCumulant m A B) T = m T := by
  have heq : ∀ π : Finpartition T,
      partitionProduct (splitCumulant m A B) π = partitionProduct (cumulantFromMoment m) π :=
    fun π => Finset.prod_congr rfl fun C hC => by
      have hCregion : C ≤ A ∨ C ≤ B :=
        hTA.imp (fun h => (π.le hC).trans h) (fun h => (π.le hC).trans h)
      simp [splitCumulant, hCregion]
  rw [momentFromCumulant]
  simp_rw [heq]
  exact momentFromCumulant_cumulantFromMoment m hT

private theorem momentFromCumulant_splitCumulant_eq {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) :
    ∀ T ≤ A ⊔ B, momentFromCumulant (splitCumulant m A B) T = m T := by
  classical
  obtain ⟨hAB, hm0, hfact⟩ := hind
  intro T hT
  by_cases hT0 : T = ⊥
  · subst T
    exact (momentFromCumulant_empty (splitCumulant m A B)).trans hm0.symm
  by_cases hTA : T ≤ A
  · exact momentFromCumulant_splitCumulant_of_le hT0 (Or.inl hTA)
  by_cases hTB : T ≤ B
  · exact momentFromCumulant_splitCumulant_of_le hT0 (Or.inr hTB)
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
  set σ₀ : Finpartition T := (Finpartition.indiscrete hTA').extend hTB' hdisj hunion with hσ₀_def
  have hσ₀parts : σ₀.parts = insert (T ⊓ B) {T ⊓ A} := rfl
  have hzero : ∀ π : Finpartition T, ¬π ≤ σ₀ → partitionProduct (splitCumulant m A B) π = 0 := by
    intro π hπ
    have hπ' : ¬∀ ⦃b : Finset α⦄, b ∈ π.parts → ∃ c ∈ σ₀.parts, b ≤ c := hπ
    push Not at hπ'
    obtain ⟨C, hC, hCnot⟩ := hπ'
    have hmemA : T ⊓ A ∈ σ₀.parts := by rw [hσ₀parts]; simp
    have hmemB : T ⊓ B ∈ σ₀.parts := by rw [hσ₀parts]; simp
    have hCnotA : ¬C ≤ A := fun h => hCnot (T ⊓ A) hmemA (le_inf (π.le hC) h)
    have hCnotB : ¬C ≤ B := fun h => hCnot (T ⊓ B) hmemB (le_inf (π.le hC) h)
    exact Finset.prod_eq_zero hC (by simp [splitCumulant, hCnotA, hCnotB])
  have hsum : momentFromCumulant (splitCumulant m A B) T =
      ∑ π ∈ Finset.Iic σ₀, partitionProduct (splitCumulant m A B) π := by
    symm
    unfold momentFromCumulant
    apply Finset.sum_subset (Finset.subset_univ _)
    intro π _ hπ
    exact hzero π (fun h => hπ (Finset.mem_Iic.mpr h))
  have hne : T ⊓ B ∉ ({T ⊓ A} : Finset (Finset α)) := by
    simp only [Finset.mem_singleton]
    intro h
    exact hTA' (disjoint_self.1 (h ▸ hdisj.symm))
  rw [hsum, sum_Iic_partitionProduct_eq (splitCumulant m A B) σ₀, partitionProduct, hσ₀parts,
    Finset.prod_insert hne, Finset.prod_singleton,
    momentFromCumulant_splitCumulant_of_le (A := A) (B := B) hTB'
      (Or.inr (inf_le_right : T ⊓ B ≤ B)),
    momentFromCumulant_splitCumulant_of_le (A := A) (B := B) hTA'
      (Or.inl (inf_le_right : T ⊓ A ≤ A)), mul_comm]
  exact (hfact T hT).symm

/-- The true cumulant agrees with `splitCumulant` on every nonempty subset of the two regions. -/
theorem cumulantFromMoment_eq_splitCumulant_of_le {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) {T : Finset α} (hT : T ≤ A ⊔ B) (hT0 : T ≠ ⊥) :
    cumulantFromMoment m T = splitCumulant m A B T := by
  have hkey : cumulantFromMoment m T =
      cumulantFromMoment (momentFromCumulant (splitCumulant m A B)) T := by
    simp only [cumulantFromMoment, ite_eq_right (show T ≠ ∅ from hT0), partitionProduct]
    refine Finset.sum_congr rfl fun π _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun C hC =>
      (momentFromCumulant_splitCumulant_eq hind C ((π.le hC).trans hT)).symm
  rw [hkey, cumulantFromMoment_momentFromCumulant (splitCumulant m A B) hT0]

/-- Any set straddling both independent regions has vanishing cumulant. -/
theorem cumulantFromMoment_eq_zero_of_straddles {m : Finset α → R} {A B : Finset α}
    (hind : IsIndependentAcross m A B) {T : Finset α} (hT : T ≤ A ⊔ B) (hTA : ¬T ≤ A)
    (hTB : ¬T ≤ B) : cumulantFromMoment m T = 0 := by
  have hT0 : T ≠ ⊥ := fun h => hTA (h ▸ bot_le)
  rw [cumulantFromMoment_eq_splitCumulant_of_le hind hT hT0, splitCumulant,
    ite_eq_right (not_or.2 ⟨hTA, hTB⟩)]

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
