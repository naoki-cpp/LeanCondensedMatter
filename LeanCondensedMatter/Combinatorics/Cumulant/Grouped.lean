import LeanCondensedMatter.Combinatorics.Cumulant.Inversion
import Mathlib.Data.Finset.Lattice.Fold

set_option linter.style.header false

/-!
# Cumulants of grouped variables

The Leonov–Shiryaev product formula selects elementary partitions whose only common
coarsening with the grouping partition is the indiscrete partition. The formulation
uses common coarsenings directly, so no additional join instance on finite partitions
is needed.

For weighted moments the formula requires multiplicativity of the weighted summand under
refinement of coarsenings of the grouping. This permits vanishing connected blocks, for
example odd fermionic blocks, without imposing multiplicativity on their unused signs.

Reference: Leonov and Shiryaev, *On a Method of Calculation of Semi-Invariants*,
Theory of Probability and its Applications **4** (1959), 319–329.
-/

open IncidenceAlgebra

namespace Finpartition

variable {α R : Type*} [DecidableEq α] [CommRing R] {S : Finset α}

open Classical in
/-- Möbius summation over common coarsenings selects exactly the partitions
that connect the blocks of the grouping. No multiplicativity of the summand
is required. -/
theorem sum_coarsenings_mu_mul_sum_refinements_eq_sum_connected
    (ρ : Finpartition S) (f : Finpartition S → R) :
    (∑ σ ∈ Finset.Ici ρ, mu R σ ⊤ * ∑ π ∈ Finset.Iic σ, f π) =
      ∑ π ∈ Finset.univ.filter
        (fun π => ∀ σ : Finpartition S, ρ ≤ σ → π ≤ σ → σ = ⊤), f π := by
  classical
  have hfilter (σ : Finpartition S) :
      Finset.univ.filter (fun π : Finpartition S => π ≤ σ) = Finset.Iic σ := by
    ext π
    simp
  calc
    _ = ∑ σ ∈ Finset.Ici ρ, ∑ π : Finpartition S,
          if π ≤ σ then mu R σ ⊤ * f π else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [← hfilter σ, Finset.sum_filter, Finset.mul_sum]
      simp only [mul_ite, mul_zero]
    _ = ∑ π : Finpartition S, ∑ σ ∈ Finset.Ici ρ,
          if π ≤ σ then mu R σ ⊤ * f π else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      rw [← Finset.sum_filter]
      let C := (Finset.Ici ρ).filter (fun σ => π ≤ σ)
      let j := C.inf id
      have hmem (σ : Finpartition S) : σ ∈ C ↔ ρ ≤ σ ∧ π ≤ σ := by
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
          ∀ σ : Finpartition S, ρ ≤ σ → π ≤ σ → σ = ⊤ := by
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

open Classical in
/-- Weighted Leonov–Shiryaev product formula. The grouping blocks are treated as
variables in their own right; each group moment is the elementary weighted moment
on the union of its blocks. Refinement multiplicativity of the weighted block product is required only above
the fixed grouping partition. -/
theorem cumulantFromMoment_grouped_weightedMomentFromCumulant
    (ρ : Finpartition S) (w : ∀ T : Finset α, Finpartition T → R)
    (κ : Finset α → R)
    (hWeight : ∀ (σ : Finpartition S), ρ ≤ σ →
      ∀ Q : ∀ B : σ.parts, Finpartition (B : Finset α),
        w S (σ.bind fun B hB => Q ⟨B, hB⟩) *
          partitionProduct κ (σ.bind fun B hB => Q ⟨B, hB⟩) =
            ∏ B : σ.parts, w B.1 (Q B) * partitionProduct κ (Q B)) :
    cumulantFromMoment
        (fun C : Finset (Finset α) => weightedMomentFromCumulant w κ (C.biUnion id))
        ρ.parts =
      ∑ π ∈ Finset.univ.filter
        (fun π => ∀ σ : Finpartition S, ρ ≤ σ → π ≤ σ → σ = ⊤),
        w S π * partitionProduct κ π := by
  classical
  let m := weightedMomentFromCumulant w κ
  let e := coarseningsOrderIsoBlockPartitions ρ
  let t : {σ : Finpartition S // ρ ≤ σ} := ⟨⊤, le_top⟩
  have ht : e t = ⊤ := by
    apply le_antisymm le_top
    have hle : e.symm ⊤ ≤ t := by
      change (e.symm ⊤).1 ≤ (⊤ : Finpartition S)
      exact le_top
    simpa using e.monotone hle
  calc
    _ = ∑ σ : {σ : Finpartition S // ρ ≤ σ},
          mu R σ.1 ⊤ * partitionProduct m σ.1 := by
      rw [cumulantFromMoment, ← Equiv.sum_comp e.toEquiv
        (fun Q : Finpartition ρ.parts =>
          mu R Q ⊤ * partitionProduct (fun C => m (C.biUnion id)) Q)]
      apply Finset.sum_congr rfl
      intro σ _
      have hmu := IncidenceAlgebra.mu_orderIso_apply (R := R) e σ t
      rw [ht] at hmu
      have hambient := IncidenceAlgebra.mu_subtype_ge_apply (R := R) σ t
      change mu R (e σ) ⊤ * partitionProduct (fun C => m (C.biUnion id)) (e σ) =
        mu R σ.1 ⊤ * partitionProduct m σ.1
      rw [hmu, hambient]
      have hprod :=
        partitionProduct_coarseningsEquivBlockPartitions_symm ρ
          (coarseningsEquivBlockPartitions ρ σ) m
      rw [Equiv.symm_apply_apply] at hprod
      change mu R σ.1 ⊤ * partitionProduct (fun C => m (C.biUnion id))
          (coarseningsEquivBlockPartitions ρ σ) = _
      exact congrArg (fun x => mu R σ.1 ⊤ * x) hprod.symm
    _ = ∑ σ ∈ Finset.Ici ρ, mu R σ ⊤ * partitionProduct m σ := by
      rw [Finset.sum_subtype (Finset.Ici ρ)
        (fun σ => (Finset.mem_Ici : σ ∈ Finset.Ici ρ ↔ ρ ≤ σ))
        (fun σ => mu R σ ⊤ * partitionProduct m σ)]
    _ = ∑ σ ∈ Finset.Ici ρ, mu R σ ⊤ *
          ∑ π ∈ Finset.Iic σ, w S π * partitionProduct κ π := by
      apply Finset.sum_congr rfl
      intro σ hσ
      apply congrArg (fun x => mu R σ ⊤ * x)
      symm
      calc
        _ = ∏ B : σ.parts, weightedMomentFromCumulant w κ B.1 := by
          apply sum_Iic_eq_prod_sum_of_bind σ (fun π => w S π * partitionProduct κ π)
            (fun B q => w B.1 q * partitionProduct κ q)
          intro Q
          exact hWeight σ (Finset.mem_Ici.mp hσ) Q
        _ = _ := Finset.prod_coe_sort σ.parts m
    _ = _ := sum_coarsenings_mu_mul_sum_refinements_eq_sum_connected ρ
      (fun π => w S π * partitionProduct κ π)

open Classical in
/-- If the grouping consists of pairs and odd block weights vanish, a refinement
of the grouping other than the grouping itself contributes zero. Thus subtracting
the separated-pair term removes every nonmixing partition. For a grouping of two
pairs this is the connected composite two-point moment. For more than two groups
it is not in general the full grouped cumulant. -/
theorem sum_sub_pair_partition_eq_sum_filter_not_le
    (ρ : Finpartition S) (κ : Finset α → R) (w : Finpartition S → R)
    (hpair : ∀ B ∈ ρ.parts, B.card = 2)
    (hodd : ∀ B : Finset α, ¬ Even B.card → κ B = 0) :
    (∑ π : Finpartition S, w π * partitionProduct κ π) - w ρ * partitionProduct κ ρ =
      ∑ π ∈ Finset.univ.filter (fun π => ¬ π ≤ ρ), w π * partitionProduct κ π := by
  classical
  rw [← Finset.sum_erase_add Finset.univ (fun π => w π * partitionProduct κ π)
    (Finset.mem_univ ρ), add_sub_cancel_right]
  symm
  apply Finset.sum_subset
  · intro π hπ
    exact Finset.mem_erase.mpr
      ⟨fun h => (Finset.mem_filter.mp hπ).2 (h ▸ le_rfl), Finset.mem_univ _⟩
  · intro π hπ hn
    have href : π ≤ ρ := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    obtain ⟨A, hA, hAodd⟩ : ∃ A ∈ π.parts, ¬ Even A.card := by
      by_contra! heven
      have heq : π = ρ := by
        apply le_antisymm href
        intro B hB
        obtain ⟨A, hA, hAB⟩ := exists_le_of_le href hB
        have hpos := Finset.card_pos.mpr (π.nonempty_of_mem_parts hA)
        have hle := Finset.card_le_card hAB
        have hBcard := hpair B hB
        obtain ⟨k, hk⟩ := heven A hA
        have hBA : B ≤ A := (Finset.eq_of_subset_of_card_le hAB (by omega)).ge
        exact ⟨A, hA, hBA⟩
      exact (Finset.mem_erase.mp hπ).1 heq
    rw [partitionProduct, Finset.prod_eq_zero hA (hodd A hAodd), mul_zero]

end Finpartition
