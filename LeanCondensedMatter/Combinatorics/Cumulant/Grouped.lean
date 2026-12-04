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

/-- A two-block grouping is connected precisely when the elementary partition
does not refine the grouping. -/
theorem common_coarsening_eq_top_iff_not_le_of_card_two
    (ρ π : Finpartition S) (hcard : ρ.parts.card = 2) :
    (∀ σ : Finpartition S, ρ ≤ σ → π ≤ σ → σ = ⊤) ↔ ¬ π ≤ ρ := by
  classical
  have hn : ρ ≠ ⊤ := by
    intro h
    have hc := Finset.card_le_card (parts_top_subset S)
    rw [← h, hcard, Finset.card_singleton] at hc
    omega
  constructor
  · intro h hp
    exact hn (h ρ le_rfl hp)
  · intro h σ hρ hπ
    let e := coarseningsOrderIsoBlockPartitions ρ
    let b : {τ : Finpartition S // ρ ≤ τ} := ⟨ρ, le_rfl⟩
    let t : {τ : Finpartition S // ρ ≤ τ} := ⟨⊤, le_top⟩
    have hb : e b = ⊥ := by
      apply le_antisymm _ bot_le
      have hle : b ≤ e.symm ⊥ := (e.symm ⊥).2
      simpa using e.monotone hle
    have ht : e t = ⊤ := by
      apply le_antisymm le_top
      have hle : e.symm ⊤ ≤ t := by
        change (e.symm ⊤).1 ≤ (⊤ : Finpartition S)
        exact le_top
      simpa using e.monotone hle
    rcases eq_bot_or_eq_top_of_card_two hcard (e ⟨σ, hρ⟩) with hs | hs
    · have he := congrArg Subtype.val (e.injective (hs.trans hb.symm))
      exact (h (he ▸ hπ)).elim
    · exact congrArg Subtype.val (e.injective (hs.trans ht.symm))

/-- The ordinary second cumulant is the joint moment minus the product of the
two one-variable moments. -/
theorem cumulantFromMoment_pair (m : Finset α → R) {a b : α} (hab : a ≠ b) :
    cumulantFromMoment m {a, b} = m {a, b} - m {a} * m {b} := by
  classical
  let T : Finset α := {a, b}
  have hcard : T.card = 2 := by simp [T, hab]
  have hT : T ≠ ∅ := by simp [T]
  have hne : (⊥ : Finpartition T) ≠ ⊤ := by
    intro h
    have hc := Finset.card_le_card (parts_top_subset T)
    rw [← h, card_bot, hcard, Finset.card_singleton] at hc
    omega
  have hu : (Finset.univ : Finset (Finpartition T)) = {⊤, ⊥} := by
    ext π
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact (eq_bot_or_eq_top_of_card_two hcard π).elim Or.inr Or.inl
  have hI : Finset.Icc (⊥ : Finpartition T) ⊤ = Finset.univ := by
    ext π
    simp
  have hmu := sum_Icc_mu_left (𝕜 := R) (⊥ : Finpartition T) ⊤
  rw [hI, hu, Finset.sum_insert (by simpa using Ne.symm hne),
    Finset.sum_singleton, mu_self, ite_eq_right hne] at hmu
  have hm : mu R (⊥ : Finpartition T) ⊤ = -1 := by
    calc
      _ = (1 + mu R (⊥ : Finpartition T) ⊤) - 1 := by rw [add_comm, add_sub_cancel_right]
      _ = -1 := by rw [hmu]; simp
  change cumulantFromMoment m T = _
  rw [cumulantFromMoment, hu, Finset.sum_insert (by simpa using Ne.symm hne),
    Finset.sum_singleton, mu_self, one_mul, partitionProduct_top hT, hm, neg_one_mul]
  have hp : partitionProduct m (⊥ : Finpartition T) = m {a} * m {b} := by
    rw [partitionProduct, parts_bot, Finset.prod_map]
    simp [T, hab]
  rw [hp, sub_eq_add_neg]

end Finpartition
