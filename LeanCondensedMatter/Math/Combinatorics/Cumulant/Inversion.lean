import LeanCondensedMatter.Math.Combinatorics.Cumulant.WeightedInversion
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Mobius

set_option linter.style.header false

/-!
# Moment–cumulant inversion on the partition lattice

The finite-set moment transform is defined over commutative semirings in
`Combinatorics/Cumulant/Moment.lean`. This module adds the Möbius-inverse cumulant transform and the
pointwise inversion theorems, which require a commutative ring. Their low-level pointwise inversion
requires a nonempty finite set; a normalized bundled API removes that side condition in
`Combinatorics/Cumulant/Normalized.lean`.
-/

open IncidenceAlgebra

variable {α R : Type*} [DecidableEq α] [CommRing R]

namespace Finpartition

/-- Cumulant transform obtained by Möbius inversion on the partition lattice. -/
noncomputable def cumulantFromMoment (m : Finset α → R) (S : Finset α) : R :=
  ∑ π : Finpartition S, mu R π ⊤ * partitionProduct m π

/-- The Möbius-inverse cumulant transform is normalized to `1` at the empty set,
independently of the input moment function. -/
@[simp]
theorem cumulantFromMoment_empty (m : Finset α → R) :
    cumulantFromMoment m ∅ = 1 := by
  change weightedMomentFromCumulant (fun _ π => mu R π ⊤) m ∅ = 1
  rw [weightedMomentFromCumulant_empty, mu_self]

/-- Pointwise Möbius inversion, away from the empty finite set. -/
theorem cumulantFromMoment_momentFromCumulant (κ : Finset α → R)
    {S : Finset α} (hS : S ≠ ⊥) :
    cumulantFromMoment (momentFromCumulant κ) S = κ S := by
  classical
  have hIic : Finset.Iic (⊤ : Finpartition S) = Finset.univ := by
    ext π
    simp
  have hmain := moebius_inversion_bot (α := Finpartition S)
    (fun π => partitionProduct κ π) (fun σ => ∑ π ∈ Finset.Iic σ, partitionProduct κ π)
    (fun _ => rfl) (⊤ : Finpartition S)
  rw [hIic] at hmain
  rw [partitionProduct_top hS κ] at hmain
  rw [hmain, cumulantFromMoment]
  exact Finset.sum_congr rfl fun π _ => by rw [sum_Iic_partitionProduct_eq κ π]

/-- Möbius-weighted refinement sums factor into blockwise cumulants. -/
theorem sum_Iic_mu_partitionProduct_eq (m : Finset α → R)
    {S : Finset α} (π : Finpartition S) :
    (∑ ρ ∈ Finset.Iic π, mu R ρ π * partitionProduct m ρ) =
      partitionProduct (cumulantFromMoment m) π := by
  classical
  calc
    _ = ∏ B : π.parts, cumulantFromMoment m (B : Finset α) := by
      apply sum_Iic_eq_prod_sum_of_bind π (fun ρ => mu R ρ π * partitionProduct m ρ)
        (fun _ q => mu R q ⊤ * partitionProduct m q)
      intro Q
      rw [partitionProduct_bind m π (fun B hB => Q ⟨B, hB⟩), ← Finset.univ_eq_attach,
        mu_eq_prod_restrict (R := R) (bind_le π (fun B hB => Q ⟨B, hB⟩)),
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun B _ => by
        rw [restrict_bind_eq π (fun B hB => Q ⟨B, hB⟩) B.2]
    _ = _ := Finset.prod_coe_sort π.parts (cumulantFromMoment m)

/-- Reverse pointwise inversion, by triangular uniqueness of the unit-top Möbius-weighted
transform. The empty-set value of the input moment is immaterial. -/
theorem momentFromCumulant_cumulantFromMoment (m : Finset α → R)
    {S : Finset α} (hS : S ≠ ⊥) :
    momentFromCumulant (cumulantFromMoment m) S = m S := by
  refine eq_on_nonempty_of_weightedMomentFromCumulant_eq
    (fun _ π => mu R π ⊤) (fun _ => by rw [mu_self])
    (momentFromCumulant (cumulantFromMoment m)) m ?_ S hS
  intro T hT
  exact cumulantFromMoment_momentFromCumulant (cumulantFromMoment m) hT

open Classical in
/-- Möbius inversion on coarsenings of a fixed grouping selects precisely the
fine partitions jointly connected with that grouping. The input is an arbitrary
weight on full fine partitions; it need not factor or be unsigned.

To interpret the refinement sums as products of grouped moments one must
separately prove that factorization, including any statistics-dependent sign. -/
theorem sum_mu_coarsenings_refinementWeights_eq_sum_jointlyConnected
    {S : Finset α} (ρ : Finpartition S) (w : Finpartition S → R) :
    (∑ σ ∈ Finset.univ.filter (fun σ => ρ ≤ σ),
      mu R σ ⊤ * ∑ π ∈ Finset.Iic σ, w π) =
      ∑ π ∈ Finset.univ.filter (fun π => π.JointlyConnected ρ), w π := by
  classical
  calc
    _ = ∑ σ : Finpartition S, ∑ π : Finpartition S,
        if ρ ≤ σ ∧ π ≤ σ then mu R σ ⊤ * w π else 0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hσ : ρ ≤ σ
      · simp only [hσ, ite_true, true_and, Finset.mul_sum]
        have he : Finset.Iic σ = Finset.univ.filter (fun π => π ≤ σ) := by
          ext π
          simp
        rw [he, Finset.sum_filter]
      · simp [hσ]
    _ = ∑ π : Finpartition S, ∑ σ : Finpartition S,
        if ρ ≤ σ ∧ π ≤ σ then mu R σ ⊤ * w π else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro π _
      let U := Finset.univ.filter (fun σ : Finpartition S => ρ ≤ σ ∧ π ≤ σ)
      let j : Finpartition S := U.inf id
      have hρ : ρ ≤ j := Finset.le_inf fun σ hσ => (Finset.mem_filter.mp hσ).2.1
      have hπ : π ≤ j := Finset.le_inf fun σ hσ => (Finset.mem_filter.mp hσ).2.2
      have hU : U = Finset.Icc j ⊤ := by
        ext σ
        constructor
        · intro hσ
          exact Finset.mem_Icc.mpr ⟨Finset.inf_le (f := id) hσ, le_top⟩
        · intro hσ
          have hjσ := (Finset.mem_Icc.mp hσ).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρ.trans hjσ, hπ.trans hjσ⟩
      have hconn : j = ⊤ ↔ π.JointlyConnected ρ := by
        constructor
        · intro hj σ hp hr
          have hmem : σ ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr, hp⟩
          have hle : j ≤ σ := Finset.inf_le (f := id) hmem
          rw [hj] at hle
          exact le_antisymm le_top hle
        · intro h
          exact h j hπ hρ
      calc
        _ = (∑ σ ∈ U, mu R σ ⊤) * w π := by
          rw [Finset.sum_mul]
          exact (Finset.sum_filter (fun σ : Finpartition S => ρ ≤ σ ∧ π ≤ σ)
            (fun σ => mu R σ ⊤ * w π)).symm
        _ = _ := by
          rw [hU, sum_Icc_mu_left]
          by_cases hj : j = ⊤
          · rw [ite_eq_left hj, ite_eq_left (hconn.mp hj), one_mul]
          · have hc : ¬ π.JointlyConnected ρ := fun h => hj (hconn.mpr h)
            rw [ite_eq_right hj, ite_eq_right hc, zero_mul]

open Classical in
/-- Grouped cumulants for a weighted moment transform. Only the coarsenings
of the observable grouping require blockwise factorization. This is an explicit
hypothesis on the full weighted contributions, so vanishing terms and
statistics-dependent signs are allowed. -/
theorem sum_mu_coarsenings_weightedMoment_eq_sum_jointlyConnected
    {S : Finset α} (ρ : Finpartition S)
    (w : ∀ T : Finset α, Finpartition T → R) (κ : Finset α → R)
    (hfactor : ∀ (σ : Finpartition S), ρ ≤ σ →
      ∀ Q : ∀ B : σ.parts, Finpartition (B : Finset α),
        w S (σ.bind fun B hB => Q ⟨B, hB⟩) *
            partitionProduct κ (σ.bind fun B hB => Q ⟨B, hB⟩) =
          ∏ B : σ.parts, w B.1 (Q B) * partitionProduct κ (Q B)) :
    (∑ σ ∈ Finset.univ.filter (fun σ => ρ ≤ σ),
      mu R σ ⊤ * partitionProduct (weightedMomentFromCumulant w κ) σ) =
      ∑ π ∈ Finset.univ.filter (fun π => π.JointlyConnected ρ),
        w S π * partitionProduct κ π := by
  classical
  rw [← sum_mu_coarsenings_refinementWeights_eq_sum_jointlyConnected ρ
    (fun π => w S π * partitionProduct κ π)]
  apply Finset.sum_congr rfl
  intro σ hσ
  congr 1
  rw [sum_Iic_eq_prod_sum_of_bind σ
    (fun π => w S π * partitionProduct κ π)
    (fun B q => w B.1 q * partitionProduct κ q) (hfactor σ (Finset.mem_filter.mp hσ).2)]
  exact (Finset.prod_coe_sort σ.parts (weightedMomentFromCumulant w κ)).symm

open Classical in
/-- The ordinary grouped moment-cumulant formula is the unit-weight case. -/
theorem sum_mu_coarsenings_partitionProduct_moment_eq_sum_jointlyConnected
    {S : Finset α} (ρ : Finpartition S) (κ : Finset α → R) :
    (∑ σ ∈ Finset.univ.filter (fun σ => ρ ≤ σ),
      mu R σ ⊤ * partitionProduct (momentFromCumulant κ) σ) =
      ∑ π ∈ Finset.univ.filter (fun π => π.JointlyConnected ρ),
        partitionProduct κ π := by
  classical
  have hw : weightedMomentFromCumulant (fun _ _ => (1 : R)) κ = momentFromCumulant κ :=
    funext (weightedMomentFromCumulant_one κ)
  simpa only [hw, one_mul] using
    (sum_mu_coarsenings_weightedMoment_eq_sum_jointlyConnected ρ
      (fun _ _ => 1) κ (by
        intro σ _ Q
        simp only [one_mul]
        rw [partitionProduct_bind, ← Finset.univ_eq_attach]))

end Finpartition
