import Mathlib.GroupTheory.Perm.Cycle.Factors
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Permutation.OrbitPartition
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing

set_option linter.style.header false

/-!
# Connected decomposition of finite permutations

All permutations act directly on their finite support set. The ambient label
type may be infinite. The orbit partition includes singleton fixed points.
Only the full-domain corollaries require a finite ambient type.
-/

namespace Combinatorics

open Equiv Equiv.Perm Finset

variable {α : Type*}

private theorem sameCycle_permCongr_iff {β : Type*} (e : α ≃ β) (σ : Equiv.Perm α)
    (x y : α) :
    (e.permCongr σ).SameCycle (e x) (e y) ↔ σ.SameCycle x y := by
  apply exists_congr
  intro z
  have hpow : e.permCongr (σ ^ z) = (e.permCongr σ) ^ z := by
    simpa using map_zpow e.permCongrHom σ z
  rw [← hpow]
  simp [Equiv.permCongr_apply]

private theorem sameCycle_sigmaCongrRight_iff_fst_eq {ι : Type*} {β : ι → Type*}
    (c : ∀ i, {σ : Equiv.Perm (β i) // σ.IsCycleOn Set.univ})
    (x y : Σ i, β i) :
    (Equiv.Perm.sigmaCongrRight (fun i => (c i).1)).SameCycle x y ↔ x.1 = y.1 := by
  let f := fun i => (c i).1
  have hpow (z : ℤ) : (Equiv.Perm.sigmaCongrRight f) ^ z =
      Equiv.Perm.sigmaCongrRight (f ^ z) := by
    simpa using (map_zpow (Equiv.Perm.sigmaCongrRightHom β) f z).symm
  constructor
  · rintro ⟨z, hz⟩
    rw [← hz, hpow]
    rfl
  · rintro hij
    rcases x with ⟨i, x⟩
    rcases y with ⟨j, y⟩
    cases hij
    obtain ⟨z, hz⟩ := (c i).2.2 (Set.mem_univ x) (Set.mem_univ y)
    refine ⟨z, ?_⟩
    rw [hpow]
    exact congrArg (Sigma.mk i) hz

private theorem cycleOn_congr {β : Type*} (e : α ≃ β) (σ : Perm α) :
    σ.IsCycleOn Set.univ ↔ (e.permCongr σ).IsCycleOn Set.univ := by
  constructor
  · intro h
    refine ⟨(e.permCongr σ).bijOn (by simp), ?_⟩
    intro x _ y _
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact (sameCycle_permCongr_iff e σ a b).mpr (h.2 (Set.mem_univ _) (Set.mem_univ _))
  · intro h
    exact ⟨σ.bijOn (by simp), fun x _ y _ =>
      (sameCycle_permCongr_iff e σ x y).mp (h.2 (Set.mem_univ _) (Set.mem_univ _))⟩

variable [DecidableEq α] {S : Finset α}

private abbrev SingleOrbitPerm (B : Finset α) :=
  {σ : Perm ↥B // σ.IsCycleOn Set.univ ∧ B.Nonempty}

private noncomputable def orbitOn (σ : Perm ↥S) : Finpartition S := by
  classical
  exact Finpartition.reindexUnivEquiv S (Equiv.refl ↥S) (orbitFinpartition σ)

private theorem part_eq_iff_cycle (σ : Perm ↥S) (x y : ↥S) :
    (orbitOn σ).part x.val = (orbitOn σ).part y.val ↔ σ.SameCycle x y := by
  classical
  let P := orbitFinpartition σ
  let emb : ↥S ↪ α := ⟨Subtype.val, Subtype.val_injective⟩
  have h (a : ↥S) : (orbitOn σ).part a.val = (P.part a).map emb :=
    (orbitOn σ).part_eq_of_mem
      (Finset.mem_map.mpr ⟨P.part a, P.part_mem.mpr (mem_univ a), rfl⟩)
      (Finset.mem_map.mpr ⟨a, P.mem_part (mem_univ a), rfl⟩)
  rw [h, h, (Finset.map_injective emb).eq_iff,
    ← P.mem_part_iff_part_eq_part (mem_univ x) (mem_univ y)]
  exact (mem_part_orbitFinpartition_iff σ y x).trans ⟨SameCycle.symm, SameCycle.symm⟩

private theorem length_orbitOn (σ : Perm ↥S) :
    (transpositionGenerators ↥S).wordLength σ = S.card - (orbitOn σ).parts.card := by
  classical
  have _ho := (orbitOn σ).card_parts_le_card
  have _hu := (orbitFinpartition σ).card_parts_le_card
  have _hc := _hu
  rw [Finset.card_univ] at _hc
  have _hs := _hc
  rw [Fintype.card_coe] at _hs
  have h := Fintype.card_congr
    (Finpartition.reindexUnivPartsEquiv S (Equiv.refl ↥S) (orbitFinpartition σ))
  simp only [Fintype.card_coe] at h
  change (orbitFinpartition σ).parts.card = (orbitOn σ).parts.card at h
  calc
    _ = Fintype.card ↥S - (orbitFinpartition σ).parts.card :=
      transposition_wordLength_eq_card_sub_card_orbitFinpartition σ
    _ = _ := by rw [Fintype.card_coe, h]

private noncomputable def assemble (π : Finpartition S)
    (c : ∀ B : π.parts, SingleOrbitPerm B.1) : Perm ↥S :=
  π.equivSigmaParts.symm.permCongr (Perm.sigmaCongrRight fun B => (c B).1)

private theorem orbitOn_assemble (π : Finpartition S)
    (c : ∀ B : π.parts, SingleOrbitPerm B.1) : orbitOn (assemble π c) = π := by
  let d := fun B : π.parts => (⟨(c B).1, (c B).2.1⟩ :
    {σ : Perm ↥B.val // σ.IsCycleOn Set.univ})
  let e := π.equivSigmaParts
  refine Finpartition.eq_of_part_eq_on _ _ fun x hx => ?_
  ext y
  by_cases hy : y ∈ S
  · let a : ↥S := ⟨y, hy⟩
    let b : ↥S := ⟨x, hx⟩
    rw [(orbitOn (assemble π c)).mem_part_iff_part_eq_part hy hx, π.mem_part_iff_part_eq_part hy hx]
    change (orbitOn (assemble π c)).part a.val = (orbitOn (assemble π c)).part b.val ↔ _
    rw [part_eq_iff_cycle]
    have h := sameCycle_permCongr_iff e.symm
      (Perm.sigmaCongrRight fun B => (d B).1) (e a) (e b)
    simpa [assemble, d, e, a, b, Finpartition.equivSigmaParts] using
      h.trans (sameCycle_sigmaCongrRight_iff_fst_eq d (e a) (e b))
  · exact iff_of_false (fun h => hy ((orbitOn (assemble π c)).part_subset x h))
      (fun h => hy (π.part_subset x h))

private theorem assemble_apply (π : Finpartition S)
    (c : ∀ B : π.parts, SingleOrbitPerm B.1) (B : π.parts) (x : ↥B.val) :
    assemble π c (π.equivSigmaParts.symm ⟨B, x⟩) =
      π.equivSigmaParts.symm ⟨B, (c B).1 x⟩ := by
  simp only [assemble, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.sigmaCongrRight_apply]

/-- A permutation preserving each fiber acts by a permutation on every fiber. -/
private theorem split_perm {ι : Type*} {β : ι → Type*} [∀ i, Finite (β i)]
    (τ : Perm (Σ i, β i)) (h : ∀ x y, τ.SameCycle x y ↔ x.1 = y.1) :
    ∃ c : ∀ i, {σ : Perm (β i) // σ.IsCycleOn Set.univ},
      Perm.sigmaCongrRight (fun i => (c i).1) = τ := by
  classical
  letI : ∀ i, Fintype (β i) := fun i => Fintype.ofFinite _
  have hex (i : ι) (x : β i) : ∃ y : β i, τ ⟨i, x⟩ = ⟨i, y⟩ := by
    have he : (τ ⟨i, x⟩).1 = i :=
      ((h ⟨i, x⟩ (τ ⟨i, x⟩)).mp ⟨1, by simp⟩).symm
    generalize τ ⟨i, x⟩ = t at he ⊢
    obtain ⟨j, y⟩ := t
    change j = i at he
    subst j
    exact ⟨y, rfl⟩
  choose f hf using hex
  have hinj (i : ι) : Function.Injective (f i) := by
    intro x y hxy
    have hh := τ.injective ((hf i x).trans ((congrArg (Sigma.mk i) hxy).trans (hf i y).symm))
    exact eq_of_heq (Sigma.mk.inj_iff.mp hh).2
  let g := fun i => Equiv.ofBijective (f i)
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj i, rfl⟩)
  have hg : Perm.sigmaCongrRight g = τ := by
    apply Equiv.ext
    rintro ⟨i, x⟩
    exact (hf i x).symm
  refine ⟨fun i => ⟨g i, (g i).bijOn (by simp), ?_⟩, hg⟩
  intro x _ y _
  obtain ⟨z, hz⟩ := (h ⟨i, x⟩ ⟨i, y⟩).mpr rfl
  rw [← hg, ← show Perm.sigmaCongrRight (g ^ z) = (Perm.sigmaCongrRight g) ^ z from
    by simpa using map_zpow (Perm.sigmaCongrRightHom β) g z] at hz
  change (⟨i, (g i ^ z) x⟩ : Σ i, β i) = ⟨i, y⟩ at hz
  exact ⟨z, eq_of_heq (Sigma.mk.inj_iff.mp hz).2⟩

private noncomputable def assemblyEquiv (S : Finset α) :
    (Σ π : Finpartition S, ∀ B : π.parts, SingleOrbitPerm B.1) ≃ Perm ↥S := by
  refine Equiv.ofBijective (fun t => assemble t.1 t.2) ⟨?_, ?_⟩
  · rintro ⟨π, c⟩ ⟨ρ, d⟩ (h : assemble π c = assemble ρ d)
    have hp : π = ρ := by rw [← orbitOn_assemble π c, h, orbitOn_assemble]
    subst ρ
    apply congrArg (Sigma.mk π)
    funext B
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have ha := congrArg (fun σ : Perm ↥S => σ (π.equivSigmaParts.symm ⟨B, x⟩)) h
    rw [assemble_apply, assemble_apply] at ha
    exact eq_of_heq (Sigma.mk.inj_iff.mp (π.equivSigmaParts.symm.injective ha)).2
  · intro σ
    let π := orbitOn σ
    let e := π.equivSigmaParts
    have h (x y : Σ B : π.parts, ↥B.val) :
        (e.permCongr σ).SameCycle x y ↔ x.1 = y.1 := by
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      rw [sameCycle_permCongr_iff, ← part_eq_iff_cycle]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    obtain ⟨c, hc⟩ := split_perm _ h
    refine ⟨⟨π, fun B => ⟨(c B).1, (c B).2, π.nonempty_of_mem_parts B.2⟩⟩, ?_⟩
    change e.symm.permCongr (Perm.sigmaCongrRight fun B => (c B).1) = σ
    rw [hc]
    apply Equiv.ext
    intro x
    simp [Equiv.permCongr_apply]

private noncomputable def permutationConnectedDecomposition
    (α : Type*) [DecidableEq α] : ConnectedDecomposition α where
  Object S := Perm ↥S
  ConnectedObject := SingleOrbitPerm
  fintypeConnectedObject := fun _ => Fintype.ofFinite _
  connectedObject_empty := ⟨fun σ => by simpa using σ.2.2⟩
  decompose S := (assemblyEquiv S).symm

/-- Exchange-weighted sum over permutations of a finite set of labels. -/
noncomputable def permutationSum {R : Type*} [CommSemiring R]
    (ζ : R) (K : α → α → R) (S : Finset α) : R :=
  ∑ σ : Perm ↥S, ζ ^ (transpositionGenerators ↥S).wordLength σ * ∏ i : S, K i (σ i)

/-- Total weight of the single-orbit permutations on a finite support set.
There is no cycle on empty support. -/
noncomputable def singleCycleContribution {R : Type*} [CommSemiring R]
    (ζ : R) (K : α → α → R) (S : Finset α) : R :=
  (permutationConnectedDecomposition α).connectedSum
    (fun {T} (σ : SingleOrbitPerm T) =>
      have _h : 1 ≤ T.card := Finset.one_le_card.mpr σ.2.2
      ζ ^ (T.card - 1) * ∏ i : T, K i (σ.1 i)) S

/-- There is no single cycle on the empty support. -/
@[simp] theorem singleCycleContribution_empty {R : Type*} [CommSemiring R]
    (ζ : R) (K : α → α → R) : singleCycleContribution ζ K ∅ = 0 := by
  exact (permutationConnectedDecomposition α).connectedSum_empty
    (fun {T} (σ : SingleOrbitPerm T) =>
      have _h : 1 ≤ T.card := Finset.one_le_card.mpr σ.2.2
      ζ ^ (T.card - 1) * ∏ i : T, K i (σ.1 i))

/-- On nonempty support the exchange weight factors from the
kernel-dependent contribution. -/
theorem singleCycleContribution_factor_exchangeWeight
    {R : Type*} [CommSemiring R] (ζ : R) (K : α → α → R) (S : Finset α)
    (_hS : 1 ≤ S.card) :
    singleCycleContribution ζ K S =
      ζ ^ (S.card - 1) * singleCycleContribution (1 : R) K S := by
  simp only [singleCycleContribution, ConnectedDecomposition.connectedSum, one_pow, one_mul,
    Finset.mul_sum]

/-- The arbitrary-ζ permutation sum is the moment of the single-cycle weights. -/
theorem permutationSum_eq_momentFromCumulant {R : Type*} [CommSemiring R]
    (ζ : R) (K : α → α → R) (S : Finset α) :
    permutationSum ζ K S =
      Finpartition.momentFromCumulant (singleCycleContribution ζ K) S := by
  classical
  refine @ConnectedDecomposition.sum_eq_momentFromCumulant _ _ _ _
    (permutationConnectedDecomposition α) S (inferInstance : Fintype (Perm ↥S))
    (fun (σ : Perm ↥S) => ζ ^ (transpositionGenerators ↥S).wordLength σ * ∏ i : S, K i (σ i))
    (fun {T} (σ : SingleOrbitPerm T) =>
      have _h : 1 ≤ T.card := Finset.one_le_card.mpr σ.2.2
      ζ ^ (T.card - 1) * ∏ i : T, K i (σ.1 i)) ?_
  intro σ
  change Perm ↥S at σ
  change ζ ^ (transpositionGenerators ↥S).wordLength σ * (∏ i : S, K i (σ i)) =
    ∏ B : ((assemblyEquiv S).symm σ).1.parts,
      (ζ ^ (B.val.card - 1) * ∏ i : ↥B.val, K i ((((assemblyEquiv S).symm σ).2 B).1 i))
  obtain ⟨⟨π, c⟩, rfl⟩ := (assemblyEquiv S).surjective σ
  rw [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
  change ζ ^ (transpositionGenerators ↥S).wordLength (assemble π c) *
    (∏ i : S, K i (assemble π c i)) = _
  apply congrArg₂ (· * ·)
  · have _hc := (orbitOn (assemble π c)).card_parts_le_card
    have _hp := π.card_parts_le_card
    have _hs : (∑ _ ∈ π.parts, 1 : ℕ) ≤ S.card := by simpa using _hp
    have _ht : (∑ _ ∈ π.parts, 1 : ℕ) ≤ ∑ B ∈ π.parts, B.card :=
      Finset.sum_le_sum fun B hB => Finset.one_le_card.mpr (π.nonempty_of_mem_parts hB)
    rw [length_orbitOn, orbitOn_assemble, Finset.prod_coe_sort π.parts
      (fun B : Finset α => ζ ^ (B.card - 1)), Finset.prod_pow_eq_pow_sum,
      Finset.sum_tsub_distrib π.parts (f := fun B => B.card) (g := fun _ => 1)
        (fun B hB => Finset.one_le_card.mpr (π.nonempty_of_mem_parts hB)), π.sum_card_parts]
    simp
  · rw [← Equiv.prod_comp π.equivSigmaParts.symm (fun i : ↥S => K i (assemble π c i)),
      Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro B _
    apply Finset.prod_congr rfl
    intro i _
    rw [assemble_apply]
    rfl

variable [Fintype α]

private noncomputable def univLabels (α : Type*) [Fintype α] :
    α ≃ ↥(univ : Finset α) :=
  (Equiv.subtypeUnivEquiv (fun x : α => mem_univ x)).symm

/-- Finiteness of full-cycle permutations used by the semantic connected endpoint. -/
noncomputable local instance fullCycleFintype :
    Fintype {σ : Equiv.Perm α // σ.IsCycleOn (Set.univ : Set α)} :=
  Fintype.ofFinite _

/-- On the full finite index type, the connected contribution is the direct sum over permutations
that are a single cycle on the whole type, with the universal connected-cycle weight. -/
theorem singleCycleContribution_univ_eq_sum_isCycleOn [Nonempty α]
    {R : Type*} [CommSemiring R] (ζ : R) (K : α → α → R) :
    singleCycleContribution ζ K univ =
      ∑ σ : {σ : Equiv.Perm α // σ.IsCycleOn (Set.univ : Set α)},
        ζ ^ ((univ : Finset α).card - 1) * ∏ i : α, K i (σ.1 i) := by
  classical
  let e := univLabels α
  let f : {σ : Perm α // σ.IsCycleOn Set.univ} ≃ SingleOrbitPerm (univ : Finset α) :=
    Equiv.subtypeEquiv e.permCongr fun σ => by
      rw [and_iff_left (Finset.univ_nonempty : (univ : Finset α).Nonempty)]
      exact cycleOn_congr e σ
  letI : Fintype (SingleOrbitPerm (univ : Finset α)) := Fintype.ofFinite _
  change (∑ d : SingleOrbitPerm (univ : Finset α),
    ζ ^ ((univ : Finset α).card - 1) * ∏ i : (univ : Finset α), K i (d.1 i)) = _
  symm
  refine Fintype.sum_equiv f _ _ ?_
  intro σ
  apply congrArg (ζ ^ ((univ : Finset α).card - 1) * ·)
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  change K i (σ.1 i) = K i ((e.permCongr σ.1) (e i))
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

/-- On a finite domain the support-indexed sum recovers the ordinary permutation sum. -/
theorem permutationSum_univ_eq_sum_perm {R : Type*} [CommSemiring R]
    (ζ : R) (K : α → α → R) :
    permutationSum ζ K univ =
      ∑ σ : Equiv.Perm α, ζ ^ (transpositionGenerators α).wordLength σ * ∏ i : α, K i (σ i) := by
  classical
  let e := univLabels α
  symm
  unfold permutationSum
  refine Fintype.sum_equiv e.permCongr _ _ ?_
  intro σ
  have hp : orbitOn (e.permCongr σ) = orbitFinpartition σ := by
    refine Finpartition.eq_of_part_eq_on _ _ fun x _ => ?_
    ext y
    rw [Finpartition.mem_part_iff_part_eq_part _ (mem_univ y) (mem_univ x),
      Finpartition.mem_part_iff_part_eq_part _ (mem_univ y) (mem_univ x)]
    change (orbitOn (e.permCongr σ)).part (e y).val =
      (orbitOn (e.permCongr σ)).part (e x).val ↔ _
    rw [part_eq_iff_cycle, sameCycle_permCongr_iff,
      ← (orbitFinpartition σ).mem_part_iff_part_eq_part (mem_univ y) (mem_univ x),
      mem_part_orbitFinpartition_iff]
    exact ⟨SameCycle.symm, SameCycle.symm⟩
  have _ho := (orbitOn (e.permCongr σ)).card_parts_le_card
  have _hu := (orbitFinpartition σ).card_parts_le_card
  have _hc := _hu
  rw [Finset.card_univ] at _hc
  rw [length_orbitOn, hp, Finset.card_univ, transposition_wordLength_eq_card_sub_card_orbitFinpartition]
  apply congrArg (_ * ·)
  refine Fintype.prod_equiv e _ _ ?_
  intro i
  change K i (σ i) = K i ((e.permCongr σ) (e i))
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

end Combinatorics
