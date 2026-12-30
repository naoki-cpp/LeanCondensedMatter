import LeanCondensedMatter.Math.Combinatorics.Cumulant.Product
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GroupedGraph
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.PartitionRefinement
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants

set_option linter.style.header false

/-!
# Grouped cumulants of normalized fermionic source moments

Even separated source groups have trivial Koszul signs on their coarsenings.
An elementary refinement still carries its own physical signed diagram
weight. Grouping the sources therefore gives ordinary cumulants of the
vacuum-normalized subset moments, with partitions selected by joint
connectedness. This does not replace the signed cumulant of individual operators.
-/

namespace SecondQuantization.Fermionic

open Common
open scoped Finpartition

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r E : ℕ}

private theorem exteriorOrderWeight_eq_sourceSign {S : Finset (Fin (2 * E))}
    (π : Finpartition S) :
    (-1 : PowerSeries ℂ) ^
        π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin π.parts) =
      PowerSeries.C (Finpartition.koszulSign ℂ π) := by
  simp [Finpartition.koszulSign]

private theorem exteriorWeight_eq_sourceWeight {S : Finset (Fin (2 * E))}
    (π : Finpartition S) (κ : Finset (Fin (2 * E)) → PowerSeries ℂ) :
    π.exteriorWeight κ =
      PowerSeries.C (Finpartition.koszulSign ℂ π) * Finpartition.partitionProduct κ π := by
  rw [Finpartition.exteriorWeight, exteriorOrderWeight_eq_sourceSign]

/-- The actual signed, vacuum-free elementary weights below a coarse partition
factor into a product of normalized moments on its blocks when the outer
shuffle sign is one. The internal elementary weights keep their signs. -/
theorem sum_signedConnectedRefinements_eq_partitionProduct_moments
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (σ : Finpartition S)
    (hsign : Finpartition.koszulSign ℂ σ = 1)
    (hβ : ∀ B ∈ σ.parts, 4 ≤ B.card ∧ Even B.card → 0 ≤ β) :
    (∑ π ∈ Finset.Iic σ, PowerSeries.C (Finpartition.koszulSign ℂ π) *
      Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g labels times) π) =
      Finpartition.partitionProduct (externalSubsetMomentSeries ε β g labels times) σ := by
  classical
  let κ := externalSubsetConnectedDiagramSeries ε β g labels times
  let b := Pi.basisFun (PowerSeries ℂ) (Fin (2 * E))
  have hodd (T : Finset (Fin (2 * E))) (h : ¬ Even T.card) : κ T = 0 :=
    (externalSubsetSeries_eq_zero_of_odd (E := E) ε β g labels times T h).2
  have houter : (-1 : PowerSeries ℂ) ^
        σ.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin σ.parts) = 1 := by
    rw [exteriorOrderWeight_eq_sourceSign, hsign, map_one]
  have hprod : (∑ π ∈ Finset.Iic σ, π.exteriorWeight κ) =
      ∏ B : σ.parts, ∑ π : Finpartition B.val, π.exteriorWeight κ := by
    apply Finpartition.sum_Iic_eq_prod_sum_of_bind σ (fun π => π.exteriorWeight κ)
      (fun _ π => π.exteriorWeight κ)
    intro Q
    rw [Finpartition.exteriorWeight_bind b σ (fun B h => Q ⟨B, h⟩) κ hodd, houter, one_mul, ← Finset.univ_eq_attach]
  have hwrap : (∑ π ∈ Finset.Iic σ, PowerSeries.C (Finpartition.koszulSign ℂ π) *
      Finpartition.partitionProduct κ π) = ∑ π ∈ Finset.Iic σ, π.exteriorWeight κ :=
    Finset.sum_congr rfl fun π _ => (exteriorWeight_eq_sourceWeight π κ).symm
  change (∑ π ∈ Finset.Iic σ, PowerSeries.C (Finpartition.koszulSign ℂ π) *
      Finpartition.partitionProduct κ π) = _
  rw [hwrap, hprod]
  calc
    _ = ∏ B : σ.parts, externalSubsetMomentSeries ε β g labels times B.val := by
      apply Fintype.prod_congr
      intro B
      rw [externalSubsetMomentSeries_eq_signedConnected (E := E) ε β g labels times B.val
        (hβ B.val B.property), Finpartition.weightedPartitionSum]
      exact Finset.sum_congr rfl fun π _ => exteriorWeight_eq_sourceWeight π κ
    _ = _ := Finset.prod_coe_sort σ.parts (externalSubsetMomentSeries ε β g labels times)

open Classical in
/-- A grouped cumulant of the physical vacuum-normalized source-subset moments.
The grouping consists of separated blocks of even size, in the fixed order of
the elementary source slots. The ordinary cumulant retains exactly those signed
elementary partitions which connect all groups after grouping. For interpretation
as time-local operator products, the source times within each group must be
chosen equal; the formula itself is for the subset moments. -/
theorem groupedSourceCumulant_eq_sum_connectedOver
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) (hS : S ≠ ∅)
    (heven : ∀ A : ρ.parts, Even A.1.card)
    (hsep : ∀ A B : ρ.parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨ (∀ x ∈ A.1, ∀ y ∈ B.1, y < x))
    (hβ : 4 ≤ S.card → 0 ≤ β) :
    Finpartition.cumulantFromMoment
      (fun C => externalSubsetMomentSeries ε β g labels times (C.sup id)) ρ.parts =
      ∑ π : Finpartition S, if π ⊔ ρ = ⊤ then
        PowerSeries.C (Finpartition.koszulSign ℂ π) *
          Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g labels times) π
        else 0 := by
  apply Finpartition.cumulantFromMoment_eq_sum_connectedOver ρ hS
  intro q
  let σ := (ρ.coarseningsOrderIsoBlockPartitions.symm q).val
  have hs : Finpartition.koszulSign ℂ σ = 1 :=
    Finpartition.koszulSign_eq_one_of_le_of_separated ℂ ρ σ
      (ρ.coarseningsOrderIsoBlockPartitions.symm q).property heven hsep
  have hloc (B : Finset (Fin (2 * E))) (hB : B ∈ σ.parts)
      (hb : 4 ≤ B.card ∧ Even B.card) : 0 ≤ β :=
    hβ (hb.1.trans (Finset.card_le_card (σ.le hB)))
  rw [sum_signedConnectedRefinements_eq_partitionProduct_moments ε β g labels times σ hs hloc]
  exact ρ.prod_parts_coarseningsOrderIsoBlockPartitions_symm q
    (externalSubsetMomentSeries ε β g labels times)

/-- Finite linear combination of cumulants of grouped normalized source moments.
The index can enumerate any family of elementary source labels. The grouping
and time slots do not depend on that index. -/
noncomputable def weightedGroupedSourceCumulantSeries {ι : Type*} [Fintype ι]
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : ι → Fin (2 * E) → LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) (w : ι → ℂ) : PowerSeries ℂ :=
  ∑ p, PowerSeries.C (w p) * Finpartition.cumulantFromMoment
    (fun C => externalSubsetMomentSeries ε β g (labels p) times (C.sup id)) ρ.parts

open Classical in
theorem weightedGroupedSourceCumulantSeries_eq_sum_connectedOver {ι : Type*} [Fintype ι]
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : ι → Fin (2 * E) → LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) (w : ι → ℂ) (hS : S ≠ ∅)
    (heven : ∀ A : ρ.parts, Even A.1.card)
    (hsep : ∀ A B : ρ.parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨ (∀ x ∈ A.1, ∀ y ∈ B.1, y < x))
    (hβ : 4 ≤ S.card → 0 ≤ β) :
    weightedGroupedSourceCumulantSeries ε β g labels times ρ w =
      ∑ p, PowerSeries.C (w p) * (∑ π : Finpartition S, if π ⊔ ρ = ⊤ then
        PowerSeries.C (Finpartition.koszulSign ℂ π) *
          Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g (labels p) times) π
        else 0) := by
  unfold weightedGroupedSourceCumulantSeries
  exact Finset.sum_congr rfl fun p _ => congrArg (PowerSeries.C (w p) * ·)
    (groupedSourceCumulant_eq_sum_connectedOver ε β g (labels p) times ρ hS heven hsep hβ)

open Combinatorics

open Classical in
/-- At each finite interaction order, a grouped cumulant is the sum of the
actual vacuum-free amplitudes whose full vertex graph becomes preconnected
when only the source slots are identified. Neither grouping nor discarding
disconnected terms changes the orientation or signs in the amplitude. -/
theorem coeff_groupedSourceCumulant_eq_sum_preconnected
    {B : Type*} (group : Fin (2 * E) → B) (hs : Function.Surjective group)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    (hE : 0 < E) (n : ℕ)
    (heven : ∀ A : (Finpartition.fibers group).parts, Even A.1.card)
    (hsep : ∀ A B : (Finpartition.fibers group).parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨ (∀ x ∈ A.1, ∀ y ∈ B.1, y < x)) :
    PowerSeries.coeff n (Finpartition.cumulantFromMoment
      (fun C => externalSubsetMomentSeries ε β g labels times (C.sup id))
      (Finpartition.fibers group).parts) =
      ∑ d : VacuumFreeFixedWickDiagram Mode r E n labels,
        if (d.1.1.vertexGraph.map (Sum.map group id)).Preconnected then
          d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  let : Nonempty (Fin (2 * E)) := ⟨⟨0, by omega⟩⟩
  let ρ := Finpartition.fibers group
  let κ := externalSubsetConnectedDiagramSeries ε β g labels times
  let X := VacuumFreeFixedWickDiagram Mode r E n labels
  let πd (d : X) := d.1.1.vertexGraph.componentPartitionAlong Sum.inl
  let w (d : X) := d.1.1.dysonAmplitude ε β g times
  have hf (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
      PowerSeries.coeff n (PowerSeries.C (Finpartition.koszulSign ℂ π) *
          Finpartition.partitionProduct κ π) =
        ∑ d : X, if πd d = π then w d else 0 := by
    rw [PowerSeries.coeff_C_mul, Finpartition.partitionProduct, ← Finset.prod_coe_sort π.parts]
    by_cases h : ∀ A : π.parts, Even A.1.card
    · rw [sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries π h ε β hβ g labels times]
      congr 2
      apply Fintype.prod_congr
      intro A
      simp [κ, externalSubsetConnectedDiagramSeries, π.ne_empty A.2, h A]
    · obtain ⟨A, hA⟩ := not_forall.mp h
      rw [fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock π A hA ε β g labels times,
        Finset.prod_eq_zero (Finset.mem_univ A)
          ((externalSubsetSeries_eq_zero_of_odd ε β g labels times A.1 hA).2), map_zero, mul_zero]
  rw [groupedSourceCumulant_eq_sum_connectedOver ε β g labels times ρ
    Finset.univ_nonempty.ne_empty heven hsep (fun _ => hβ), map_sum]
  calc
    _ = ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * E))),
        ∑ d : X, if πd d = π then (if π ⊔ ρ = ⊤ then w d else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro π _
      split_ifs with h
      · simpa only [ite_eq_left h] using hf π
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hc := d.1.1.vertexGraph.map_inl_preconnected_iff_connectedOver group hs d.2
      by_cases h : πd d ⊔ ρ = ⊤
      · rw [ite_eq_left h, ite_eq_left (hc.mpr h)]
      · rw [ite_eq_right h, ite_eq_right (mt hc.mp h)]

open Classical in
/-- The ordinary cumulant of the physical, vacuum-normalized source moments
at arbitrary chemical potential. The external insertion factor multiplies the
signed connected sum; even source words need not be particle-number neutral.
For time-local words take the slot times constant on each source fiber. -/
theorem coeff_grandCanonicalGroupedSourceCumulant_eq_sum_preconnected
    {B : Type*} (group : Fin (2 * E) → B) (hs : Function.Surjective group)
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    (hE : 0 < E) (n : ℕ)
    (heven : ∀ A : (Finpartition.fibers group).parts, Even A.1.card)
    (hsep : ∀ A B : (Finpartition.fibers group).parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨ (∀ x ∈ A.1, ∀ y ∈ B.1, y < x)) :
    PowerSeries.coeff n (Finpartition.cumulantFromMoment
      (fun C => grandCanonicalExternalSubsetMomentSeries ε β μ g labels times (C.sup id))
      (Finpartition.fibers group).parts) =
      Common.insertionChemicalPotentialFactor μ labels times *
        ∑ d : VacuumFreeFixedWickDiagram Mode r E n labels,
          if (d.1.1.vertexGraph.map (Sum.map group id)).Preconnected then
            d.1.1.dysonAmplitude (fun k => ε k - μ) β g times else 0 := by
  unfold grandCanonicalExternalSubsetMomentSeries Common.insertionChemicalPotentialFactor
  rw [Finpartition.cumulantFromMoment_grouped_mul_elementWeights, ← map_prod, PowerSeries.coeff_C_mul,
    coeff_groupedSourceCumulant_eq_sum_preconnected group hs _ β hβ g labels times hE n heven hsep]

private theorem vacuumFreeSourceDysonSeries_no_slots {m : ℕ} (hm : m = 0)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * m) → LadderLabel Mode) (times : Fin (2 * m) → ℝ) :
    vacuumFreeSourceDysonSeries ε β g labels times = 1 := by
  classical
  subst m
  rw [vacuumFreeSourceDysonSeries_eq_sum_evenPartitionConnectedSeries ε β hβ]
  let : IsEmpty (Fin (2 * 0)) := inferInstanceAs (IsEmpty (Fin 0))
  let S : Finset (Fin (2 * 0)) := Finset.univ
  have hs : S = ∅ := Finset.univ_eq_empty
  let : Unique (Finpartition S) :=
    hs ▸ inferInstanceAs (Unique (Finpartition (⊥ : Finset (Fin (2 * 0)))))
  change (∑ π : Finpartition S, _) = _
  rw [Fintype.sum_unique]
  have hparts : (default : Finpartition S).parts = ∅ := Finpartition.parts_eq_empty_iff.mpr hs
  let : IsEmpty ↥(default : Finpartition S).parts := ⟨fun b => by simpa [hparts] using b.2⟩
  have heven : ∀ B : (default : Finpartition S).parts, Even B.val.card :=
    fun B => isEmptyElim B
  rw [dite_eq_left heven, Fintype.prod_empty, mul_one]
  simp [show (default : Finpartition S) = ⊤ from Subsingleton.elim _ _,
    Finpartition.koszulSign_top ℂ S]

/-- Enumerating selected slots and then extracting one word gives exactly its
original ordered list of slots, or the empty word at an unselected source. -/
private theorem map_selectedFiber {m k d : ℕ} (owner : Fin m → Fin k)
    (A : Finset (Fin k))
    (e : Fin d ≃o ↥(Finset.univ.filter fun i => owner i ∈ A)) (v : Fin k) :
    (((List.finRange d).filter fun i => owner (e i).1 = v).map fun i => (e i).1) =
      if v ∈ A then (List.finRange m).filter (fun i => owner i = v) else [] := by
  classical
  let L := ((List.finRange d).filter fun i => owner (e i).1 = v).map fun i => (e i).1
  have hs : L.Pairwise (· < ·) := List.pairwise_map.mpr
    (((List.pairwise_lt_finRange d).filter _).imp fun h => e.strictMono h)
  by_cases hv : v ∈ A
  · rw [ite_eq_left hv]
    have ht := (List.pairwise_lt_finRange m).filter (fun i => decide (owner i = v))
    apply List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => (lt_asymm hab hba).elim) hs ht
    apply (List.perm_ext_iff_of_nodup (hs.imp fun h => ne_of_lt h)
      (ht.imp fun h => ne_of_lt h)).mpr
    intro j
    simp only [L, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · intro hj
      let s : ↥(Finset.univ.filter fun i => owner i ∈ A) := ⟨j, by simp [hj, hv]⟩
      exact ⟨e.symm s, by simpa [s] using hj, by simp [s]⟩
  · rw [ite_eq_right hv]
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hj
    have ha : owner (e i).1 ∈ A := (Finset.mem_filter.mp (e i).2).2
    have he : owner (e i).1 = v := of_decide_eq_true (List.mem_filter.mp hi).2
    exact hv (he ▸ ha)

private theorem selectedFiber_even {m k d : ℕ} (owner : Fin m → Fin k)
    (A : Finset (Fin k)) (e : Fin d ≃o ↥(Finset.univ.filter fun i => owner i ∈ A))
    (h : ∀ v, 2 ∣ Fintype.card {i // owner i = v}) (v : Fin k) :
    2 ∣ Fintype.card {i // owner (e i).1 = v} := by
  classical
  by_cases hv : v ∈ A
  · let e' := (e.toEquiv.subtypeEquivOfSubtype (p := fun j => owner j.1 = v)).trans
      (Equiv.subtypeSubtypeEquivSubtype
        (p := fun i => i ∈ Finset.univ.filter (fun j => owner j ∈ A))
        (q := fun i => owner i = v) (fun {_} he => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, he.symm ▸ hv⟩))
    exact (Fintype.card_congr e').symm ▸ h v
  · let : IsEmpty {i // owner (e i).1 = v} :=
      ⟨fun i => hv (i.2 ▸ (Finset.mem_filter.mp (e i.1).2).2)⟩
    simp

private theorem selectedMoment_mul_partition
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S *
        PowerSeries.normalizeByConstantCoeff
          (constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy (fun k => ε k - μ)) β
            (ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg g)) =
      sourceVertexDysonSeries ε β μ g
        (Finset.restrictEvenOrder labels S heven)
        (Finset.restrictEvenOrder times S heven) := by
  classical
  rcases eq_or_ne S ∅ with rfl | hn
  · rw [sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries ε β μ hβ]
    let : IsEmpty (Fin (2 * (∅ : Finset (Fin (2 * E))).halfCard heven)) :=
      inferInstanceAs (IsEmpty (Fin 0))
    let x := Finset.restrictEvenOrder labels ∅ heven
    let u := Finset.restrictEvenOrder times ∅ heven
    have hzero : (∅ : Finset (Fin (2 * E))).halfCard heven = 0 := by
      rw [Finset.halfCard, Nat.divExact_eq_div, Finset.card_empty, Nat.zero_div]
    rw [vacuumFreeSourceDysonSeries_no_slots hzero
      (fun k => ε k - μ) β hβ g x u]
    have hf : Common.insertionChemicalPotentialFactor μ x u = 1 := by
      unfold Common.insertionChemicalPotentialFactor
      apply Finset.prod_of_isEmpty
    rw [hf]
    simp [grandCanonicalExternalSubsetMomentSeries, externalSubsetMomentSeries]
  · exact grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries
      ε β μ hβ g labels times S hn heven

/-- Multiply the vacuum-normalized moment of selected even source words by
the normalized vacuum partition series. Each coefficient of this product is
the integrated physical operator product on the original slots, not compact
labels. An omitted source contributes the unit, even at a source/interaction tie. -/
theorem coeff_selectedEvenSourceMoment_mul_partition {k : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → LadderLabel Mode)
    (owner : Fin (2 * E) → Fin k) (hmono : Monotone owner)
    (heven : ∀ v, 2 ∣ Fintype.card {i // owner i = v})
    (time : Fin k → ℝ) (A : Finset (Fin k))
    (n : ℕ) :
    PowerSeries.coeff n
      (grandCanonicalExternalSubsetMomentSeries ε β μ g labels (time ∘ owner)
        (Finset.univ.filter fun i => owner i ∈ A) *
        PowerSeries.normalizeByConstantCoeff
          (constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy (fun i => ε i - μ)) β
            (ladderInteractionOn Finset.univ create annihilate NumberConservingVertexLabel.localLeg g))) =
      intervalIntegral.orderedSimplexIntegral n β fun σ =>
        (-1 : ℂ) ^ n * ∑ q : Fin n → NumberConservingVertexLabel Mode r,
          (∏ i, g (q i)) * finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
            (((stableEventOrder time σ).map fun e =>
              match e with
              | .inl a => if a ∈ A then
                  ((sourceEventBlock owner (.inl a)).map
                    (vertexEventOperator ε labels (time ∘ owner) q σ)).prod else 1
              | .inr v => vertexEventOperator ε labels (time ∘ owner) q σ (.inr v)).prod) := by
  classical
  let S := Finset.univ.filter fun i => owner i ∈ A
  have hS : Even S.card := by
    apply even_iff_two_dvd.mpr
    rw [show S = Finset.univ.filter (fun i => owner i ∈ A) from rfl,
      ← Finset.sum_card_fiberwise_eq_card_filter Finset.univ A owner]
    exact Finset.dvd_sum (fun v _ => by rw [← Fintype.card_subtype]; exact heven v)
  rw [selectedMoment_mul_partition ε β μ hβ g labels (time ∘ owner) S hS,
    sourceVertexDysonSeries, PowerSeries.coeff_mk]
  let e := S.evenOrderIso hS
  let f := fun i => (e i).1
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro σ
  dsimp only [sourceVertexDysonIntegrand]
  apply congrArg ((-1 : ℂ) ^ n * ·)
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg ((∏ i, g (q i)) * ·)
  apply congrArg (finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β)
  change sourceVertexProduct ε (labels ∘ f) (time ∘ (owner ∘ f)) q σ = _
  rw [sourceVertexProduct_eq_evenBlockProduct ε (labels ∘ f) (owner ∘ f)
    (hmono.comp (fun _ _ h => e.monotone h)) (selectedFiber_even owner A e heven)]
  apply congrArg List.prod
  apply List.map_congr_left
  rintro (a | v) _
  · have he := map_selectedFiber owner A e a
    have hh := congrArg (List.map (fun i => evolvedLadderOperator ε ⟨time (owner i), labels i⟩)) he
    simp only [sourceEventBlock, List.map_map, Function.comp_def, vertexEventOperator]
    change ((((List.finRange _).filter (fun i => decide (owner (f i) = a))).map
      (fun i => evolvedLadderOperator ε ⟨time (owner (f i)), labels (f i)⟩)).prod) = _
    by_cases ha : a ∈ A <;>
      simpa [ha, List.map_map, Function.comp_def, f, e] using congrArg List.prod hh
  · simp [sourceEventBlock, vertexEventOperator]

end SecondQuantization.Fermionic
