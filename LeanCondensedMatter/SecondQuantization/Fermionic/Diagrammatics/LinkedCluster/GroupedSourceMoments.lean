import LeanCondensedMatter.Math.Combinatorics.Cumulant.Product
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.PartitionRefinement
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.SourceCumulants

set_option linter.style.header false

/-!
# Grouped cumulants of normalized fermionic source moments

Even separated source groups have trivial Koszul signs on their coarsenings.
An elementary refinement still carries its own physical signed diagram
weight. Grouping the sources therefore gives ordinary cumulants of the
vacuum-normalized subset moments, with partitions selected by joint
connectedness. This does not replace the signed cumulant of individual fields.
-/

namespace SecondQuantization.Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r E : ℕ}

private theorem exteriorOrderWeight_eq_sourceSign {S : Finset (Fin (2 * E))}
    (π : Finpartition S) :
    (-1 : PowerSeries ℂ) ^
        π.shuffleOfIncreasingOrder.orderedBlockInversionCount (Fintype.equivFin π.parts) =
      PowerSeries.C (externalPartitionSourceSign π) := by
  unfold externalPartitionSourceSign externalPartitionOrderSign
  simp [Statistics.zetaInt_fermion]

private theorem exteriorWeight_eq_sourceWeight {S : Finset (Fin (2 * E))}
    (π : Finpartition S) (κ : Finset (Fin (2 * E)) → PowerSeries ℂ) :
    π.exteriorWeight κ =
      PowerSeries.C (externalPartitionSourceSign π) * Finpartition.partitionProduct κ π := by
  rw [Finpartition.exteriorWeight, exteriorOrderWeight_eq_sourceSign]

/-- The actual signed, vacuum-free elementary weights below a coarse partition
factor into a product of normalized moments on its blocks when the outer
shuffle sign is one. The internal elementary weights keep their signs. -/
theorem sum_signedConnectedRefinements_eq_partitionProduct_moments
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (σ : Finpartition S)
    (hsign : externalPartitionSourceSign σ = 1)
    (hβ : ∀ B ∈ σ.parts, 4 ≤ B.card ∧ Even B.card → 0 ≤ β) :
    (∑ π ∈ Finset.Iic σ, PowerSeries.C (externalPartitionSourceSign π) *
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
  have hwrap : (∑ π ∈ Finset.Iic σ, PowerSeries.C (externalPartitionSourceSign π) *
      Finpartition.partitionProduct κ π) = ∑ π ∈ Finset.Iic σ, π.exteriorWeight κ :=
    Finset.sum_congr rfl fun π _ => (exteriorWeight_eq_sourceWeight π κ).symm
  change (∑ π ∈ Finset.Iic σ, PowerSeries.C (externalPartitionSourceSign π) *
      Finpartition.partitionProduct κ π) = _
  rw [hwrap, hprod]
  calc
    _ = ∏ B : σ.parts, externalSubsetMomentSeries ε β g labels times B.val := by
      apply Fintype.prod_congr
      intro B
      rw [externalSubsetMomentSeries_eq_signedConnected (E := E) ε β g labels times B.val
        (hβ B.val B.property), externalSubsetSignedConnectedMomentSeries, Finpartition.weightedPartitionSum]
      exact Finset.sum_congr rfl fun π _ => exteriorWeight_eq_sourceWeight π κ
    _ = _ := Finset.prod_coe_sort σ.parts (externalSubsetMomentSeries ε β g labels times)

open Classical in
/-- For two observable blocks, subtracting the disconnected block moments
keeps exactly the elementary partitions connected over the grouping. -/
theorem externalSubsetMomentSeries_sub_partitionProduct_eq_sum_connectedOver
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) {A B : Finset (Fin (2 * E))}
    (hparts : ρ.parts = {A, B}) (hρ : ρ ≠ ⊤)
    (hsign : externalPartitionSourceSign ρ = 1) (hβ : 0 ≤ β) :
    externalSubsetMomentSeries ε β g labels times S -
      Finpartition.partitionProduct (externalSubsetMomentSeries ε β g labels times) ρ =
      ∑ π : Finpartition S, if π.IsConnectedOver ρ then
        PowerSeries.C (externalPartitionSourceSign π) *
          Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g labels times) π
        else 0 := by
  classical
  let F (π : Finpartition S) := PowerSeries.C (externalPartitionSourceSign π) *
    Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g labels times) π
  have hfull : externalSubsetMomentSeries ε β g labels times S = ∑ π, F π := by
    rw [externalSubsetMomentSeries_eq_signedConnected (E := E) ε β g labels times S (fun _ => hβ),
      externalSubsetSignedConnectedMomentSeries, Finpartition.weightedPartitionSum]
  have hbelow : (∑ π ∈ Finset.Iic ρ, F π) =
      Finpartition.partitionProduct (externalSubsetMomentSeries ε β g labels times) ρ :=
    sum_signedConnectedRefinements_eq_partitionProduct_moments ε β g labels times ρ hsign
      (fun _ _ _ => hβ)
  have hfilter : (Finset.univ.filter (fun π : Finpartition S => π ≤ ρ)) = Finset.Iic ρ := by
    ext π
    simp
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun π : Finpartition S => π ≤ ρ) F
  rw [hfilter, hbelow] at h
  simp only [Finpartition.isConnectedOver_iff_not_le_of_parts_pair _ hparts hρ]
  rw [← Finset.sum_filter, hfull, ← h]
  abel

open Classical in
/-- A grouped cumulant of the physical vacuum-normalized source-subset moments.
The grouping consists of separated blocks of even size, in the fixed order of
the elementary source slots. The ordinary cumulant retains exactly those signed
elementary partitions which connect all groups after grouping. For interpretation
as time-local operator products, the source times within each group must be
chosen equal; the formula itself is for the subset moments. -/
theorem groupedSourceCumulant_eq_sum_connectedOver
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) (hS : S ≠ ∅)
    (heven : ∀ A : ρ.parts, Even A.1.card)
    (hsep : ∀ A B : ρ.parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨ (∀ x ∈ A.1, ∀ y ∈ B.1, y < x))
    (hβ : 4 ≤ S.card → 0 ≤ β) :
    Finpartition.cumulantFromMoment
      (fun C => externalSubsetMomentSeries ε β g labels times (C.sup id)) ρ.parts =
      ∑ π : Finpartition S, if π.IsConnectedOver ρ then
        PowerSeries.C (externalPartitionSourceSign π) *
          Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g labels times) π
        else 0 := by
  apply Finpartition.cumulantFromMoment_eq_sum_connectedOver ρ hS
  intro q
  let σ := (ρ.coarseningsOrderIsoBlockPartitions.symm q).val
  have hs : externalPartitionSourceSign σ = 1 :=
    externalPartitionSourceSign_eq_one_of_le_of_separated ρ σ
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
    (labels : ι → Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) (w : ι → ℂ) : PowerSeries ℂ :=
  ∑ p, PowerSeries.C (w p) * Finpartition.cumulantFromMoment
    (fun C => externalSubsetMomentSeries ε β g (labels p) times (C.sup id)) ρ.parts

open Classical in
theorem weightedGroupedSourceCumulantSeries_eq_sum_connectedOver {ι : Type*} [Fintype ι]
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : ι → Fin (2 * E) → FieldLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} (ρ : Finpartition S) (w : ι → ℂ) (hS : S ≠ ∅)
    (heven : ∀ A : ρ.parts, Even A.1.card)
    (hsep : ∀ A B : ρ.parts, A ≠ B →
      (∀ x ∈ A.1, ∀ y ∈ B.1, x < y) ∨ (∀ x ∈ A.1, ∀ y ∈ B.1, y < x))
    (hβ : 4 ≤ S.card → 0 ≤ β) :
    weightedGroupedSourceCumulantSeries ε β g labels times ρ w =
      ∑ p, PowerSeries.C (w p) * (∑ π : Finpartition S, if π.IsConnectedOver ρ then
        PowerSeries.C (externalPartitionSourceSign π) *
          Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g (labels p) times) π
        else 0) := by
  unfold weightedGroupedSourceCumulantSeries
  exact Finset.sum_congr rfl fun p _ => congrArg (PowerSeries.C (w p) * ·)
    (groupedSourceCumulant_eq_sum_connectedOver ε β g (labels p) times ρ hS heven hsep hβ)

end SecondQuantization.Fermionic
