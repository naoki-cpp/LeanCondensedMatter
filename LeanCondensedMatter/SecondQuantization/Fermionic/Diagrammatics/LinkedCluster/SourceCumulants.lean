import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.SetPartition.Reindexing
import LeanCondensedMatter.Math.Combinatorics.SetPartition.WeightedSum
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Series
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.VertexCoefficients
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.ComponentSign
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.PartitionFactorization
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.LinkedCluster.VacuumCancellation
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion

set_option linter.style.header false

/-!
# Fermionic external-subset moments and source cumulants

Vacuum-normalized subset moments, signed connected partition sums, source cumulants, and their grand-canonical counterparts.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open scoped BigOperators

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {r E : ℕ}

/-- Physical, vacuum-normalized moment assigned to an external subset.
The odd-subset branch is set to zero by the fermion-parity convention; the
empty normalized moment is one. -/
noncomputable def externalSubsetMomentSeries
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ := by
  classical
  if hEmpty : S = ∅ then exact 1
  else if heven : Even S.card then
    exact vacuumFreeSourceDysonSeries ε β g
      (Finset.restrictEvenOrder labels S heven)
      (Finset.restrictEvenOrder times S heven)
  else exact 0

/-- A connected-diagram contribution for each external subset. Odd and empty
subsets contribute zero. This is defined from the actual integrated diagrams,
not by a formal inversion of the moment function. -/
noncomputable def externalSubsetConnectedDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ := by
  classical
  if hEmpty : S = ∅ then exact 0
  else if heven : Even S.card then
    exact connectedSourceDysonSeries ε β g
      (Finset.restrictEvenOrder labels S heven)
      (Finset.restrictEvenOrder times S heven)
  else exact 0

/-- A nonempty even external subset can be evaluated using any increasing
enumeration of its slots. This is reindexing of operators and times, not
permutation invariance of Dyson integrals. -/
theorem externalSubsetSeries_eq_of_enumeration
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    {S : Finset (Fin (2 * E))} {K : ℕ} (hc : S.card = 2 * K) (hK : 0 < K)
    (f : Fin (2 * K) → Fin (2 * E)) (hf : StrictMono f)
    (hm : ∀ i, f i ∈ S) :
    externalSubsetMomentSeries ε β g labels times S =
      vacuumFreeSourceDysonSeries ε β g (labels ∘ f) (times ∘ f) ∧
    externalSubsetConnectedDiagramSeries ε β g labels times S =
      connectedSourceDysonSeries ε β g (labels ∘ f) (times ∘ f) := by
  classical
  have hS : S ≠ ∅ := by
    intro h
    have hz : S.card = 0 := by simp [h]
    omega
  have he : Even S.card := ⟨K, by omega⟩
  have hk : S.halfCard he = K :=
    Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((Nat.two_mul_div_two_of_even he).trans hc)
  subst K
  have hf' : f = fun i => (S.evenOrderIso he i).1 :=
    Finset.orderEmbOfFin_unique hc hm hf
  rw [hf']
  constructor <;> simp only [externalSubsetMomentSeries, externalSubsetConnectedDiagramSeries,
    dite_eq_right hS, dite_eq_left he] <;> rfl

/-- A two-element subset has only a single externally supported component. -/
theorem externalSubsetMomentSeries_pair
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode) (times : Fin (2 * E) → ℝ)
    (a b : Fin (2 * E)) (hab : a < b) :
    externalSubsetMomentSeries (E := E) ε β g labels times {a, b} =
      connectedSourceDysonSeries (K := 1) ε β g
        (fun e => labels (if e = 0 then a else b))
        (fun e => times (if e = 0 then a else b)) := by
  rw [← vacuumFreeSourceDysonSeries_eq_connected_two]
  refine (externalSubsetSeries_eq_of_enumeration (E := E)
    ε β g labels times (S := {a, b}) (K := 1) (by simp [hab.ne]) Nat.zero_lt_one
    (fun e => if e = 0 then a else b) ?_ ?_).1
  · intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  · intro e
    by_cases h : e = 0 <;> simp [h]

/-- Odd external subsets carry neither a normalized moment nor a connected
Wick-diagram contribution. -/
theorem externalSubsetSeries_eq_zero_of_odd
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hodd : ¬ Even S.card) :
    externalSubsetMomentSeries ε β g labels times S = 0 ∧
      externalSubsetConnectedDiagramSeries ε β g labels times S = 0 := by
  have hne : S ≠ ∅ := fun h => hodd (by simpa [h])
  simp [externalSubsetMomentSeries, externalSubsetConnectedDiagramSeries, hne, hodd]

open Classical in
/-- At fixed external partition, the signed product of connected series counts exactly the
vacuum-free diagrams inducing that partition. Odd blocks contribute zero on both sides. -/
theorem coeff_signedPartitionProduct_eq_sum_fixedExternalPartitionDysonFiber {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E)))) :
    PowerSeries.coeff n (PowerSeries.C (Finpartition.koszulSign ℂ π) *
        Finpartition.partitionProduct (externalSubsetConnectedDiagramSeries ε β g labels times) π) =
      ∑ d : VacuumFreeFixedWickDiagram Mode r E n labels,
        if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
          d.1.1.dysonAmplitude ε β g times else 0 := by
  classical
  rw [PowerSeries.coeff_C_mul, Finpartition.partitionProduct, ← Finset.prod_coe_sort π.parts]
  by_cases h : ∀ A : π.parts, Even A.1.card
  · rw [sum_fixedExternalPartitionDysonFiber_eq_signedCoeffConnectedSeries π h ε β hβ g labels times]
    congr 2
    apply Fintype.prod_congr
    intro A
    simp [externalSubsetConnectedDiagramSeries, π.ne_empty A.2, h A]
  · obtain ⟨A, hA⟩ := not_forall.mp h
    rw [fixedExternalPartitionDysonFiber_eq_zero_of_oddBlock π A hA ε β g labels times,
      Finset.prod_eq_zero (Finset.mem_univ A)
        ((externalSubsetSeries_eq_zero_of_odd ε β g labels times A.1 hA).2), map_zero, mul_zero]

/-- Reindex the vacuum-free expansion along an increasing enumeration of any even support,
including the empty support. -/
private theorem vacuumFreeSourceDysonSeries_eq_signedConnected {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (e : Fin (2 * K) ≃o ↥S) :
    vacuumFreeSourceDysonSeries (E := K) ε β g
        (fun i => labels (e i).1) (fun i => times (e i).1) =
      Finpartition.weightedPartitionSum
        (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π))
        (externalSubsetConnectedDiagramSeries ε β g labels times) S := by
  classical
  let L := fun i => labels (e i).1
  let T := fun i => times (e i).1
  unfold Finpartition.weightedPartitionSum
  rw [← Equiv.sum_comp (Finpartition.reindexUnivEquiv S e.toEquiv)]
  apply PowerSeries.ext
  intro n
  rw [map_sum]
  calc
    _ = ∑ π : Finpartition (Finset.univ : Finset (Fin (2 * K))),
        ∑ d : VacuumFreeFixedWickDiagram Mode r K n L,
          if d.1.1.vertexGraph.componentPartitionAlong Sum.inl = π then
            d.1.1.dysonAmplitude ε β g T else 0 := by
      rw [vacuumFreeSourceDysonSeries, PowerSeries.coeff_mk, vacuumFreeSourceDysonCoefficient,
        Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_congr (by ext d; simp) (fun _ _ => rfl)
    _ = _ := by
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [← coeff_signedPartitionProduct_eq_sum_fixedExternalPartitionDysonFiber
        (E := K) ε β hβ g L T π]
      apply congrArg (PowerSeries.coeff n)
      let σ := Finpartition.reindexUnivEquiv S e.toEquiv π
      let be := Finpartition.reindexUnivPartsEquiv S e.toEquiv π
      unfold Finpartition.partitionProduct
      rw [← Finset.prod_coe_sort π.parts, ← Finset.prod_coe_sort σ.parts]
      by_cases hEven : ∀ B : π.parts, Even B.1.card
      · rw [Finpartition.koszulSign_reindexUniv ℂ S e π hEven]
        apply congrArg (_ * ·)
        refine Fintype.prod_equiv be _ _ fun B => ?_
        -- The two increasing enumerations compose on fields and times alike.
        -- No invariance of an individual diagram under permutations is needed.
        let b := Finset.evenOrderIso B.1 (hEven B)
        have hc := Nat.two_mul_div_two_of_even (hEven B)
        have hp := Finset.card_pos.mpr (π.nonempty_of_mem_parts B.2)
        conv_lhs =>
          simp only [externalSubsetConnectedDiagramSeries, dite_eq_right (π.ne_empty B.2),
            dite_eq_left (hEven B)]
        exact (externalSubsetSeries_eq_of_enumeration ε β g labels times
          ((Finpartition.reindexUnivPartsEquiv_card S e.toEquiv π B).trans hc.symm)
          (by omega) (fun i => (e (b i).1).1)
          (fun _ _ h => e.strictMono (b.strictMono h))
          (fun i => Finset.mem_map.mpr ⟨(b i).1, (b i).2, rfl⟩)).2.symm
      · obtain ⟨B, hOdd⟩ := not_forall.mp hEven
        have h : ¬ Even (be B).1.card := by
          rw [Finpartition.reindexUnivPartsEquiv_card]
          exact hOdd
        rw [Finset.prod_eq_zero (Finset.mem_univ B)
            ((externalSubsetSeries_eq_zero_of_odd ε β g L T B.1 hOdd).2),
          Finset.prod_eq_zero (Finset.mem_univ (be B))
            ((externalSubsetSeries_eq_zero_of_odd ε β g labels times _ h).2), mul_zero, mul_zero]

@[simp]
theorem externalSubsetMomentSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetMomentSeries ε β g labels times ∅ = 1 := by
  simp [externalSubsetMomentSeries]

@[simp]
theorem externalSubsetConnectedDiagramSeries_empty
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    externalSubsetConnectedDiagramSeries ε β g labels times ∅ = 0 := by
  simp [externalSubsetConnectedDiagramSeries]

/-- The signed connected-partition expression respects fermion parity:
an odd number of source insertions gives zero term by term. No hypothesis
identifying the diagrammatic moments with the partition expression is used. -/
theorem externalSubsetSignedConnectedMomentSeries_eq_zero_of_odd
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hodd : ¬ Even S.card) :
    Finpartition.weightedPartitionSum
      (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π))
      (externalSubsetConnectedDiagramSeries ε β g labels times) S = 0 := by
  classical
  unfold Finpartition.weightedPartitionSum
  apply Finset.sum_eq_zero
  intro π _
  exact mul_eq_zero_of_right _ (Finpartition.partitionProduct_eq_zero_of_odd π _ hodd
    (fun B _ h => (externalSubsetSeries_eq_zero_of_odd ε β g labels times B h).2))

/-- Koszul-signed partition expansion on the selected support. Only an even support of four or more
slots can require factorization into distinct nonempty even blocks. With two
slots, every vacuum-free diagram connects the pair, for any real `β`. -/
theorem externalSubsetMomentSeries_eq_signedConnected
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hβ : 4 ≤ S.card ∧ Even S.card → 0 ≤ β) :
    externalSubsetMomentSeries ε β g labels times S =
      Finpartition.weightedPartitionSum
        (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π))
        (externalSubsetConnectedDiagramSeries ε β g labels times) S := by
  rcases eq_or_ne S ∅ with rfl | hS
  · rw [externalSubsetMomentSeries_empty, Finpartition.weightedPartitionSum_empty]
    simp [Finpartition.koszulSign_top]
  by_cases heven : Even S.card
  · by_cases hlarge : 4 ≤ S.card
    · simp only [externalSubsetMomentSeries, dite_eq_right hS, dite_eq_left heven]
      exact vacuumFreeSourceDysonSeries_eq_signedConnected
        ε β (hβ ⟨hlarge, heven⟩) g labels times S (Finset.evenOrderIso S heven)
    have hcard : S.card = 2 := by
      have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
      obtain ⟨k, hk⟩ := heven
      omega
    obtain ⟨hm, hc⟩ := externalSubsetSeries_eq_of_enumeration ε β g labels times
      (K := 1) hcard (by decide) (S.orderEmbOfFin hcard)
      (S.orderEmbOfFin hcard).strictMono (S.orderEmbOfFin_mem hcard)
    rw [Finpartition.weightedPartitionSum_eq_of_proper_zero _ _ S hS ?_,
      Finpartition.koszulSign_top, map_one, one_mul, hm, hc,
      vacuumFreeSourceDysonSeries_eq_connected_two]
    intro B hB hne
    have hlt := Finset.card_lt_card hB
    have hpos := Finset.card_pos.mpr hne
    exact (externalSubsetSeries_eq_zero_of_odd ε β g labels times B
      (by simp [show B.card = 1 by omega])).2
  · rw [(externalSubsetSeries_eq_zero_of_odd ε β g labels times S heven).1,
      externalSubsetSignedConnectedMomentSeries_eq_zero_of_odd ε β g labels times S heven]

/-- Signed moment inversion selects connected diagrams using only subsets of
`S`. There is no sign condition on inverse temperature for a pair or any odd
support, even inside a larger external family. -/
theorem externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hβ : 4 ≤ S.card ∧ Even S.card → 0 ≤ β) :
    Finpartition.weightedCumulantFromMoment
      (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π))
        (externalSubsetMomentSeries ε β g labels times) S =
      externalSubsetConnectedDiagramSeries ε β g labels times S := by
  by_cases he : Even S.card
  · exact Finpartition.weightedCumulantFromMoment_eq_of_moment_eq
      (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π)) _ _ S
      (fun T _ _ => by simp [Finpartition.koszulSign_top]) (by simp)
      (fun T hT _ => externalSubsetMomentSeries_eq_signedConnected ε β g labels times T
        (fun h => hβ ⟨h.1.trans (Finset.card_le_card hT), he⟩))
  · exact (Finpartition.weightedCumulantFromMoment_eq_zero_of_odd _ _
      (fun T h => (externalSubsetSeries_eq_zero_of_odd ε β g labels times T h).1) S he).trans
      (externalSubsetSeries_eq_zero_of_odd ε β g labels times S he).2.symm

/-- Vacuum-normalized source moment at physical dispersion ε and chemical potential μ.
The effective-dispersion diagram series is multiplied by exactly the product of
the physical external insertion factors; empty and odd subsets retain their normalization. -/
noncomputable def grandCanonicalExternalSubsetMomentSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ :=
  (∏ i ∈ S, PowerSeries.C (Common.ladderChemicalPotentialFactor μ (times i) (labels i))) *
    externalSubsetMomentSeries (fun k => ε k - μ) β g labels times S

/-- Fully connected physical-H diagrams at explicit chemical potential.
The external factors multiply the actual effective-dispersion connected diagram
sum, rather than defining connectivity through moment inversion. -/
noncomputable def grandCanonicalExternalSubsetConnectedDiagramSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) : PowerSeries ℂ :=
  (∏ i ∈ S, PowerSeries.C (Common.ladderChemicalPotentialFactor μ (times i) (labels i))) *
    externalSubsetConnectedDiagramSeries (fun k => ε k - μ) β g labels times S

/-- On the full nonempty external sector the moment and connected series
are their effective-dispersion diagram sums with the physical operator factor. -/
theorem grandCanonicalExternalSubsetSeries_univ
    (hE : 0 < E) (ε : Mode → ℝ) (β μ : ℝ)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times Finset.univ =
      PowerSeries.C (Common.insertionChemicalPotentialFactor μ labels times) *
        vacuumFreeSourceDysonSeries (fun k => ε k - μ) β g labels times ∧
    grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times Finset.univ =
      PowerSeries.C (Common.insertionChemicalPotentialFactor μ labels times) *
        connectedSourceDysonSeries (fun k => ε k - μ) β g labels times := by
  classical
  have h := externalSubsetSeries_eq_of_enumeration (E := E)
    (fun k => ε k - μ) β g labels times (S := Finset.univ) (K := E)
    (by simp) hE id strictMono_id (fun _ => Finset.mem_univ _)
  simp only [Function.comp_id] at h
  unfold grandCanonicalExternalSubsetMomentSeries grandCanonicalExternalSubsetConnectedDiagramSeries
  rw [h.1, h.2, ← map_prod, ← Common.insertionChemicalPotentialFactor]
  exact ⟨rfl, rfl⟩

/-- The physical-H vertex series at arbitrary μ factors into its effective-dispersion
vacuum-free diagram series (with the physical external insertion scalar) and normalized
grand-canonical vacuum series. No new Wick or shuffle expansion is required. -/
theorem sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ) :
    sourceVertexDysonSeries ε β μ g externalLabel externalTime =
      (PowerSeries.C (Common.insertionChemicalPotentialFactor μ externalLabel externalTime) *
        vacuumFreeSourceDysonSeries (fun k => ε k - μ) β g
          externalLabel externalTime) *
        PowerSeries.normalizeByConstantCoeff
          (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy (fun k => ε k - μ)) β
            (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)) := by
  rw [sourceVertexDysonSeries_eq_shiftedSourceDysonSeries,
    sourceDysonSeries_eq_vacuumFree_mul_normalizedDysonPartitionSeries
      (fun k => ε k - μ) β hβ, mul_assoc]

/-- Vacuum-normalized physical Dyson moment for a finite weighted family of
even external sources. The common partition denominator is independent of the labels. -/
noncomputable def normalizedWeightedSourceDysonSeries {ι : Type*} [Fintype ι]
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : ι → Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ) (w : ι → ℂ) : PowerSeries ℂ :=
  (∑ p, PowerSeries.C (w p) * sourceVertexDysonSeries (E := E) ε β μ g (labels p) times) *
    (PowerSeries.normalizeByConstantCoeff
      (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy (fun k => ε k - μ)) β
        (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)))⁻¹

/-- Vacuum cancellation absorbs the physical external insertion factors into
the weights. Neutral insertions retain their original weights. -/
theorem normalizedWeightedSourceDysonSeries_eq_vacuumFree {ι : Type*} [Fintype ι]
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : ι → Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ) (w : ι → ℂ) :
    normalizedWeightedSourceDysonSeries (E := E) ε β μ g labels times w =
      ∑ p, PowerSeries.C (w p * Common.insertionChemicalPotentialFactor μ (labels p) times) *
        vacuumFreeSourceDysonSeries (E := E) (fun k => ε k - μ) β g (labels p) times := by
  rw [normalizedWeightedSourceDysonSeries, Common.mul_inv_normalizedDysonTraceSeries_eq_iff]
  simp only [Finset.sum_mul, sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    (E := E) ε β μ hβ g, ← mul_assoc, ← map_mul]

/-- The subset moment agrees with the vacuum-free series in any increasing enumeration. -/
private theorem externalSubsetMomentSeries_eq_vacuumFree {K : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (e : Fin (2 * K) ≃o ↥S) :
    externalSubsetMomentSeries ε β g labels times S =
      vacuumFreeSourceDysonSeries (E := K) ε β g
        (fun i => labels (e i).1) (fun i => times (e i).1) :=
  (externalSubsetMomentSeries_eq_signedConnected ε β g labels times S (fun _ => hβ)).trans
    (vacuumFreeSourceDysonSeries_eq_signedConnected ε β hβ g labels times S e).symm

/-- Weighted physical normalization agrees with the full-subset grand-canonical moments
for every even external sector, including the empty sector. -/
theorem normalizedWeightedSourceDysonSeries_eq_grandCanonicalMoments {ι : Type*} [Fintype ι]
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : ι → Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ) (w : ι → ℂ) :
    normalizedWeightedSourceDysonSeries (E := E) ε β μ g labels times w =
      ∑ p, PowerSeries.C (w p) *
        grandCanonicalExternalSubsetMomentSeries ε β μ g (labels p) times Finset.univ := by
  rw [normalizedWeightedSourceDysonSeries_eq_vacuumFree (E := E) ε β μ hβ g labels times w]
  apply Finset.sum_congr rfl
  intro p _
  let e : Fin (2 * E) ≃o ↥(Finset.univ : Finset (Fin (2 * E))) :=
    ⟨(Equiv.subtypeUnivEquiv (fun i : Fin (2 * E) => Finset.mem_univ i)).symm, Iff.rfl⟩
  have hm : externalSubsetMomentSeries (fun k => ε k - μ) β g (labels p) times Finset.univ =
      vacuumFreeSourceDysonSeries (E := E) (fun k => ε k - μ) β g (labels p) times :=
    externalSubsetMomentSeries_eq_vacuumFree (fun k => ε k - μ) β hβ g (labels p) times Finset.univ e
  rw [grandCanonicalExternalSubsetMomentSeries, hm, ← map_prod,
    ← Common.insertionChemicalPotentialFactor, map_mul, mul_assoc]

/-- For every even subset, including the empty subset, the explicit-μ source moment recovers the
physical-H operator Dyson series upon multiplication by the normalized grand-canonical
vacuum series. The empty subset contributes the unit moment. -/
theorem grandCanonicalExternalSubsetMomentSeries_mul_normalizedPartition_eq_vertexDysonSeries
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (heven : Even S.card) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S *
        PowerSeries.normalizeByConstantCoeff
          (Common.constantCoeff_dysonTraceSeries_ne_zero (fermionEnergy (fun k => ε k - μ)) β
            (Common.ladderInteractionOn Finset.univ create annihilate Common.NumberConservingVertexLabel.localLeg g)) =
      sourceVertexDysonSeries ε β μ g
        (Finset.restrictEvenOrder labels S heven)
        (Finset.restrictEvenOrder times S heven) := by
  classical
  rw [grandCanonicalExternalSubsetMomentSeries,
    externalSubsetMomentSeries_eq_vacuumFree (fun k => ε k - μ) β hβ g labels times S
      (Finset.evenOrderIso S heven)]
  rw [sourceVertexDysonSeries_eq_shiftedVacuumFree_mul_normalizedDysonPartitionSeries
    (E := S.halfCard heven) ε β μ hβ g (Finset.restrictEvenOrder labels S heven)
    (Finset.restrictEvenOrder times S heven)]
  congr 2
  unfold Common.insertionChemicalPotentialFactor
  rw [map_prod, ← Finset.prod_coe_sort S
    (fun i => PowerSeries.C (Common.ladderChemicalPotentialFactor μ (times i) (labels i)))]
  exact (Equiv.prod_comp (Finset.evenOrderIso S heven).toEquiv
    (fun i : S => PowerSeries.C
      (Common.ladderChemicalPotentialFactor μ (times i.1) (labels i.1)))).symm

/-- External-operator factors at arbitrary chemical potential respect the signed
partition identity on each support. -/
theorem grandCanonicalExternalSubsetMomentSeries_eq_signedConnected
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hβ : 4 ≤ S.card ∧ Even S.card → 0 ≤ β) :
    grandCanonicalExternalSubsetMomentSeries ε β μ g labels times S =
      Finpartition.weightedPartitionSum
        (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π))
        (grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times) S := by
  unfold grandCanonicalExternalSubsetMomentSeries grandCanonicalExternalSubsetConnectedDiagramSeries
  rw [Finpartition.weightedPartitionSum_mul_elementWeights,
    externalSubsetMomentSeries_eq_signedConnected (fun k => ε k - μ) β g labels times S hβ]

/-- The physical-H source cumulant at explicit `μ` is the connected
grand-canonical diagram series on the selected support. -/
theorem grandCanonicalExternalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
    (ε : Mode → ℝ) (β μ : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * E) → Common.LadderLabel Mode)
    (times : Fin (2 * E) → ℝ)
    (S : Finset (Fin (2 * E))) (hβ : 4 ≤ S.card ∧ Even S.card → 0 ≤ β) :
    Finpartition.weightedCumulantFromMoment
      (fun _ π => PowerSeries.C (Finpartition.koszulSign ℂ π))
        (grandCanonicalExternalSubsetMomentSeries ε β μ g labels times) S =
      grandCanonicalExternalSubsetConnectedDiagramSeries ε β μ g labels times S := by
  unfold grandCanonicalExternalSubsetMomentSeries grandCanonicalExternalSubsetConnectedDiagramSeries
  rw [Finpartition.weightedCumulantFromMoment_mul_elementWeights]
  exact congrArg (_ * ·)
    (externalSubsetSourceCumulantSeries_eq_connectedDiagramSeries
      (fun k => ε k - μ) β g labels times S hβ)

end Fermionic
end SecondQuantization
