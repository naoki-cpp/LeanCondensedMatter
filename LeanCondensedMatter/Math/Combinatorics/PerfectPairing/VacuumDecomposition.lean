import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlockComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Combinatorics.FiniteSetDecomposition

set_option linter.style.header false

/-!
# External support and vacuum components

Split a diagram into the components meeting external vertices and the
complementary even-valence vacuum diagram. The two pieces reconstruct exactly the
original pairing and preserve reachability within each side. The supported
piece is vacuum-free, not necessarily connected. This decomposition is the
combinatorial boundary for vacuum-bubble cancellation in normalized correlators
(Tong, [*Quantum Field Theory*](https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S3.html),
§3.7.1, Eq. 3.304).
-/

namespace Combinatorics.VertexDiagram.EvenBlocks

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ}

/-! ## Slot coordinates and diagram reassembly -/

variable {S T : Finset (Fin N)}

/-- Split labels and pairings independently, before imposing the support condition.
A split alone does not rule out vacuum bubbles on the left. -/
private noncomputable def splitDataEquiv (h : T ⊆ S) :
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
      d.pairing.IsSplit (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h)} ≃
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T ×
        VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) := by
  let legs := FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h
  let vertices := ((subsetSumSdiffEquiv h).symm.arrowCongr (Equiv.refl InternalLabel)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  let labels := (Equiv.prodCongr (Equiv.refl (Fin (2 * E) → ExternalLabel)) vertices).trans
    (Equiv.prodAssoc _ _ _).symm
  let vacuum : VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) ≃
      (↥(S \ T) → InternalLabel) × PairingOn (Σ _ : ↥(S \ T), Fin (2 * r)) :=
    Equiv.sigmaEquivProd (↥(S \ T) → InternalLabel) (PairingOn (Σ _ : ↥(S \ T), Fin (2 * r)))
  refine (equivData.subtypeEquivOfSubtype (p := fun x => PairingOn.IsSplit legs x.2)).trans ?_
  exact (Equiv.subtypeProdEquivSigmaSubtype (fun _ => PairingOn.IsSplit legs)).trans <|
    (Equiv.sigmaEquivProdOfEquiv (fun _ => PairingOn.splitEquiv legs)).trans <|
    (Equiv.prodCongr labels (Equiv.refl _)).trans <|
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr VertexDiagram.EvenBlocks.equivData.symm vacuum.symm)

section Assembly

variable (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T))

/-- Reconstruct an external-insertion diagram from an external-bearing piece and its complementary vacuum piece. -/
noncomputable def assembleExternalVacuum :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S :=
  ((splitDataEquiv h).symm (ext, vac)).1

@[simp]
theorem assembleExternalVacuum_pairing :
    (assembleExternalVacuum h ext vac).pairing =
      PairingOn.ofSplit (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h)
        ext.pairing vac.2 :=
  VertexDiagram.EvenBlocks.pairing_equivData_symm _

/-- The assembled labels are the original labels on the disjoint sum of the two sectors. -/
theorem assembleExternalVacuum_vertexLabel
    (v : ↥T ⊕ ↥(S \ T)) :
    (assembleExternalVacuum h ext vac).vertexLabel
      (subsetSumSdiffEquiv h v) = Sum.elim ext.vertexLabel vac.1 v :=
  congrArg (Sum.elim ext.vertexLabel vac.1) ((subsetSumSdiffEquiv h).symm_apply_apply v)

/-- Reassembling disjoint external-support and vacuum diagrams multiplies their local
interaction-vertex weights, independently of the pairings or particle statistics. -/
theorem assembleExternalVacuum_vertexWeight
    {M : Type*} [CommMonoid M]
    (w : InternalLabel → M) :
    (assembleExternalVacuum h ext vac).vertexWeight w =
      ext.vertexWeight w * vac.vertexWeight w := by
  classical
  unfold VertexDiagram.EvenBlocks.vertexWeight VertexDiagram.vertexWeight
  change (∏ v : ↥S, w (Sum.elim ext.vertexLabel vac.1
      ((subsetSumSdiffEquiv h).symm v))) = _
  rw [← Equiv.prod_comp (subsetSumSdiffEquiv h)]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end Assembly

/-- The external-bearing and vacuum vertex sectors partition the ambient vertices. -/
private noncomputable def supportVertexEquiv (h : T ⊆ S) :
    ((Fin (2 * E) ⊕ ↥T) ⊕ ↥(S \ T)) ≃ (Fin (2 * E) ⊕ ↥S) :=
  (Equiv.sumAssoc (Fin (2 * E)) ↥T ↥(S \ T)).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (subsetSumSdiffEquiv h))

/-- Splitting the leg coordinates commutes with the incidence map on both summands. -/
private theorem supportVertex_of_leg (h : T ⊆ S)
    (i : Fin (2 * (r * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin (2 * r))) :
    (FiniteIndex.singletonBlockVertex (r := r))
        (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h i) =
      supportVertexEquiv h (Sum.map (FiniteIndex.singletonBlockVertex (r := r)) Sigma.fst i) := by
  rcases i with i | ⟨v, l⟩
  · cases i using FiniteIndex.singletonBlock_cases (r := r) (S := T) (E := E) <;>
      simp [FiniteIndex.singletonIndex, FiniteIndex.blockIndex,
        FiniteIndex.singletonBlockVertex, supportVertexEquiv, FiniteIndex.singletonBlockSplitEquiv]
  · rw [FiniteIndex.singletonBlockSplitEquiv_inr]
    exact FiniteIndex.singletonBlockVertex_blockIndex (r := r) (E := E) (S := S) _ l

/-- The canonical external-support partition is respected by the ambient pairing. -/
private theorem pairing_isSplit_reachableSupport
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :
    d.pairing.IsSplit
      (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E)
        (d.vertexGraph.reachableSupport_subset Sum.inl Sum.inr)) := by
  classical
  let U := d.vertexGraph.reachableSupport Sum.inl Sum.inr
  let hU : U ⊆ S := d.vertexGraph.reachableSupport_subset Sum.inl Sum.inr
  apply d.pairing.isSplit_of_vertex_reachable_closed
    (FiniteIndex.singletonBlockVertex (r := r) (E := E)) (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) hU)
    (fun v => ∃ e : Fin (2 * E), d.vertexGraph.Reachable (.inl e) v)
    (fun _ _ ⟨e, he⟩ h => ⟨e, he.trans (by rwa [d.vertexGraph_eq_ordered])⟩)
  let split := FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) hU
  intro leg
  obtain ⟨x, rfl⟩ := split.surjective leg
  rcases x with i | ⟨v, l⟩
  · refine iff_of_true ⟨i, rfl⟩ ?_
    rw [supportVertex_of_leg, Sum.map_inl]
    cases (FiniteIndex.singletonBlockVertex (r := r)) i with
    | inl e => exact ⟨e, .refl _⟩
    | inr w => exact (d.vertexGraph.mem_reachableSupport Sum.inl Sum.inr
        ⟨w.1, hU w.2⟩).1 w.2
  · refine iff_of_false (by rintro ⟨i, hi⟩; cases split.injective hi) ?_
    rw [supportVertex_of_leg, Sum.map_inr]
    exact fun hmeet => (Finset.mem_sdiff.mp v.2).2
      ((d.vertexGraph.mem_reachableSupport Sum.inl Sum.inr
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩).2 hmeet)

/-- A split external-insertion diagram has the disjoint sum of its external-bearing
and vacuum vertex graphs. -/
private noncomputable def supportVertexGraphIso (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T)) :
    (ext.vertexGraph ⊕g vac.vertexGraph) ≃g
      (assembleExternalVacuum h ext vac).vertexGraph where
  toEquiv := supportVertexEquiv h
  map_rel_iff' := by
    intro u v
    simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered, assembleExternalVacuum_pairing]
    simp only [VertexDiagram.Data.vertexGraph]
    rw [← PairingOn.vertexGraph_sumCongr]
    exact ((ext.pairing.sumCongr vac.2).vertexGraphTransportIso
      (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h)
      (Sum.map (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := T)) Sigma.fst)
      (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := S))
      (supportVertexEquiv h) (supportVertex_of_leg h)).map_rel_iff (a := u) (b := v)

/-- Assembly preserves exactly the interaction slots of the external piece that
are connected to external vertices, independently of its vacuum-freeness. -/
private theorem reachableSupport_assembleExternalVacuum
    (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T)) :
    (assembleExternalVacuum h ext vac).vertexGraph.reachableSupport Sum.inl Sum.inr =
      ext.vertexGraph.reachableSupport Sum.inl Sum.inr := by
  classical
  let φ := supportVertexGraphIso h ext vac
  ext v
  by_cases hv : v ∈ T
  · refine (SimpleGraph.mem_reachableSupport _ Sum.inl Sum.inr (⟨v, h hv⟩ : ↥S)).trans
      (Iff.trans ?_ (SimpleGraph.mem_reachableSupport _ Sum.inl Sum.inr (⟨v, hv⟩ : ↥T)).symm)
    apply exists_congr
    intro e
    exact (SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl (Sum.inl e))
      (v := Sum.inl (Sum.inr ⟨v, hv⟩))).trans (SimpleGraph.reachable_sum_inl_iff _ _ _ _)
  · refine iff_of_false ?_ fun hmem =>
      hv (ext.vertexGraph.reachableSupport_subset Sum.inl Sum.inr hmem)
    intro hmem
    let vS : ↥S := ⟨v, SimpleGraph.reachableSupport_subset _ Sum.inl Sum.inr hmem⟩
    let w : ↥(S \ T) := ⟨v, Finset.mem_sdiff.mpr ⟨vS.2, hv⟩⟩
    obtain ⟨e, he⟩ := (SimpleGraph.mem_reachableSupport _ Sum.inl Sum.inr vS).1 hmem
    exact SimpleGraph.not_reachable_sum_inl_inr (G := ext.vertexGraph)
      (H := vac.vertexGraph) (Sum.inl e) w
      ((SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl (Sum.inl e))
        (v := Sum.inr w)).mp he)

/-! ## Support-fiber equivalence and finite sums -/

/-- Fiber over a chosen externally supported interaction-slot subset.

The inverse assembles the two diagrams without joining their pairings. Vacuum-freeness of the
external piece ensures that no supported slot is lost upon reassembly. -/
noncomputable def externalSupportFiberEquiv
    (h : T ⊆ S) :
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
      (d.vertexGraph.reachableSupport Sum.inl Sum.inr) = T} ≃
      {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T //
        Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) := by
  refine (Equiv.subtypeSubtypeEquivSubtype
    (p := fun d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S =>
      d.pairing.IsSplit (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h)) ?_).symm.trans ?_
  · intro d hd
    subst T
    exact d.pairing_isSplit_reachableSupport
  refine Equiv.trans ?_ Equiv.prodSubtypeFstEquivSubtypeProd
  symm
  apply Equiv.subtypeEquiv (splitDataEquiv h).symm
  intro p
  change Function.Surjective (p.1.vertexGraph.connectedComponentMk ∘ Sum.inl) ↔
    (assembleExternalVacuum h p.1 p.2).vertexGraph.reachableSupport
      Sum.inl Sum.inr = T
  rw [reachableSupport_assembleExternalVacuum,
    surjective_componentMk_inl_iff]
  constructor
  · exact fun h => (p.1.vertexGraph.reachableSupport_subset Sum.inl Sum.inr).antisymm fun v hv =>
      (p.1.vertexGraph.mem_reachableSupport Sum.inl Sum.inr ⟨v, hv⟩).2 (h ⟨v, hv⟩)
  · exact fun h v => (p.1.vertexGraph.mem_reachableSupport Sum.inl Sum.inr v).1 (h.symm ▸ v.2)

/-! ## Finite sums over support fibers -/

open Classical in
/-- Reindex a finite sum over arbitrary external-insertion diagrams by their externally
supported interaction slots and the corresponding vacuum-free and complementary vacuum diagrams.

The supported slot subsets are indexed by a subtype rather than a dependent `Sigma`
equivalence, so each fiber can be reindexed independently. -/
theorem sum_eq_sum_externalSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    (S : Finset (Fin N)) {M : Type*} [AddCommMonoid M]
    (F : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S → M) :
    (∑ d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S, F d) =
      ∑ T : {T : Finset (Fin N) // T ⊆ S},
        ∑ p : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T.1 //
            Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
              Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T.1),
          F ((externalSupportFiberEquiv T.2).symm p).1 := by
  classical
  let g (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :
      {T : Finset (Fin N) // T ⊆ S} :=
    ⟨d.vertexGraph.reachableSupport Sum.inl Sum.inr,
      d.vertexGraph.reachableSupport_subset Sum.inl Sum.inr⟩
  rw [← Fintype.sum_fiberwise g F]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact (Equiv.sum_comp ((externalSupportFiberEquiv T.2).symm.trans
    ((Equiv.refl _).subtypeEquiv (q := fun d => g d = T) (fun d => (Subtype.ext_iff (a1 := g d) (a2 := T)).symm)))
    (fun d => F d.1)).symm

/-- Standardize both halves of a shuffle fiber: vacuum-free external insertions and
ordered even-valence vacuum data. -/
noncomputable def standardizedSupportFiberDataEquiv
    {m k : ℕ} (shuffle : SlotShuffle m k) :
    ({ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
          shuffle.leftSlots // Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
      Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
        ((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots)) ≃
    ({ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
          (Finset.univ : Finset (Fin m)) //
          Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
      Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin (2 * r)) k) := by
  let e := standardSlotEquivOfCardEq shuffle.leftSlots (show shuffle.leftSlots.card = m by simp)
  exact Equiv.prodCongr
    (Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.slotCongrEquiv e)
      (fun d => (d.slotCongrVertexGraphIso e).surjective_componentMk_comp_iff
        (f := Sum.inl) (g := Sum.inl) (fun _ => rfl)))
    (Combinatorics.VertexDiagram.orderedDataEquiv
      (((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots).orderIsoOfFin
        shuffle.card_sdiff_leftSlots).toEquiv)

/-! ## Standardized sums over support fibers -/

open Classical in
/-- Reindex a fixed-cardinality external-support sum by shuffles and standardized,
shuffle-independent diagram data. -/
theorem sum_leftSlotSet_standardizedSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    {E m k : ℕ} {R : Type*} [AddCommMonoid R]
    (F : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
      (Finset.univ : Finset (Fin (m + k))) → R) :
    (∑ T : Set.powersetCard (Fin (m + k)) m,
      ∑ p : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
          T.1 // Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
          ((Finset.univ : Finset (Fin (m + k))) \ T.1),
        F ((externalSupportFiberEquiv
            (Finset.subset_univ T.1)).symm p).1) =
      ∑ shuffle : SlotShuffle m k,
        ∑ q : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
              (Finset.univ : Finset (Fin m)) //
              Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
            Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin (2 * r)) k,
          F ((externalSupportFiberEquiv
              (Finset.subset_univ shuffle.leftSlots)).symm
              ((standardizedSupportFiberDataEquiv
                (E := E) shuffle).symm q)).1 := by
  classical
  rw [← Equiv.sum_comp (SlotShuffle.equivPowersetCard m k)]
  refine Finset.sum_congr rfl fun shuffle _ => ?_
  exact (Equiv.sum_comp
    (standardizedSupportFiberDataEquiv (E := E) shuffle).symm
    (fun p => F ((externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p).1)).symm

end Combinatorics.VertexDiagram.EvenBlocks
