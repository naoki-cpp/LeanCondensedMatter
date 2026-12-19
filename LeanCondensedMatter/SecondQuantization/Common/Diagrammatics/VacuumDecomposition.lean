import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlockComponents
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

namespace SecondQuantization
namespace Common

open Combinatorics

section InternalCuts

variable {External Internal : Type*}

/-- A proper diagram has an internal vertex and stays connected after each internal-line cut.
External propagators are never cut (Etingof, *Geometry and Quantum Field Theory*, §3.13). -/
def IsOneParticleIrreducible {Leg : Type*} (P : Combinatorics.PairingOn Leg)
    (vertexOf : Leg → External ⊕ Internal) : Prop :=
  Nonempty Internal ∧ P.IsBridgeFreeOn vertexOf (fun v => ∃ i : Internal, v = Sum.inr i)

/-- With exactly one internal vertex, all eligible internal lines are loops.
Thus a single-vertex diagram is 1PI precisely when it is connected
(Etingof, *Geometry and Quantum Field Theory*, §3.13, Def. 3.19 and Fig. 8). -/
theorem isOneParticleIrreducible_iff_preconnected_of_unique_internal
    [Nonempty Internal] [Subsingleton Internal] {Leg : Type*} (P : Combinatorics.PairingOn Leg)
    (vertex : Leg → External ⊕ Internal) :
    IsOneParticleIrreducible P vertex ↔ (P.vertexGraph vertex).Preconnected := by
  refine ⟨fun h => h.2.1, fun h => ⟨inferInstance, h, ?_⟩⟩
  rintro cut ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  apply (P.preconnected_withoutPair_iff_reachable_endpoints vertex h cut).2
  rw [hi, hj, Subsingleton.elim i j]

end InternalCuts

section SupportedInteraction

variable {External Vertex : Type*}

open Classical in
/-- The interaction vertices whose connected components meet at least one external insertion. -/
noncomputable def externallySupportedInteractionPart
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    Finset Vertex :=
  S.filter fun v => ∃ hv : v ∈ S, ∃ e : External, G.Reachable (.inl e) (.inr ⟨v, hv⟩)

/-- The externally supported interaction slots are ambient interaction slots. -/
theorem externallySupportedInteractionPart_subset
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    externallySupportedInteractionPart G ⊆ S := by
  classical
  exact Finset.filter_subset _ _

/-- An interaction vertex belongs to the canonical external-support slot set exactly when its
connected component meets the external sector. -/
@[simp]
theorem mem_externallySupportedInteractionPart
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S))
    (v : ↥S) :
    v.1 ∈ externallySupportedInteractionPart G ↔
      ∃ e : External, G.Reachable (.inl e) (.inr v) := by
  classical
  rw [externallySupportedInteractionPart, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨v.2, v.2, h⟩⟩

/-- Vacuum-freeness means precisely that every ambient interaction slot belongs to the canonical
externally supported slot set. -/
theorem hasNoVacuumComponent_iff_externallySupportedInteractionPart_eq
    {S : Finset Vertex}
    (G : SimpleGraph (External ⊕ ↥S)) :
    HasNoVacuumComponent G ↔
      externallySupportedInteractionPart G = S := by
  rw [hasNoVacuumComponent_iff_reachable_internal]
  constructor
  · exact fun h => (externallySupportedInteractionPart_subset G).antisymm fun v hv =>
      (mem_externallySupportedInteractionPart G ⟨v, hv⟩).2 (h ⟨v, hv⟩)
  · exact fun h v => (mem_externallySupportedInteractionPart G v).1 (h.symm ▸ v.2)

end SupportedInteraction

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ}

/-! ## Slot coordinates and diagram reassembly -/

/-- The ambient external-insertion legs presented as the legs of `T`, including every external
leg, together with the interaction legs of `S \ T`. -/
noncomputable def supportLegEquiv
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Fin (2 * (r * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin (2 * r)) ≃ Fin (2 * (r * S.card + E)) :=
  (Equiv.sumCongr (FiniteIndex.singletonBlockEquiv (r := r) E T)
    (Equiv.sigmaEquivProd ↥(S \ T) (Fin (2 * r)))).trans
    (((Equiv.sumAssoc (Fin (2 * E)) (↥T × Fin (2 * r)) (↥(S \ T) × Fin (2 * r))).trans
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E)))
        ((Equiv.sumProdDistrib (↥T) (↥(S \ T)) (Fin (2 * r))).symm.trans
          (Equiv.prodCongr (Combinatorics.subsetSumSdiffEquiv h) (Equiv.refl (Fin (2 * r))))))).trans
      (FiniteIndex.singletonBlockEquiv (r := r) E S).symm)

/-- External legs land on the left side unchanged. -/
@[simp]
theorem supportLegEquiv_external
    {S T : Finset (Fin N)} (h : T ⊆ S) (e : Fin (2 * E)) :
    supportLegEquiv (r := r) (E := E) h
        (Sum.inl ((FiniteIndex.singletonBlockEquiv (r := r) E T).symm (Sum.inl e))) =
      (FiniteIndex.singletonBlockEquiv (r := r) E S).symm (Sum.inl e) := by
  simp [supportLegEquiv]

/-- A left interaction leg lands on the corresponding ambient interaction leg. -/
@[simp]
theorem supportLegEquiv_left_interaction
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥T) (l : Fin (2 * r)) :
    supportLegEquiv (r := r) (E := E) h
        (Sum.inl ((FiniteIndex.singletonBlockEquiv (r := r) E T).symm (Sum.inr (v, l)))) =
      (FiniteIndex.singletonBlockEquiv (r := r) E S).symm
        (Sum.inr (⟨v.1, h v.2⟩, l)) := by
  simp [supportLegEquiv]

/-- A right interaction leg lands on the ambient leg with the same vertex and local index. -/
@[simp]
theorem supportLegEquiv_right_interaction
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥(S \ T)) (l : Fin (2 * r)) :
    supportLegEquiv (r := r) (E := E) h (Sum.inr ⟨v, l⟩) =
      FiniteIndex.blockIndex (r := r) (E := E)
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ l := by
  simp [supportLegEquiv, FiniteIndex.blockIndex]

variable {S T : Finset (Fin N)}

/-- Split labels and pairings independently, before imposing the support condition.
A split alone does not rule out vacuum bubbles on the left. -/
private noncomputable def _root_.Combinatorics.VertexDiagram.EvenBlocks.splitDataEquiv (h : T ⊆ S) :
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
      d.pairing.IsSplit (supportLegEquiv (r := r) (E := E) h)} ≃
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T ×
        VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) := by
  let legs := supportLegEquiv (r := r) (E := E) h
  let vertices := ((subsetSumSdiffEquiv h).symm.arrowCongr (Equiv.refl InternalLabel)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  let labels := (Equiv.prodCongr (Equiv.refl (Fin (2 * E) → ExternalLabel)) vertices).trans
    (Equiv.prodAssoc _ _ _).symm
  let vacuum : VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) ≃
      (↥(S \ T) → InternalLabel) × PairingOn (Σ _ : ↥(S \ T), Fin (2 * r)) :=
    VertexDiagram.equivSigma.trans (Equiv.sigmaEquivProd _ _)
  refine (Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.equivData.trans (Equiv.prodComm _ _))
    (q := fun x => x.1.IsSplit legs) (fun _ => Iff.rfl)).trans ?_
  exact Equiv.prodSubtypeFstEquivSubtypeProd.trans <|
    (Equiv.prodComm _ _).trans <|
    (Equiv.prodCongr labels (PairingOn.splitEquiv legs)).trans <|
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr VertexDiagram.EvenBlocks.equivData.symm vacuum.symm)

section Assembly

variable (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T))

/-- Reconstruct an external-insertion diagram from an external-bearing piece and its complementary vacuum piece. -/
noncomputable def _root_.Combinatorics.VertexDiagram.EvenBlocks.assembleExternalVacuum :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S :=
  ((VertexDiagram.EvenBlocks.splitDataEquiv h).symm (ext, vac)).1

@[simp]
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.assembleExternalVacuum_pairing :
    (VertexDiagram.EvenBlocks.assembleExternalVacuum h ext vac).pairing =
      PairingOn.ofSplit (supportLegEquiv (r := r) (E := E) h)
        ext.pairing vac.pairing :=
  VertexDiagram.EvenBlocks.ofData_pairing _ _ _

theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.assembleExternalVacuum_vertexLabel_of_mem
    (v : ↥S) (hv : (v : Fin N) ∈ T) :
    (VertexDiagram.EvenBlocks.assembleExternalVacuum h ext vac).vertexLabel v =
      ext.vertexLabel ⟨v, hv⟩ := by
  exact congrArg (Sum.elim ext.vertexLabel vac.vertexLabel)
    ((subsetSumSdiffEquiv h).symm_apply_apply (Sum.inl ⟨v.1, hv⟩))

theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.assembleExternalVacuum_vertexLabel_of_not_mem
    (v : ↥S) (hv : (v : Fin N) ∉ T) :
    (VertexDiagram.EvenBlocks.assembleExternalVacuum h ext vac).vertexLabel v =
      vac.vertexLabel ⟨v, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩ := by
  exact congrArg (Sum.elim ext.vertexLabel vac.vertexLabel)
    ((subsetSumSdiffEquiv h).symm_apply_apply (Sum.inr ⟨v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩⟩))

/-- Reassembling disjoint external-support and vacuum diagrams multiplies their local
interaction-vertex weights, independently of the pairings or particle statistics. -/
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.assembleExternalVacuum_vertexWeight
    {M : Type*} [CommMonoid M]
    (w : InternalLabel → M) :
    (VertexDiagram.EvenBlocks.assembleExternalVacuum h ext vac).vertexWeight w =
      ext.vertexWeight w * vac.vertexWeight w := by
  classical
  unfold VertexDiagram.EvenBlocks.vertexWeight VertexDiagram.vertexWeight
  change (∏ v : ↥S, w (Sum.elim ext.vertexLabel vac.vertexLabel
      ((subsetSumSdiffEquiv h).symm v))) = _
  rw [← Equiv.prod_comp (subsetSumSdiffEquiv h)]
  simp only [Equiv.symm_apply_apply, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end Assembly

/-- The external-bearing and vacuum vertex sectors partition the ambient vertices. -/
private noncomputable def supportVertexEquiv (h : T ⊆ S) :
    ((Fin (2 * E) ⊕ ↥T) ⊕ ↥(S \ T)) ≃ (Fin (2 * E) ⊕ ↥S) :=
  (Equiv.sumAssoc (Fin (2 * E)) ↥T ↥(S \ T)).trans
    (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) (subsetSumSdiffEquiv h))

/-- Left legs retain the corresponding vertices under the splitting. -/
private theorem supportVertex_of_left_leg (h : T ⊆ S)
    (i : Fin (2 * (r * T.card + E))) :
    (FiniteIndex.singletonBlockVertex (r := r))
        (supportLegEquiv (r := r) (E := E) h (Sum.inl i)) =
      supportVertexEquiv h (Sum.inl ((FiniteIndex.singletonBlockVertex (r := r)) i)) := by
  cases i using FiniteIndex.singletonBlock_cases (r := r) (S := T) (E := E) <;>
    simp [FiniteIndex.singletonIndex, FiniteIndex.blockIndex,
      FiniteIndex.singletonBlockVertex, supportVertexEquiv, supportLegEquiv]

/-- Right legs retain their incident vertices under the dependent splitting. -/
private theorem supportVertex_of_right_leg (h : T ⊆ S)
    (i : Σ _ : ↥(S \ T), Fin (2 * r)) :
    (FiniteIndex.singletonBlockVertex (r := r))
        (supportLegEquiv (r := r) (E := E) h (Sum.inr i)) =
      supportVertexEquiv (E := E) h (Sum.inr i.1) := by
  rcases i with ⟨v, l⟩
  rw [supportLegEquiv_right_interaction]
  exact FiniteIndex.singletonBlockVertex_blockIndex (r := r) (E := E) (S := S) _ l

/-- The canonical external-support partition is respected by the ambient pairing. -/
private theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.pairing_isSplit_externallySupportedInteractionPart
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :
    d.pairing.IsSplit
      (supportLegEquiv (r := r) (E := E)
        (externallySupportedInteractionPart_subset d.vertexGraph)) := by
  classical
  let U := externallySupportedInteractionPart d.vertexGraph
  let hU : U ⊆ S := externallySupportedInteractionPart_subset d.vertexGraph
  apply d.pairing.isSplit_of_vertex_reachable_closed
    (FiniteIndex.singletonBlockVertex (r := r) (E := E)) (supportLegEquiv (r := r) (E := E) hU)
    (fun v => ∃ e : Fin (2 * E), d.vertexGraph.Reachable (.inl e) v)
    (fun _ _ ⟨e, he⟩ h => ⟨e, he.trans (by rwa [d.vertexGraph_eq_ordered])⟩)
  let split := supportLegEquiv (r := r) (E := E) hU
  intro leg
  obtain ⟨x, rfl⟩ := split.surjective leg
  rcases x with i | ⟨v, l⟩
  · refine iff_of_true ⟨i, rfl⟩ ?_
    rw [supportVertex_of_left_leg]
    cases (FiniteIndex.singletonBlockVertex (r := r)) i with
    | inl e => exact ⟨e, .refl _⟩
    | inr w => exact (mem_externallySupportedInteractionPart d.vertexGraph
        ⟨w.1, hU w.2⟩).1 w.2
  · refine iff_of_false (by rintro ⟨i, hi⟩; cases split.injective hi) ?_
    rw [supportVertex_of_right_leg]
    exact fun hmeet => (Finset.mem_sdiff.mp v.2).2
      ((mem_externallySupportedInteractionPart d.vertexGraph
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩).2 hmeet)

/-- A split external-insertion diagram has the disjoint sum of its external-bearing
and vacuum vertex graphs. -/
private noncomputable def supportVertexGraphIso (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T)) :
    (ext.vertexGraph ⊕g vac.vertexGraph) ≃g
      (VertexDiagram.EvenBlocks.assembleExternalVacuum h ext vac).vertexGraph where
  toEquiv := supportVertexEquiv h
  map_rel_iff' := by
    intro u v
    simp only [VertexDiagram.EvenBlocks.vertexGraph_eq_ordered, VertexDiagram.EvenBlocks.assembleExternalVacuum_pairing]
    exact (PairingOn.vertexGraphOfSplitIso (supportLegEquiv (r := r) (E := E) h)
      ext.pairing vac.pairing (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := T)) Sigma.fst
      (supportVertexEquiv h) (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := S))
      (supportVertex_of_left_leg h) (supportVertex_of_right_leg h)).map_rel_iff'

/-- Assembly preserves exactly the interaction slots of the external piece that
are connected to external vertices, independently of its vacuum-freeness. -/
private theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.externallySupportedInteractionPart_assembleExternalVacuum
    (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T)) :
    externallySupportedInteractionPart (VertexDiagram.EvenBlocks.assembleExternalVacuum h ext vac).vertexGraph =
      externallySupportedInteractionPart ext.vertexGraph := by
  classical
  let φ := supportVertexGraphIso h ext vac
  ext v
  by_cases hv : v ∈ T
  · refine (mem_externallySupportedInteractionPart _ (⟨v, h hv⟩ : ↥S)).trans
      (Iff.trans ?_ (mem_externallySupportedInteractionPart _ (⟨v, hv⟩ : ↥T)).symm)
    apply exists_congr
    intro e
    exact (SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl (Sum.inl e))
      (v := Sum.inl (Sum.inr ⟨v, hv⟩))).trans (SimpleGraph.reachable_sum_inl_iff _ _ _ _)
  · refine iff_of_false ?_ fun hmem =>
      hv (externallySupportedInteractionPart_subset ext.vertexGraph hmem)
    intro hmem
    let vS : ↥S := ⟨v, externallySupportedInteractionPart_subset _ hmem⟩
    let w : ↥(S \ T) := ⟨v, Finset.mem_sdiff.mpr ⟨vS.2, hv⟩⟩
    obtain ⟨e, he⟩ := (mem_externallySupportedInteractionPart _ vS).1 hmem
    exact SimpleGraph.not_reachable_sum_inl_inr (G := ext.vertexGraph)
      (H := vac.vertexGraph) (Sum.inl e) w
      ((SimpleGraph.Iso.reachable_iff (φ := φ) (u := Sum.inl (Sum.inl e))
        (v := Sum.inr w)).mp he)

/-! ## Support-fiber equivalence and finite sums -/

/-- Fiber over a chosen externally supported interaction-slot subset.

The inverse assembles the two diagrams without joining their pairings. Vacuum-freeness of the
external piece ensures that no supported slot is lost upon reassembly. -/
noncomputable def _root_.Combinatorics.VertexDiagram.EvenBlocks.externalSupportFiberEquiv
    (h : T ⊆ S) :
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
      (externallySupportedInteractionPart d.vertexGraph) = T} ≃
      {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T //
        HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) := by
  refine (Equiv.subtypeSubtypeEquivSubtype
    (p := fun d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S =>
      d.pairing.IsSplit (supportLegEquiv (r := r) (E := E) h)) ?_).symm.trans ?_
  · intro d hd
    subst T
    exact d.pairing_isSplit_externallySupportedInteractionPart
  refine Equiv.trans ?_ Equiv.prodSubtypeFstEquivSubtypeProd
  symm
  apply Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.splitDataEquiv h).symm
  intro p
  change HasNoVacuumComponent p.1.vertexGraph ↔
    externallySupportedInteractionPart
      (VertexDiagram.EvenBlocks.assembleExternalVacuum h p.1 p.2).vertexGraph = T
  rw [VertexDiagram.EvenBlocks.externallySupportedInteractionPart_assembleExternalVacuum,
    hasNoVacuumComponent_iff_externallySupportedInteractionPart_eq]

/-! ## Finite sums over support fibers -/

open Classical in
/-- Reindex a finite sum over arbitrary external-insertion diagrams by their externally
supported interaction slots and the corresponding vacuum-free and complementary vacuum diagrams.

The supported slot subsets are indexed by a subtype rather than a dependent `Sigma`
equivalence, so each fiber can be reindexed independently. -/
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.sum_eq_sum_externalSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    (S : Finset (Fin N)) {M : Type*} [AddCommMonoid M]
    (F : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S → M) :
    (∑ d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S, F d) =
      ∑ T : {T : Finset (Fin N) // T ⊆ S},
        ∑ p : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T.1 //
            HasNoVacuumComponent ext.vertexGraph} ×
              Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T.1),
          F ((VertexDiagram.EvenBlocks.externalSupportFiberEquiv T.2).symm p).1 := by
  classical
  let g (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :
      {T : Finset (Fin N) // T ⊆ S} :=
    ⟨(externallySupportedInteractionPart d.vertexGraph), (externallySupportedInteractionPart_subset d.vertexGraph)⟩
  rw [← Fintype.sum_fiberwise g F]
  refine Finset.sum_congr rfl fun T _ => ?_
  exact (Equiv.sum_comp ((VertexDiagram.EvenBlocks.externalSupportFiberEquiv T.2).symm.trans
    ((Equiv.refl _).subtypeEquiv (q := fun d => g d = T) (fun d => (Subtype.ext_iff (a1 := g d) (a2 := T)).symm)))
    (fun d => F d.1)).symm

/-- Standardize both halves of a shuffle fiber: vacuum-free external insertions and
ordered even-valence vacuum data. -/
noncomputable def _root_.Combinatorics.VertexDiagram.EvenBlocks.standardizedSupportFiberDataEquiv
    {m k : ℕ} (shuffle : SlotShuffle m k) :
    ({ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
          shuffle.leftSlots // HasNoVacuumComponent ext.vertexGraph} ×
      Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
        ((Finset.univ : Finset (Fin (m + k))) \ shuffle.leftSlots)) ≃
    ({ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
          (Finset.univ : Finset (Fin m)) //
          HasNoVacuumComponent ext.vertexGraph} ×
      Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin (2 * r)) k) := by
  let e := standardSlotEquivOfCardEq shuffle.leftSlots (show shuffle.leftSlots.card = m by simp)
  exact Equiv.prodCongr
    (Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.slotCongrEquiv e)
      (fun d => (d.slotCongrVertexGraphIso e).surjective_componentMk_comp_iff
        (f := Sum.inl) (g := Sum.inl) (fun _ => rfl)))
    (Combinatorics.VertexDiagram.orderedDataEquiv shuffle.sdiffLeftSlotsOrderEquiv)

/-! ## Standardized sums over support fibers -/

open Classical in
/-- Reindex a fixed-cardinality external-support sum by shuffles and standardized,
shuffle-independent diagram data. -/
theorem _root_.Combinatorics.VertexDiagram.EvenBlocks.sum_leftSlotSet_standardizedSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    {E m k : ℕ} {R : Type*} [AddCommMonoid R]
    (F : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
      (Finset.univ : Finset (Fin (m + k))) → R) :
    (∑ T : Set.powersetCard (Fin (m + k)) m,
      ∑ p : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
          T.1 // HasNoVacuumComponent ext.vertexGraph} ×
        Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
          ((Finset.univ : Finset (Fin (m + k))) \ T.1),
        F ((VertexDiagram.EvenBlocks.externalSupportFiberEquiv
            (Finset.subset_univ T.1)).symm p).1) =
      ∑ shuffle : SlotShuffle m k,
        ∑ q : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
              (Finset.univ : Finset (Fin m)) //
              HasNoVacuumComponent ext.vertexGraph} ×
            Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin (2 * r)) k,
          F ((VertexDiagram.EvenBlocks.externalSupportFiberEquiv
              (Finset.subset_univ shuffle.leftSlots)).symm
              ((VertexDiagram.EvenBlocks.standardizedSupportFiberDataEquiv
                (E := E) shuffle).symm q)).1 := by
  classical
  rw [sum_leftSlotSet]
  refine Finset.sum_congr rfl fun shuffle _ => ?_
  exact (Equiv.sum_comp
    (VertexDiagram.EvenBlocks.standardizedSupportFiberDataEquiv (E := E) shuffle).symm
    (fun p => F ((VertexDiagram.EvenBlocks.externalSupportFiberEquiv
      (Finset.subset_univ shuffle.leftSlots)).symm p).1)).symm

end Common
end SecondQuantization
