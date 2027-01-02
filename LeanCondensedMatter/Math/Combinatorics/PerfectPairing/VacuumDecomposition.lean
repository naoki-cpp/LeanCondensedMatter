import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.SetPartition.GraphComponents
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlocks
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexGraph
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Binary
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

namespace Combinatorics

section Support

variable {X α : Type*} [DecidableEq α] {S T : Finset α}

/-- Keep the marked vertices with a subset of the slots and separate the complement. -/
def supportVertexEquiv (h : T ⊆ S) :
    ((X ⊕ ↥T) ⊕ ↥(S \ T)) ≃ (X ⊕ ↥S) :=
  (Equiv.sumAssoc X ↥T ↥(S \ T)).trans
    (Equiv.sumCongr (Equiv.refl X) (subsetSumSdiffEquiv h))

/-- Split dependent legs by their incident slot, with no ordering or arity assumptions. -/
def supportSigmaEquiv (h : T ⊆ S) (L : α → Type*) :
    (Σ v : ↥T, L v.1) ⊕ (Σ v : ↥(S \ T), L v.1) ≃ (Σ v : ↥S, L v.1) :=
  let e := subsetSumSdiffEquiv h
  (Equiv.sumSigmaDistrib (fun v => L (e v).1)).symm.trans
    (Equiv.sigmaCongrLeft (β := fun v : ↥S => L v.1) e)

/-- A leg split over the reachable slots respects the pairing, for arbitrary incidence maps. -/
theorem PairingOn.isSplit_reachableSupport {A L R : Type*} (P : PairingOn A)
    (vertex : A → X ⊕ ↥S) {G : SimpleGraph (X ⊕ ↥S)} (hG : G = P.vertexGraph vertex)
    (split : L ⊕ R ≃ A)
    (left : L → X ⊕ ↥(G.reachableSupport Sum.inl Sum.inr))
    (right : R → ↥(S \ G.reachableSupport Sum.inl Sum.inr))
    (inc : ∀ i, vertex (split i) =
      supportVertexEquiv (G.reachableSupport_subset Sum.inl Sum.inr) (Sum.map left right i)) :
    P.IsSplit split := by
  apply P.isSplit_of_vertex_reachable_closed vertex split
    (fun v => ∃ e : X, G.Reachable (.inl e) v)
    (fun _ _ ⟨e, he⟩ h => ⟨e, he.trans (by rwa [hG])⟩)
  intro leg
  obtain ⟨i | i, rfl⟩ := split.surjective leg
  · refine iff_of_true ⟨i, rfl⟩ ?_
    rw [inc, Sum.map_inl]
    cases left i with
    | inl e => exact ⟨e, .refl _⟩
    | inr w => exact (G.mem_reachableSupport Sum.inl Sum.inr
        ⟨w.1, G.reachableSupport_subset Sum.inl Sum.inr w.2⟩).1 w.2
  · refine iff_of_false (by rintro ⟨j, hj⟩; cases split.injective hj) ?_
    rw [inc, Sum.map_inr]
    exact fun hm => (Finset.mem_sdiff.mp (right i).2).2
      ((G.mem_reachableSupport Sum.inl Sum.inr
        ⟨(right i).1, (Finset.mem_sdiff.mp (right i).2).1⟩).2 hm)

/-- Adding a disjoint graph on the remaining slots preserves the marked support. -/
theorem reachableSupport_sum (h : T ⊆ S) {G : SimpleGraph (X ⊕ ↥T)}
    {H : SimpleGraph ↥(S \ T)} {K : SimpleGraph (X ⊕ ↥S)}
    (φ : (G ⊕g H) ≃g K) (hφ : ∀ u, φ u = supportVertexEquiv h u) :
    K.reachableSupport Sum.inl Sum.inr = G.reachableSupport Sum.inl Sum.inr := by
  classical
  have reach (u v) : K.Reachable (supportVertexEquiv h u) (supportVertexEquiv h v) ↔
      (G ⊕g H).Reachable u v := by
    rw [← hφ, ← hφ]
    exact SimpleGraph.Iso.reachable_iff (φ := φ)
  ext v
  by_cases hv : v ∈ T
  · refine (K.mem_reachableSupport Sum.inl Sum.inr ⟨v, h hv⟩).trans
      (Iff.trans ?_ (G.mem_reachableSupport Sum.inl Sum.inr ⟨v, hv⟩).symm)
    exact exists_congr fun e => (reach (.inl (.inl e)) (.inl (.inr ⟨v, hv⟩))).trans
      (SimpleGraph.reachable_sum_inl_iff _ _ _ _)
  · refine iff_of_false ?_ fun hm => hv (G.reachableSupport_subset Sum.inl Sum.inr hm)
    intro hm
    let w : ↥(S \ T) := ⟨v, Finset.mem_sdiff.mpr ⟨K.reachableSupport_subset Sum.inl Sum.inr hm, hv⟩⟩
    obtain ⟨e, he⟩ := (K.mem_reachableSupport Sum.inl Sum.inr
      ⟨v, K.reachableSupport_subset Sum.inl Sum.inr hm⟩).1 hm
    exact SimpleGraph.not_reachable_sum_inl_inr (G := G) (H := H) (.inl e) w
      ((reach (.inl (.inl e)) (.inr w)).mp he)

end Support

end Combinatorics

namespace Combinatorics.VertexDiagram.EvenBlocks

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ}

/-! ## Slot coordinates and diagram reassembly -/

variable {S T : Finset (Fin N)}

/-- Partition the intrinsic legs, keeping every external vertex on the supported side. -/
def supportLegEquiv (h : T ⊆ S) :
    (Σ v : Fin (2 * E) ⊕ ↥T, Fin (FiniteIndex.singletonBlockSize (2 * r) v)) ⊕
      (Σ _ : ↥(S \ T), Fin (2 * r)) ≃
      (Σ v : Fin (2 * E) ⊕ ↥S, Fin (FiniteIndex.singletonBlockSize (2 * r) v)) :=
  (Equiv.sumCongr (Equiv.sumSigmaDistrib _) (Equiv.refl _)).trans <|
    (Equiv.sumAssoc _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) (supportSigmaEquiv h (fun _ => Fin (2 * r)))).trans
      (Equiv.sumSigmaDistrib (fun v : Fin (2 * E) ⊕ ↥S => Fin (FiniteIndex.singletonBlockSize (2 * r) v))).symm

/-- Split labels and pairings independently, before imposing the support condition.
A split alone does not rule out vacuum bubbles on the left. -/
private noncomputable def splitDataEquiv (h : T ⊆ S) :
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
      d.2.IsSplit (supportLegEquiv (r := r) (E := E) h)} ≃
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T ×
        VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T) := by
  let legs := supportLegEquiv (r := r) (E := E) h
  let vertices := ((subsetSumSdiffEquiv h).symm.arrowCongr (Equiv.refl InternalLabel)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)
  let labels := (Equiv.prodCongr (Equiv.refl (Fin (2 * E) → ExternalLabel)) vertices).trans
    (Equiv.prodAssoc _ _ _).symm
  refine ((Equiv.sigmaEquivProd _ _).subtypeEquivOfSubtype (p := fun x => PairingOn.IsSplit legs x.2)).trans ?_
  exact (Equiv.subtypeProdEquivSigmaSubtype (fun _ => PairingOn.IsSplit legs)).trans <|
    (Equiv.sigmaEquivProdOfEquiv (fun _ => PairingOn.splitEquiv legs)).trans <|
    (Equiv.prodCongr labels (Equiv.refl _)).trans <|
    (Equiv.prodProdProdComm _ _ _ _).trans
      (Equiv.prodCongr (Equiv.sigmaEquivProd _ _).symm (Equiv.sigmaEquivProd _ _).symm)

section Assembly

variable (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T))

/-- Reconstruct an external-insertion diagram from an external-bearing piece and its complementary vacuum piece. -/
noncomputable def assembleExternalVacuum :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S :=
  ((splitDataEquiv h).symm (ext, vac)).1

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

private theorem supportVertex_of_leg (h : T ⊆ S)
    (i : (Σ v : Fin (2 * E) ⊕ ↥T, Fin (FiniteIndex.singletonBlockSize (2 * r) v)) ⊕
      (Σ _ : ↥(S \ T), Fin (2 * r))) :
    (supportLegEquiv (r := r) (E := E) h i).1 =
      supportVertexEquiv h (Sum.map Sigma.fst Sigma.fst i) := by
  rcases i with ⟨v | v, l⟩ | ⟨v, l⟩ <;> rfl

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
    simp only [VertexDiagram.Data.vertexGraph]
    rw [← PairingOn.vertexGraph_sumCongr]
    exact ((ext.2.sumCongr vac.2).vertexGraphTransportIso
      (supportLegEquiv (r := r) (E := E) h) (Sum.map Sigma.fst Sigma.fst) Sigma.fst
      (supportVertexEquiv h) (supportVertex_of_leg h)).map_rel_iff (a := u) (b := v)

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
      d.2.IsSplit (supportLegEquiv (r := r) (E := E) h)) ?_).symm.trans ?_
  · intro d hd
    subst T
    exact d.2.isSplit_reachableSupport Sigma.fst (G := d.vertexGraph) rfl _
      Sigma.fst Sigma.fst (supportVertex_of_leg h)
  refine Equiv.trans ?_ Equiv.prodSubtypeFstEquivSubtypeProd
  symm
  apply Equiv.subtypeEquiv (splitDataEquiv h).symm
  intro p
  change Function.Surjective (p.1.vertexGraph.connectedComponentMk ∘ Sum.inl) ↔
    (assembleExternalVacuum h p.1 p.2).vertexGraph.reachableSupport
      Sum.inl Sum.inr = T
  rw [reachableSupport_sum h (supportVertexGraphIso h p.1 p.2) (fun _ => rfl),
    surjective_componentMk_inl_iff]
  constructor
  · exact fun h => (p.1.vertexGraph.reachableSupport_subset Sum.inl Sum.inr).antisymm fun v hv =>
      (p.1.vertexGraph.mem_reachableSupport Sum.inl Sum.inr ⟨v, hv⟩).2 (h ⟨v, hv⟩)
  · exact fun h v => (p.1.vertexGraph.mem_reachableSupport Sum.inl Sum.inr v).1 (h.symm ▸ v.2)

/-! ## Finite sums over support fibers -/

/-- Standardize both halves of a shuffle fiber: vacuum-free external insertions and
ordered even-valence vacuum data. -/
noncomputable def standardizedSupportFiberDataEquiv
    {m k : ℕ} (shuffle : Set.powersetCard (Fin (m + k)) m) :
    ({ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
          shuffle.val // Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
      Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
        ((Finset.univ : Finset (Fin (m + k))) \ shuffle.val)) ≃
    ({ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
          (Finset.univ : Finset (Fin m)) //
          Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
      Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin (2 * r)) k) := by
  let e := standardSlotEquiv shuffle.val shuffle.property
  exact Equiv.prodCongr
    (Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.slotCongrEquiv e)
      (fun d => (d.slotCongrVertexGraphIso e).surjective_componentMk_comp_iff
        (f := Sum.inl) (g := Sum.inl) (fun _ => rfl)))
    (Combinatorics.VertexDiagram.orderedDataEquiv
      (((Finset.univ : Finset (Fin (m + k))) \ shuffle.val).orderIsoOfFin
        (BinaryShuffle.card_sdiff shuffle)).toEquiv)

/-! ## Standardized sums over support fibers -/

open Classical in
/-- Standardize the diagram data for each fixed-cardinality support.
The caller supplies the enumeration of the
supported diagrams so later product sums use the same finite instance. -/
theorem sum_leftSlotSet_standardizedSupportFiber
    [Fintype ExternalLabel] [Fintype InternalLabel]
    {E m k : ℕ} {R : Type*} [AddCommMonoid R]
    [Fintype {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
      (Finset.univ : Finset (Fin m)) //
      Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)}]
    (F : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k)
      (Finset.univ : Finset (Fin (m + k))) → R) :
    (∑ T : Set.powersetCard (Fin (m + k)) m,
      ∑ d : {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E (m + k) Finset.univ //
        d.vertexGraph.reachableSupport Sum.inl Sum.inr = T.1}, F d.1) =
      ∑ shuffle : Set.powersetCard (Fin (m + k)) m,
        ∑ q : {ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E m
              (Finset.univ : Finset (Fin m)) //
              Function.Surjective (ext.vertexGraph.connectedComponentMk ∘ Sum.inl)} ×
            Combinatorics.VertexDiagram.OrderedData (fun _ : InternalLabel => Fin (2 * r)) k,
          F ((externalSupportFiberEquiv
              (Finset.subset_univ shuffle.val)).symm
              ((standardizedSupportFiberDataEquiv
                (E := E) shuffle).symm q)).1 := by
  classical
  refine Finset.sum_congr rfl fun shuffle _ => ?_
  exact (Equiv.sum_comp
    ((standardizedSupportFiberDataEquiv (E := E) shuffle).symm.trans
      (externalSupportFiberEquiv (Finset.subset_univ shuffle.val)).symm)
    (fun d => F d.1)).symm

end Combinatorics.VertexDiagram.EvenBlocks
