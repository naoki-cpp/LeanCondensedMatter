import Mathlib.Algebra.BigOperators.Ring.Nat
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.EvenBlocks
import Mathlib.Algebra.Order.Antidiag.Pi

set_option linter.style.header false

/-!
# Restriction and assembly in even-block vertex coordinates

General vertex diagrams supply the pairing and incidence graph. These coordinate
operations enumerate one-legged external vertices and uniform even-width internal
vertices, restrict each component, and reconstruct diagrams from connected blocks.
-/

namespace Combinatorics.VertexDiagram.EvenBlocks

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ} {S : Finset (Fin N)}
    (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S)
    (B : d.vertexGraph.componentPartition.parts)

private theorem mem_component_iff_partner (p : FiniteIndex.BlockLeg r E S) :
    p.1 ∈ B.1 ↔ (d.2.val p).1 ∈ B.1 := by
  simp only [← d.vertexGraph.componentPartition.part_eq_iff_mem B.2,
    d.2.componentPart_partner Sigma.fst (G := d.vertexGraph) rfl p]

/-- Every connected component contains an even number of external insertions. -/
theorem externalSector_card_even :
    Even B.1.toLeft.card := by
  classical
  letI : Fintype (↥(↑B.1 : Set (Fin (2 * E) ⊕ ↥S))) := inferInstanceAs (Fintype ↥B.1)
  have h := d.even_sum_card (↑B.1) (d.mem_component_iff_partner B)
  simp only [Fintype.card_fin] at h
  change Even (∑ v ∈ B.1.attach, FiniteIndex.singletonBlockSize (2 * r) v.1) at h
  rw [Finset.sum_attach B.1 (FiniteIndex.singletonBlockSize (2 * r)),
    Finset.even_sum_iff_even_card_odd, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_sum_eq_sum_toLeft_add_sum_toRight] at h
  simpa [FiniteIndex.singletonBlockSize, ← Nat.not_even_iff_odd, Nat.even_mul] using h

/-- The local external-sector parameter: half the number of one-legged external insertions
carried by one connected component. -/
noncomputable abbrev externalPairCount : ℕ :=
  B.1.toLeft.halfCard (d.externalSector_card_even B)

/-- The canonical order-preserving shuffle of component-local external insertions into the
ambient external-insertion order. -/
noncomputable def componentExternalShuffle :
    ShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts => 2 * d.externalPairCount B)
      (2 * E) where
  toEquiv :=
    let π := d.vertexGraph.componentPartition
    let owner (p : Fin (2 * E)) : π.parts :=
      ⟨π.part (.inl p), π.part_mem.2 (Finset.mem_univ _)⟩
    (Equiv.sigmaCongrRight fun B : π.parts =>
      (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).toEquiv.trans
        (Equiv.subtypeEquivRight fun p =>
          show p ∈ B.1.toLeft ↔ owner p = B from
          Finset.mem_toLeft.trans ((π.part_eq_iff_mem B.2).symm.trans
            ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩))).trans
      (Equiv.sigmaFiberEquiv owner)
  strictMono B := (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono

/-- Group intrinsic legs by connected component. -/
noncomputable def componentLegEquiv :
    FiniteIndex.BlockLeg r E S ≃ Σ B : d.vertexGraph.componentPartition.parts,
      FiniteIndex.BlockLeg r (d.externalPairCount B) (rightSubtypeSector B.1) :=
  FiniteIndex.singletonBlockFamilyEquiv (r := r)
    d.componentExternalShuffle.toEquiv.symm d.vertexGraph.componentPartition.rightSubtypeSectorEquiv

private noncomputable def componentBlockLegEquiv :
    FiniteIndex.BlockLeg r (d.externalPairCount B) (rightSubtypeSector B.1) ≃
      {p : FiniteIndex.BlockLeg r E S // p.1 ∈ B.1} := by
  refine ((d.componentLegEquiv.subtypeEquiv ?_).trans (Equiv.sigmaSubtype B)).symm
  rintro ⟨v | v, l⟩ <;>
    exact (d.vertexGraph.componentPartition.part_eq_iff_mem B.2).symm.trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

/-- Restrict the pairing over the vertices of a single component. -/
noncomputable def restrictComponent :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (d.externalPairCount B) N
      (rightSubtypeSector B.1) :=
  ⟨((fun e => d.externalLabel ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1),
    (fun v => d.vertexLabel ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩)),
    d.2.restrictAlongEquiv _ (d.mem_component_iff_partner B) (d.componentBlockLegEquiv B).symm⟩

theorem restrictComponent_partner (p : FiniteIndex.BlockLeg r (d.externalPairCount B)
    (rightSubtypeSector B.1)) :
    d.componentLegEquiv.symm ⟨B, (d.restrictComponent B).2.val p⟩ =
      d.2.val (d.componentLegEquiv.symm ⟨B, p⟩) :=
  d.2.restrictAlongEquiv_partner_symm_val _ (d.mem_component_iff_partner B)
    (d.componentBlockLegEquiv B).symm p

/-- Order the legs only when computing the shuffle sign. -/
noncomputable def componentLegShuffle :
    ShuffleTo
      (fun B : d.vertexGraph.componentPartition.parts =>
        2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))
      (2 * (r * S.card + E)) where
  toEquiv := (Equiv.sigmaCongrRight (fun B => blockLegEquiv (r := r)
    (d.externalPairCount B) (rightSubtypeSector B.1))).trans
      (d.componentLegEquiv.symm.trans (blockLegEquiv (r := r) E S).symm)
  strictMono B := by
    refine FiniteIndex.singletonBlockMap_strictMono (r := r) (rightSubtypeSector_subset B.1)
      _ _ (B.1.toLeft.evenOrderIso (d.externalSector_card_even B)).strictMono ?_ ?_
    · intro i
      simp only [FiniteIndex.singletonIndex, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
        blockLegEquiv, Equiv.apply_symm_apply]
      rfl
    · intro v l
      simp only [FiniteIndex.blockIndex, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
        blockLegEquiv, Equiv.apply_symm_apply]
      rfl

/-- An external leg uses the increasing enumeration of the component's external sector. -/
@[simp]
theorem componentLegShuffle_singletonIndex
    (e : Fin (2 * d.externalPairCount B)) :
    d.componentLegShuffle.toEquiv ⟨B,
        FiniteIndex.singletonIndex (r := r) (d.externalPairCount B) (rightSubtypeSector B.1) e⟩ =
      FiniteIndex.singletonIndex (r := r) E S ((B.1.toLeft.evenOrderIso (d.externalSector_card_even B)) e).1 :=
  by
    simp only [componentLegShuffle, FiniteIndex.singletonIndex, Equiv.trans_apply,
      Equiv.sigmaCongrRight_apply, blockLegEquiv, Equiv.apply_symm_apply]
    rfl

/-- An interaction leg retains its original interaction vertex and local leg index. -/
@[simp]
theorem componentLegShuffle_blockIndex
    (v : ↥(rightSubtypeSector B.1)) (l : Fin (2 * r)) :
    d.componentLegShuffle.toEquiv ⟨B, FiniteIndex.blockIndex (r := r) (E := d.externalPairCount B) v l⟩ =
      FiniteIndex.blockIndex (r := r) (E := E)
        ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩ l :=
  by
    simp only [componentLegShuffle, FiniteIndex.blockIndex, Equiv.trans_apply,
      Equiv.sigmaCongrRight_apply, blockLegEquiv, Equiv.apply_symm_apply]
    rfl

/-- The restricted component pairing partner, transported back to ambient flattened-leg
coordinates, agrees with the ambient pairing partner. -/
theorem componentLegShuffle_restrictComponent_partner
    (p : Fin (2 * (r * (rightSubtypeSector
      (B : Finset ((Fin (2 * E) ⊕ ↥S)))).card + d.externalPairCount B))) :
    d.componentLegShuffle.toEquiv ⟨B, (d.restrictComponent B).pairing.val p⟩ =
      d.pairing.val (d.componentLegShuffle.toEquiv ⟨B, p⟩) := by
  have ordered {m : ℕ} {T : Finset (Fin N)}
      (x : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel m N T) :
      x.pairing = x.2.transport (blockLegEquiv (r := r) m T) := rfl
  simp only [componentLegShuffle, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    ordered, PairingOn.transport_partner, Equiv.apply_symm_apply, d.restrictComponent_partner]

/-- The total ordered inter-component inversion parity of the full component-leg shuffle is exactly
the parity of the external-only component shuffle. -/
theorem componentLegShuffle_orderedBlockInversionCount_mod_two_eq_external
    (blockOrder :
      d.vertexGraph.componentPartition.parts ≃
        Fin (Fintype.card d.vertexGraph.componentPartition.parts)) :
    d.componentLegShuffle.orderedBlockInversionCount blockOrder % 2 =
      d.componentExternalShuffle.orderedBlockInversionCount blockOrder % 2 := by
  classical
  let e (B : d.vertexGraph.componentPartition.parts) :
      (Fin (2 * d.externalPairCount B) ⊕ (Σ _ : ↥(rightSubtypeSector B.1), Fin (2 * r))) ≃
        Fin (2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B)) :=
    (Equiv.sumCongr (Equiv.refl (Fin (2 * d.externalPairCount B)))
      (Equiv.sigmaEquivProd (↥(rightSubtypeSector B.1)) (Fin (2 * r)))).trans
      (FiniteIndex.singletonBlockEquiv (r := r) (d.externalPairCount B) (rightSubtypeSector B.1)).symm
  refine ShuffleTo.orderedBlockInversionCount_modEq_of_dvd_card
    (ι := ↥d.vertexGraph.componentPartition.parts)
    (size := fun B => 2 * (r * (rightSubtypeSector B.1).card + d.externalPairCount B))
    (ext := fun B => 2 * d.externalPairCount B)
    (V := fun B => ↥(rightSubtypeSector B.1)) (L := fun _ _ => Fin (2 * r))
    (n := 2) d.componentLegShuffle d.componentExternalShuffle blockOrder e
    (fun _ _ => by simpa using even_two_mul r) ?_ ?_
  · intro B C _ p q
    change d.componentLegShuffle.toEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
      d.componentLegShuffle.toEquiv ⟨B, FiniteIndex.singletonIndex (r := r) _ _ p⟩ ↔ _
    simp only [d.componentLegShuffle_singletonIndex, Fin.lt_def, FiniteIndex.singletonIndex_val]
    rfl
  · intro B C hBC v p t x
    obtain ⟨q | ⟨w, q⟩, rfl⟩ := (e C).surjective x
    · change d.componentLegShuffle.toEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
        d.componentLegShuffle.toEquiv ⟨B, FiniteIndex.blockIndex (r := r) v p⟩ ↔
        d.componentLegShuffle.toEquiv ⟨C, FiniteIndex.singletonIndex (r := r) _ _ q⟩ <
        d.componentLegShuffle.toEquiv ⟨B, FiniteIndex.blockIndex (r := r) v t⟩
      simp only [d.componentLegShuffle_singletonIndex, d.componentLegShuffle_blockIndex,
        FiniteIndex.singletonIndex_lt_blockIndex]
    change d.componentLegShuffle.toEquiv ⟨C, FiniteIndex.blockIndex (r := r) w q⟩ <
      d.componentLegShuffle.toEquiv ⟨B, FiniteIndex.blockIndex (r := r) v p⟩ ↔
      d.componentLegShuffle.toEquiv ⟨C, FiniteIndex.blockIndex (r := r) w q⟩ <
      d.componentLegShuffle.toEquiv ⟨B, FiniteIndex.blockIndex (r := r) v t⟩
    -- Distinct components cannot share an ambient vertex, so the local leg tie-break drops out.
    have hne : w.1 ≠ v.1 := by
      intro h
      let x : ↥S := ⟨v.1, rightSubtypeSector_subset B.1 v.2⟩
      exact hBC (Subtype.ext (d.vertexGraph.componentPartition.eq_of_mem_parts B.2 C.2
        ((mem_rightSubtypeSector_subtype B.1 x).1 v.2)
        ((mem_rightSubtypeSector_subtype C.1 x).1 (h ▸ w.2))))
    simp only [d.componentLegShuffle_blockIndex, FiniteIndex.blockIndex_lt_iff,
      Subtype.mk.injEq, hne, false_and, or_false]

end Combinatorics.VertexDiagram.EvenBlocks

namespace Combinatorics

variable {r E N : ℕ}

/-- Canonical increasing external source slots, grouped by a partition into
independent even-sized blocks. -/
noncomputable def ComponentAssembly.sourceEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    Fin (2 * E) ≃
      Σ B : π.parts,
        Fin (2 * B.1.halfCard (heven B)) := by
  classical
  refine ((Equiv.subtypeUnivEquiv
    (fun e : Fin (2 * E) => Finset.mem_univ e)).symm.trans
      π.equivSigmaParts).trans ?_
  exact Equiv.sigmaCongrRight fun B => (B.1.evenOrderIso (heven B)).symm.toEquiv

/-- Any assignment of interaction vertices to external blocks partitions
the interaction sector exactly, including empty local interaction sectors. -/
private noncomputable def ComponentAssembly.interactionEquiv
    {ι : Type*} {size : ι → ℕ}
    (σ : ShuffleTo size N) (S : Finset (Fin N)) :
    ↥S ≃ Σ B : ι, ↥(S ∩ σ.blockSlotSet B) := by
  classical
  exact Combinatorics.equivSigmaSubfinsets S
    (fun v : ↥S => σ.owner v.1) (fun B => S ∩ σ.blockSlotSet B)
    (fun _ _ hv => (Finset.mem_inter.mp hv).1)
    (fun B v => by
      simp only [Finset.mem_inter, σ.mem_blockSlotSet, v.2, true_and])

section

variable (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card)
    {size : π.parts → ℕ} (σ : ShuffleTo size N)

/-- Assign each incident leg to its local diagram. -/
noncomputable def ComponentAssembly.legEquiv (S : Finset (Fin N)) :
    FiniteIndex.BlockLeg r E S ≃ Σ B : π.parts,
      FiniteIndex.BlockLeg r (B.1.halfCard (heven B)) (S ∩ σ.blockSlotSet B) :=
  FiniteIndex.singletonBlockFamilyEquiv (r := r) (ComponentAssembly.sourceEquiv π heven)
    (ComponentAssembly.interactionEquiv σ S)

/-- The exact vertex analogue of `legEquiv`. Both source insertions
and ambient interaction vertices are assigned to the same independent
external block as their incident legs. -/
private noncomputable def ComponentAssembly.vertexEquiv (S : Finset (Fin N)) :
    (Fin (2 * E) ⊕ ↥S) ≃
      Σ B : π.parts,
        (Fin (2 * B.1.halfCard (heven B)) ⊕ ↥(S ∩ σ.blockSlotSet B)) :=
  FiniteIndex.singletonBlockFamilyVertexEquiv (ComponentAssembly.sourceEquiv π heven)
    (ComponentAssembly.interactionEquiv σ S)

/-- The first coordinate is the external block owner, independently of local order. -/
private theorem ComponentAssembly.vertexEquiv_fst (S : Finset (Fin N)) (v : (Fin (2 * E) ⊕ ↥S)) :
    (ComponentAssembly.vertexEquiv π heven σ S v).1 =
      π.extendPart (fun v : ↥S => σ.owner v.1) v := by
  cases v <;> rfl

section

variable {ExternalLabel InternalLabel : Type*} (S : Finset (Fin N))
    (F : ∀ B : π.parts,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.halfCard (heven B)) N (S ∩ σ.blockSlotSet B))

/-- Assemble the labelled diagrams using the disjoint union of their pairings
in the canonical leg coordinates. -/
noncomputable def ComponentAssembly.assembleDiagram :
    VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S :=
  ⟨((fun i => (F (ComponentAssembly.sourceEquiv π heven i).1).externalLabel
      (ComponentAssembly.sourceEquiv π heven i).2),
    (fun v => (F (ComponentAssembly.interactionEquiv σ S v).1).vertexLabel
      (ComponentAssembly.interactionEquiv σ S v).2)),
    (PairingOn.sigmaFiberEquiv (ComponentAssembly.legEquiv (r := r) π heven σ S)
      (fun B => (F B).2)).1⟩

/-- The local graphs are preconnected exactly when assembly recovers the prescribed partition. -/
theorem ComponentAssembly.preconnected_iff_componentPartition_assembleDiagram :
    (∀ B, (F B).vertexGraph.Preconnected) ↔
    (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      Finpartition.fibers (π.extendPart (fun v : ↥S => σ.owner v.1)) := by
  simp only [SimpleGraph.componentPartition, Finpartition.fibers_eq_iff, SimpleGraph.ConnectedComponent.eq]
  simpa only [ComponentAssembly.vertexEquiv_fst] using!
    PairingOn.vertexGraph_sigmaCongrRight_transport_preconnected_iff
      (fun B => (F B).2) (ComponentAssembly.legEquiv (r := r) π heven σ S)
      (ComponentAssembly.vertexEquiv π heven σ S)
      Sigma.fst (fun _ => Sigma.fst)
      (FiniteIndex.singletonBlockFamilyVertexEquiv_vertex (r := r)
        (ComponentAssembly.sourceEquiv π heven) (ComponentAssembly.interactionEquiv σ S))

/-- The assembled external field labels are exactly the independently
specified block labels in their canonical increasing source order. -/
@[simp]
theorem ComponentAssembly.assembleDiagram_externalLabel
    (B : π.parts)
    (i : Fin (2 * B.1.halfCard (heven B))) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).externalLabel
        ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩) = (F B).externalLabel i :=
  congrArg (fun p : Σ B : π.parts, Fin (2 * B.1.halfCard (heven B)) => (F p.1).externalLabel p.2)
    ((ComponentAssembly.sourceEquiv π heven).apply_symm_apply ⟨B, i⟩)

/-- The assembled interaction labels are exactly the independently
specified block labels, at their original ambient interaction vertices. -/
@[simp]
theorem ComponentAssembly.assembleDiagram_vertexLabel
    (B : π.parts) (v : ↥(S ∩ σ.blockSlotSet B)) :
    ((ComponentAssembly.assembleDiagram π heven σ) S F).vertexLabel
        (((ComponentAssembly.interactionEquiv σ) S).symm ⟨B, v⟩) = (F B).vertexLabel v :=
  congrArg (fun p : Σ B : π.parts, ↥(S ∩ σ.blockSlotSet B) => (F p.1).vertexLabel p.2)
    ((ComponentAssembly.interactionEquiv σ S).apply_symm_apply ⟨B, v⟩)

end

section

variable {ExternalLabel InternalLabel M : Type*}
    (w : ∀ A : Finset (Fin (2 * E)), ∀ h : Even A.card, ∀ T : Finset (Fin N),
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A.halfCard h) N T → M)

private theorem ComponentAssembly.weight_congr
    {A A' : Finset (Fin (2 * E))} {T T' : Finset (Fin N)}
    (h : Even A.card) (h' : Even A'.card)
    (x : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A.halfCard h) N T)
    (y : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A'.halfCard h') N T')
    (ha : A = A') (ht : T = T')
    (he : ∀ i, x.externalLabel ((finCongr (congrArg (2 * ·) (Finset.halfCard_congr h h' ha))).symm i) =
      y.externalLabel i)
    (hv : ∀ v : ↥T', x.vertexLabel ⟨v.1, ht.symm ▸ v.2⟩ = y.vertexLabel v)
    {L : Type*} (P : PairingOn L)
    (f : FiniteIndex.BlockLeg r (A.halfCard h) T → L)
    (g : FiniteIndex.BlockLeg r (A'.halfCard h') T' → L)
    (inj : Function.Injective g)
    (hf : ∀ p, f (x.2.val p) = P.val (f p))
    (hg : ∀ p, g (y.2.val p) = P.val (g p))
    (hl : ∀ i l, f ⟨.inl ((finCongr (congrArg (2 * ·) (Finset.halfCard_congr h h' ha))).symm i), l⟩ =
      g ⟨.inl i, l⟩)
    (hr : ∀ (v : ↥T') l, f ⟨.inr ⟨v.1, ht.symm ▸ v.2⟩, l⟩ = g ⟨.inr v, l⟩) :
    w A h T x = w A' h' T' y := by
  subst A' T'
  have hfg : f = g := by
    funext p
    rcases p with ⟨i | v, l⟩
    · exact hl i l
    · exact hr v l
  subst f
  have hp : x.2 = y.2 := Subtype.ext (Equiv.ext fun p => inj ((hf p).trans (hg p).symm))
  rw [VertexDiagram.EvenBlocks.ext (funext he) (funext hv) hp]

/-- Restricting an assembled diagram to the component over an external block recovers
the labelled local diagram in standard slot order. Any evaluation depending on the
external sector and the standardized diagram is preserved, including for empty slots. -/
theorem ComponentAssembly.restrictComponent_assembleDiagram
    (eval : ∀ A : Finset (Fin (2 * E)), ∀ h : Even A.card, ∀ m : ℕ,
      VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (A.halfCard h) m Finset.univ → M)
    (S : Finset (Fin N))
    (F : ∀ B : π.parts, VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
      (B.1.halfCard (heven B)) N (S ∩ σ.blockSlotSet B))
    (hpart : (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition =
      Finpartition.fibers (π.extendPart (fun v : ↥S => σ.owner v.1)))
    (C : (ComponentAssembly.assembleDiagram π heven σ S F).vertexGraph.componentPartition.parts)
    (B : π.parts) (hB : C.1.toLeft = B.1)
    {m : ℕ} (hm : (S ∩ σ.blockSlotSet B).card = m) :
    let d := ComponentAssembly.assembleDiagram π heven σ S F
    eval C.1.toLeft (d.externalSector_card_even C) (rightSubtypeSector C.1).card
        (VertexDiagram.EvenBlocks.slotCongrEquiv (standardSlotEquiv _ rfl) (d.restrictComponent C)) =
      eval B.1 (heven B) m (VertexDiagram.EvenBlocks.slotCongrEquiv (standardSlotEquiv _ hm) (F B)) := by
  classical
  subst m
  let d := ComponentAssembly.assembleDiagram π heven σ S F
  have hsector : rightSubtypeSector C.1 = S ∩ σ.blockSlotSet B := by
    rw [rightSubtypeSector_eq_filter C.1 (fun v => σ.owner v = B)
      (fun v => π.mem_iff_extendPart _ d.vertexGraph.componentPartition hpart C B hB (.inr v))]
    ext v
    simp only [Finset.mem_filter, Finset.mem_inter, σ.mem_blockSlotSet]
  refine ComponentAssembly.weight_congr
    (fun A h T x => eval A h T.card (VertexDiagram.EvenBlocks.slotCongrEquiv (standardSlotEquiv T rfl) x))
    (d.externalSector_card_even C) (heven B)
    (d.restrictComponent C) (F B) hB hsector ?_ ?_ d.2
    (fun p => d.componentLegEquiv.symm ⟨C, p⟩)
    (fun p => (ComponentAssembly.legEquiv (r := r) π heven σ S).symm ⟨B, p⟩)
    ?_ (d.restrictComponent_partner C) ?_ ?_ ?_
  · intro i
    exact (Finset.restrictEvenOrder_eq_of_eq d.externalLabel (d.externalSector_card_even C)
      (heven B) hB i).trans (ComponentAssembly.assembleDiagram_externalLabel π heven σ S F B i)
  · exact ComponentAssembly.assembleDiagram_vertexLabel π heven σ S F B
  · intro p q hp
    exact eq_of_heq (Sigma.mk.inj ((ComponentAssembly.legEquiv (r := r) π heven σ S).symm.injective hp)).2
  · intro p
    let e := ComponentAssembly.legEquiv (r := r) π heven σ S
    change e.symm ⟨B, (F B).2.val p⟩ =
      ((PairingOn.sigmaCongrRight fun B => (F B).2).transport e).val (e.symm ⟨B, p⟩)
    rw [PairingOn.transport_partner, Equiv.apply_symm_apply]
    rfl
  · intro i l
    exact congrArg (fun j => (⟨.inl j, (0 : Fin 1)⟩ : FiniteIndex.BlockLeg r E S))
      (Finset.restrictEvenOrder_eq_of_eq id (d.externalSector_card_even C) (heven B) hB i)
  · intro v l
    rfl

end

/-- Connected independent labelled blocks over all ambient interaction
slots. Every block contains an external vertex, so the assembled
diagram has no disconnected vacuum component. -/
abbrev ComponentAssembly.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*} :=
  ∀ B : π.parts,
    {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
        (B.1.halfCard (heven B)) N
        ((Finset.univ : Finset (Fin N)) ∩ σ.blockSlotSet B) //
      d.vertexGraph.Connected}

/-- Replace the slots assigned to each block by their increasing ranks. Only
the number of slots remains in the type of the connected local diagram. -/
noncomputable def ComponentAssembly.standardizeBlocks {ExternalLabel InternalLabel : Type*} :
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
      (InternalLabel := InternalLabel) π heven σ ≃
    (∀ B : π.parts, {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
      (B.1.halfCard (heven B)) (size B) Finset.univ // d.vertexGraph.Connected}) :=
  Equiv.piCongrRight fun B =>
    let e := standardSlotEquiv ((Finset.univ : Finset (Fin N)) ∩ σ.blockSlotSet B)
      (m := size B) (by simp)
    Equiv.subtypeEquiv (VertexDiagram.EvenBlocks.slotCongrEquiv e)
      (fun d => (d.slotCongrVertexGraphIso e).connected_iff)

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
private noncomputable def ComponentAssembly.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*} :
    ComponentAssembly.ConnectedBlockFamily (r := r) (ExternalLabel := ExternalLabel)
          (InternalLabel := InternalLabel) π heven σ ≃
      {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
        d.vertexGraph.componentPartition =
          Finpartition.fibers (π.extendPart
            (fun v : ↥(Finset.univ : Finset (Fin N)) => σ.owner v.1))} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨ComponentAssembly.assembleDiagram π heven σ S (fun B => (F B).1),
      (ComponentAssembly.preconnected_iff_componentPartition_assembleDiagram π heven σ S
        (fun B => (F B).1)).mp (fun B => (F B).2.preconnected)⟩) ?_
  constructor
  · intro F G h
    have he : ComponentAssembly.assembleDiagram π heven σ S (fun B => (F B).1) =
        ComponentAssembly.assembleDiagram π heven σ S (fun B => (G B).1) := congrArg Subtype.val h
    funext B
    apply Subtype.ext
    apply VertexDiagram.EvenBlocks.ext
    · funext i
      simpa only [ComponentAssembly.assembleDiagram_externalLabel] using
        congrArg (fun d => d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)) he
    · funext v
      simpa only [ComponentAssembly.assembleDiagram_vertexLabel] using
        congrArg (fun d => d.vertexLabel ((ComponentAssembly.interactionEquiv σ S).symm ⟨B, v⟩)) he
    · have hp := congrArg (fun d => d.2) he
      exact congrFun ((PairingOn.sigmaFiberEquiv
        (ComponentAssembly.legEquiv (r := r) π heven σ S)).injective
        (a₁ := fun C => (F C).1.2) (a₂ := fun C => (G C).1.2) (Subtype.ext hp)) B
  · rintro ⟨d, hlayout⟩
    let e := ComponentAssembly.legEquiv (r := r) π heven σ S
    have hP (p) : (e (d.2.val p)).1 = (e p).1 := by
      have hp := d.vertexGraph.componentPartition.mem_part (Finset.mem_univ p.1)
      rw [← d.2.componentPart_partner Sigma.fst (G := d.vertexGraph) rfl p, hlayout,
        Finpartition.mem_fibers_part, ← ComponentAssembly.vertexEquiv_fst π heven σ,
        ← ComponentAssembly.vertexEquiv_fst π heven σ] at hp
      simpa only [ComponentAssembly.vertexEquiv, e, ComponentAssembly.legEquiv,
        FiniteIndex.singletonBlockFamilyVertexEquiv_vertex] using hp
    let P := (PairingOn.sigmaFiberEquiv e).symm ⟨d.2, hP⟩
    let F (B : π.parts) :
        VertexDiagram.EvenBlocks r ExternalLabel InternalLabel (B.1.halfCard (heven B)) N
          (S ∩ σ.blockSlotSet B) :=
      ⟨((fun i => d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm ⟨B, i⟩)),
        (fun v => d.vertexLabel ((ComponentAssembly.interactionEquiv σ S).symm ⟨B, v⟩))),
        P B⟩
    have hRound : (ComponentAssembly.assembleDiagram π heven σ) S F = d := by
      apply VertexDiagram.EvenBlocks.ext
      · funext i
        exact congrArg d.externalLabel ((ComponentAssembly.sourceEquiv π heven).symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel (((ComponentAssembly.interactionEquiv σ) S).symm_apply_apply v)
      · exact congrArg Subtype.val ((PairingOn.sigmaFiberEquiv e).apply_symm_apply ⟨d.2, hP⟩)
    refine ⟨fun B => ⟨F B, ?_⟩, Subtype.ext hRound⟩
    obtain ⟨v, hv⟩ := π.nonempty_of_mem_parts B.2
    letI : Nonempty (Fin (2 * B.1.halfCard (heven B))) :=
      ⟨(B.1.evenOrderIso (heven B)).symm ⟨v, hv⟩⟩
    refine ⟨?_⟩
    apply (ComponentAssembly.preconnected_iff_componentPartition_assembleDiagram π heven σ S F).mpr _ B
    rw [hRound]
    exact hlayout

end

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one connected local labelled
diagram on standard slots for each block. This includes empty interaction fibers. -/
noncomputable def ComponentAssembly.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)} //
      d.1.vertexGraph.componentPartitionAlong Sum.inl = π} ≃
      Σ size : ↥((Finset.univ : Finset π.parts).piAntidiag N),
        ShuffleTo size.1 N ×
          (∀ B : π.parts, {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel
            (B.1.halfCard (heven B)) (size.1 B) Finset.univ // d.vertexGraph.Connected}) := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S //
    Function.Surjective (d.vertexGraph.connectedComponentMk ∘ Sum.inl)}
  let P := {d : V // d.1.vertexGraph.componentPartitionAlong Sum.inl = π}
  let e := ownerSizeShuffleEquiv (ι := π.parts) (total := N)
  let reindex (d : P) : d.1.1.vertexGraph.componentPartition.parts ≃ π.parts :=
    (Finpartition.fiberPartsEquivAlong d.1.1.vertexGraph.connectedComponentMk Sum.inl (fun {_} _ => d.1.2 _)).trans
      (Equiv.subtypeEquivRight (fun _ => by
        rw [show Finpartition.fibers (d.1.1.vertexGraph.connectedComponentMk ∘ Sum.inl) = π from d.2]))
  let zOf (d : P) := e fun i => reindex d
    (d.1.1.vertexGraph.connectedComponentMk (.inr ⟨i, Finset.mem_univ i⟩)).toPart
  let layout (z : Σ size : π.parts → ℕ, ShuffleTo size N)
      (d : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N S) :=
    d.vertexGraph.componentPartition = Finpartition.fibers (π.extendPart (fun v : ↥S => z.2.owner v.1))
  have layout_iff (z) (d : P) : zOf d = z ↔ layout z d.1.1 := by
    unfold zOf layout
    rw [← e.eq_symm_apply, funext_iff]
    refine Iff.trans ?_ (π.fibers_eq_extendPart_iff (fun v : ↥S => z.2.owner v.1)
      d.1.1.vertexGraph.connectedComponentMk).symm
    have project (v : ↥S) :
        (reindex d (d.1.1.vertexGraph.connectedComponentMk (.inr v)).toPart).val =
          (d.1.1.vertexGraph.componentPartition.part (.inr v)).toLeft :=
      Finpartition.fiberPartsEquivAlong_inl d.1.1.vertexGraph.connectedComponentMk (fun {_} _ => d.1.2 _)
        (d.1.1.vertexGraph.connectedComponentMk (.inr v)).toPart
    exact ⟨fun h => ⟨d.2, fun v => (project v).symm.trans (congrArg Subtype.val (h v.1))⟩,
      fun h i => Subtype.ext ((project ⟨i, Finset.mem_univ i⟩).trans (h.2 _))⟩
  let fiberEquiv (z) : {d : P // zOf d = z} ≃ Subtype (layout z) :=
    (Equiv.subtypeEquivRight (layout_iff z)).trans <|
      (Equiv.subtypeSubtypeEquivSubtype (q := fun d : V => layout z d.1)
        (fun {d} h => ((π.fibers_eq_extendPart_iff _ d.1.vertexGraph.connectedComponentMk).mp h).1)).trans <|
      Equiv.subtypeSubtypeEquivSubtype
        (fun {_} => surjective_componentMk_inl_of_extendPart π _ _)
  refine (Equiv.sigmaFiberEquiv zOf).symm.trans ((Equiv.sigmaCongrRight fun z =>
    (fiberEquiv z).trans ((ComponentAssembly.connectedBlockFamilyEquivFiber
      (r := r) (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel) π heven z.2).symm.trans
        (ComponentAssembly.standardizeBlocks π heven z.2))).trans ?_)
  exact
    { toFun := fun z =>
        ⟨⟨z.1.1, Finset.mem_piAntidiag.mpr
          ⟨ShuffleTo.nonempty_iff_sum.mp ⟨z.1.2⟩, fun _ _ => Finset.mem_univ _⟩⟩,
          z.1.2, z.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2.1⟩, z.2.2⟩
      left_inv := by rintro ⟨⟨s, τ⟩, F⟩; rfl
      right_inv := by rintro ⟨⟨s, hs⟩, τ, F⟩; rfl }

end Combinatorics
