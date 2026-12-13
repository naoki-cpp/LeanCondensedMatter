import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.BlockConnectivity
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.InteractionOrder

set_option linter.style.header false

/-!
# Connected external-insertion diagram assemblies and finite sums

Connected-block family equivalences and the fixed external-partition
bijection with interaction-size vectors and owner shuffles.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {E N : ℕ}

/-- Connected independent labelled blocks over all ambient interaction
slots. Every block is required to be preconnected, so the assembled
diagram has no disconnected vacuum component. -/
abbrev ExternalInsertionBlockLayout.ConnectedBlockFamily
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) :=
  ∀ B : layout.partition.parts,
    {d : ExternalInsertionDiagram ExternalLabel InternalLabel
        ((B : Finset (Fin (2 * E))).card / 2) N
        (layout.interactionBlock (Finset.univ : Finset (Fin N)) B) //
      d.vertexGraph.Preconnected}

/-- The independent families of a fixed layout enumerate precisely the
physical vacuum-free diagrams with that full vertex partition. -/
noncomputable def ExternalInsertionBlockLayout.connectedBlockFamilyEquivFiber
    {ExternalLabel InternalLabel : Type*}
    (layout : ExternalInsertionBlockLayout E N) :
    layout.ConnectedBlockFamily (ExternalLabel := ExternalLabel)
        (InternalLabel := InternalLabel) ≃
      {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) // HasNoVacuumComponent d.vertexGraph} //
        d.1.vertexGraph.componentPartition = layout.vertexPartition Finset.univ} := by
  classical
  let S : Finset (Fin N) := Finset.univ
  refine Equiv.ofBijective
    (fun F => ⟨⟨layout.assembleDiagram S (fun B => (F B).1),
      layout.hasNoVacuumComponent_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)⟩,
      layout.componentPartition_assembleDiagram S (fun B => (F B).1) (fun B => (F B).2)⟩) ?_
  constructor
  · intro F G h
    have hd :
        layout.assembleDiagram S (fun B => (F B).1) =
          layout.assembleDiagram S (fun B => (G B).1) :=
      congrArg (fun d => d.1.1) h
    have hf := layout.assembleDiagram_injective S hd
    funext B
    exact Subtype.ext (congrFun hf B)
  · rintro ⟨⟨d, hVac⟩, hlayout⟩
    have hreach (u v : ExternalInsertionVertex E S) :
        d.vertexGraph.Reachable u v ↔
          (layout.vertexEquiv S u).1 = (layout.vertexEquiv S v).1 := by
      rw [← d.vertexGraph.mem_componentBlock v u]
      change u ∈ d.vertexGraph.componentPartition.part v ↔ _
      rw [hlayout, layout.mem_vertexPartition_part, eq_comm]
    have hblock (p : Fin (2 * (2 * S.card + E))) :
        (layout.legEquiv S (d.pairing.partner p)).1 = (layout.legEquiv S p).1 := by
      rw [← congrArg Sigma.fst (layout.vertexEquiv_vertexOfLeg S (d.pairing.partner p)),
        ← congrArg Sigma.fst (layout.vertexEquiv_vertexOfLeg S p)]
      exact (hreach _ _).mp
        (d.pairing.vertexGraph_reachable_partner (externalInsertionVertexOfLeg (E := E)) p)
    let Q := d.pairing.transport (layout.legEquiv S).symm
    have hQ (x : Σ B : layout.partition.parts,
        Fin (2 * (2 * (layout.interactionBlock S B).card + B.1.card / 2))) :
        (Q.partner x).1 = x.1 := by
      have hx := hblock ((layout.legEquiv S).symm x)
      simpa only [Q, PairingOn.transport_partner, Equiv.symm_symm,
        Equiv.apply_symm_apply] using hx
    let F (B : layout.partition.parts) :
        ExternalInsertionDiagram ExternalLabel InternalLabel (B.1.card / 2) N
          (layout.interactionBlock S B) :=
      { externalLabel := fun i => d.externalLabel (layout.sourceEquiv.symm ⟨B, i⟩)
        vertexLabel := fun v => d.vertexLabel ((layout.interactionEquiv S).symm ⟨B, v⟩)
        pairing := Q.sigmaFiberPairing hQ B }
    have hRound : layout.assembleDiagram S F = d := by
      apply ExternalInsertionDiagram.ext
      · funext i
        exact congrArg d.externalLabel (layout.sourceEquiv.symm_apply_apply i)
      · funext v
        exact congrArg d.vertexLabel ((layout.interactionEquiv S).symm_apply_apply v)
      · change (PairingOn.sigmaCongrRight (Q.sigmaFiberPairing hQ)).transport
          (layout.legEquiv S) = d.pairing
        rw [PairingOn.sigmaCongrRight_sigmaFiberPairing]
        exact (PairingOn.transportEquiv (layout.legEquiv S)).apply_symm_apply d.pairing
    refine ⟨fun B => ⟨F B, ?_⟩, ?_⟩
    · intro u v
      let f := fun w : ExternalInsertionVertex (B.1.card / 2)
          (layout.interactionBlock S B) => (layout.vertexEquiv S).symm ⟨B, w⟩
      have hf : Function.Injective f := by
        intro a b h
        exact eq_of_heq (Sigma.mk.inj_iff.mp ((layout.vertexEquiv S).symm.injective h)).2
      have hAdj (a b : ExternalInsertionVertex (B.1.card / 2)
          (layout.interactionBlock S B)) :
          d.vertexGraph.Adj (f a) (f b) ↔ (F B).vertexGraph.Adj a b := by
        have h : (layout.assembleDiagram S F).vertexGraph.Adj (f a) (f b) ↔
            (F B).vertexGraph.Adj a b := (layout.blockGraphEmbedding S F B).map_adj_iff
        rw [hRound] at h
        exact h
      apply SimpleGraph.reachable_of_closed_image f hf (fun a b h => (hAdj a b).mp h)
      · intro a z haz
        have hz := (hreach (f a) z).mp haz.reachable
        obtain ⟨⟨C, w⟩, rfl⟩ := (layout.vertexEquiv S).symm.surjective z
        simp only [f, Equiv.apply_symm_apply] at hz
        change B = C at hz
        subst C
        exact ⟨w, rfl⟩
      · apply (hreach (f u) (f v)).mpr
        simp only [f, Equiv.apply_symm_apply]
    · exact Subtype.ext (Subtype.ext hRound)

/-- A prescribed external partition determines every physical block
layout uniquely once the owner of each ambient interaction vertex is
fixed. The external parity witnesses are propositions, not additional
diagram data. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionOwnerEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {layout : ExternalInsertionBlockLayout E N // layout.partition = π} ≃
      (Fin N → π.parts) where
  toFun x := by
    rcases x with ⟨⟨partition, even, owner⟩, hp⟩
    cases hp
    exact owner
  invFun owner :=
    ⟨⟨π, heven, owner⟩, rfl⟩
  left_inv x := by
    obtain ⟨⟨partition, even, owner⟩, hp⟩ := x
    cases hp
    rfl
  right_inv owner := by
    rfl

/-- For a **fixed physical external-source partition**, layouts of all
ambient interaction vertices are in exact bijection with a variable
family of local vertex cardinalities and the shuffle interleaving those
vertices. This is the owner/shuffle reindexing required to upgrade the
genuine local Dyson shuffle-orbit factorization to a coefficientwise
partition identity.

The map is bijective even when some connected external blocks have no
interaction vertices, and counts no additional internal permutations. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {layout : ExternalInsertionBlockLayout E N // layout.partition = π} ≃
      Σ size : π.parts → ℕ, FamilySlotShuffleTo size N := by
  classical
  exact (ExternalInsertionBlockLayout.fixedPartitionOwnerEquiv π heven).trans
    (ownerSizeShuffleEquiv (ι := π.parts) (total := N))

/-- Every actual vacuum-free physical Wick diagram with the specified
external-component partition is uniquely represented by (i) the local
interaction cardinality of each external block, (ii) an order-preserving
shuffle of those local slots, and (iii) one preconnected local labelled
diagram for each block. This includes empty interaction fibers. -/
noncomputable def ExternalInsertionBlockLayout.fixedPartitionPhysicalSizeShuffleEquiv
    {ExternalLabel InternalLabel : Type*}
    (π : Finpartition (Finset.univ : Finset (Fin (2 * E))))
    (heven : ∀ B : π.parts, Even (B : Finset (Fin (2 * E))).card) :
    {d : {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N
          (Finset.univ : Finset (Fin N)) //
          HasNoVacuumComponent d.vertexGraph} //
      externalComponentPartition d.1.vertexGraph = π} ≃
      Σ data : (Σ size : π.parts → ℕ, FamilySlotShuffleTo size N),
        (((ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv (E := E) (N := N) π heven).symm data).1).ConnectedBlockFamily (ExternalLabel := ExternalLabel)
            (InternalLabel := InternalLabel) := by
  classical
  let S : Finset (Fin N) := Finset.univ
  let V := {d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S //
    HasNoVacuumComponent d.vertexGraph}
  let P := {d : V // externalComponentPartition d.1.vertexGraph = π}
  let e := ExternalInsertionBlockLayout.fixedPartitionSizeShuffleEquiv (N := N) π heven
  let L (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) := (e.symm z).1
  let layoutOf (d : P) :
      {layout : ExternalInsertionBlockLayout E N // layout.partition = π} :=
    ⟨d.1.1.externalBlockLayout d.1.2, d.2⟩
  let zOf (d : P) := e (layoutOf d)
  let fiberEquiv (z : Σ size : π.parts → ℕ, FamilySlotShuffleTo size N) :
      {d : P // zOf d = z} ≃
        {v : V // v.1.vertexGraph.componentPartition = (L z).vertexPartition S} :=
    { toFun := fun d => ⟨d.1.1, by
        have h := congrArg (fun y => (e.symm y).1) d.2
        have hh : d.1.1.1.externalBlockLayout d.1.1.2 = L z := by
          simpa only [zOf, e.symm_apply_apply, layoutOf, L] using h
        exact (d.1.1.1.externalBlockLayout_vertexPartition d.1.1.2).symm.trans
          (congrArg (fun layout : ExternalInsertionBlockLayout E N => layout.vertexPartition S) hh)⟩
      invFun := fun v => by
        have hh : v.1.1.externalBlockLayout v.1.2 = L z :=
          ExternalInsertionBlockLayout.vertexPartition_injective
            ((v.1.1.externalBlockLayout_vertexPartition v.1.2).trans v.2)
        refine ⟨⟨v.1,
          (congrArg ExternalInsertionBlockLayout.partition hh).trans (e.symm z).2⟩, ?_⟩
        apply e.symm.injective
        rw [show zOf _ = e (layoutOf _) from rfl, e.symm_apply_apply]
        exact Subtype.ext hh
      left_inv := fun d => Subtype.ext (Subtype.ext rfl)
      right_inv := fun v => Subtype.ext rfl }
  exact (Equiv.sigmaFiberEquiv zOf).symm.trans
    (Equiv.sigmaCongrRight fun z => (fiberEquiv z).trans
      ((L z).connectedBlockFamilyEquivFiber
        (ExternalLabel := ExternalLabel) (InternalLabel := InternalLabel)).symm)

end Common
end SecondQuantization
