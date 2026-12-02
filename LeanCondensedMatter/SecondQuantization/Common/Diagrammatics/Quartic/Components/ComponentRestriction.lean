import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Connected

set_option linter.style.header false

/-!
# Restricting a labelled quartic diagram to one connected component

The restriction construction depends only on the pairing-induced vertex graph and quartic leg
indexing. It is independent of the vertex-label type and particle statistics.

Partner-invariant pairing restriction is owned by `Combinatorics.PerfectPairing.Restriction`; this
module supplies the component predicate, its leg reindexing, and compatibility of restricted vertex
labels with ambient labels. Connectedness and reassembly are developed separately.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- A leg belongs to block `B` when the connected component of its incident vertex is `B`.
For an actual part of `d.vertexGraph.componentPartitionOn`, this is equivalent to vertex membership in `B`. -/
def QuarticDiagram.legInBlock {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : Finset (Fin N)) (leg : Fin (2 * (2 * S.card))) : Prop :=
  d.vertexGraph.componentBlockOn (vertexOfLeg leg) = B

/-- A leg's partner stays inside the same component part. -/
theorem QuarticDiagram.legInBlock_partner_iff {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (leg : Fin (2 * (2 * S.card))) :
    d.legInBlock B leg ↔ d.legInBlock B (d.pairing.partner leg) := by
  unfold QuarticDiagram.legInBlock
  change
    (d.pairing.vertexGraph vertexOfLeg).componentBlockOn (vertexOfLeg leg) = B ↔
      (d.pairing.vertexGraph vertexOfLeg).componentBlockOn
        (vertexOfLeg (d.pairing.partner leg)) = B
  rw [d.pairing.vertexGraph_componentBlockOn_partner vertexOfLeg leg]

/-- The partner permutation restricted to legs belonging to component part `B`. -/
noncomputable def QuarticDiagram.restrictedPartner {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (B : Finset (Fin N)) :
    Equiv.Perm {leg : Fin (2 * (2 * S.card)) // d.legInBlock B leg} :=
  (d.pairing.restrict (d.legInBlock B) fun leg => d.legInBlock_partner_iff leg).partner

theorem QuarticDiagram.restrictedPartner_val {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) (B : Finset (Fin N))
    (leg : {leg : Fin (2 * (2 * S.card)) // d.legInBlock B leg}) :
    (d.restrictedPartner B leg : Fin (2 * (2 * S.card))) = d.pairing.partner leg := by
  simpa only [QuarticDiagram.restrictedPartner] using
    d.pairing.restrict_partner_val (d.legInBlock B)
      (fun i => d.legInBlock_partner_iff i) leg

/-- Reconstructing a flattened leg from its vertex and local leg is the identity. -/
theorem QuarticDiagram.legOfVertexLocal_vertexOfLeg_localLegOfLeg {S : Finset (Fin N)}
    (leg : Fin (2 * (2 * S.card))) :
    legOfVertexLocal (vertexOfLeg leg) (localLegOfLeg leg) = leg :=
  (quarticLegEquiv S).symm_apply_apply leg

/-- Reindex the legs belonging to `B` as the flattened legs of the restricted diagram. -/
noncomputable def QuarticDiagram.blockLegEquiv {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) :
    {leg : Fin (2 * (2 * S.card)) // d.legInBlock B leg} ≃ Fin (2 * (2 * B.card)) where
  toFun leg :=
    legOfVertexLocal
      (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S)) (q := (· ∈ B))
      (fun {_} hx => d.vertexGraph.componentPartitionOn.le hB hx)
        ⟨vertexOfLeg (leg : Fin (2 * (2 * S.card))),
          (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).mp leg.2⟩)
      (localLegOfLeg (leg : Fin (2 * (2 * S.card))))
  invFun leg' :=
    ⟨legOfVertexLocal
        (((Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S)) (q := (· ∈ B))
      (fun {_} hx => d.vertexGraph.componentPartitionOn.le hB hx)).symm
          (vertexOfLeg leg') : {v : ↥S // (v : Fin N) ∈ B}) : ↥S)
        (localLegOfLeg leg'),
      by
        unfold QuarticDiagram.legInBlock SimpleGraph.componentBlockOn
        rw [vertexOfLeg_legOfVertexLocal]
        apply (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).mpr
        exact (((Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S)) (q := (· ∈ B))
      (fun {_} hx => d.vertexGraph.componentPartitionOn.le hB hx)).symm (vertexOfLeg leg') :
            {v : ↥S // (v : Fin N) ∈ B})).2⟩
  left_inv leg := by
    apply Subtype.ext
    simp [Equiv.symm_apply_apply, QuarticDiagram.legOfVertexLocal_vertexOfLeg_localLegOfLeg]
  right_inv leg' := by
    simp [Equiv.apply_symm_apply, QuarticDiagram.legOfVertexLocal_vertexOfLeg_localLegOfLeg]

/-- `blockLegEquiv` preserves the vertex of each leg. -/
theorem QuarticDiagram.vertexOfLeg_blockLegEquiv {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (leg : {leg : Fin (2 * (2 * S.card)) // d.legInBlock B leg}) :
    vertexOfLeg (d.blockLegEquiv hB leg) =
      Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S)) (q := (· ∈ B))
      (fun {_} hx => d.vertexGraph.componentPartitionOn.le hB hx)
        ⟨vertexOfLeg (leg : Fin (2 * (2 * S.card))),
          (d.vertexGraph.componentPartitionOn.part_eq_iff_mem hB).mp leg.2⟩ :=
  vertexOfLeg_legOfVertexLocal _ _

/-- `blockLegEquiv` preserves the local leg index. -/
theorem QuarticDiagram.localLegOfLeg_blockLegEquiv {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (leg : {leg : Fin (2 * (2 * S.card)) // d.legInBlock B leg}) :
    localLegOfLeg (d.blockLegEquiv hB leg) =
      localLegOfLeg (leg : Fin (2 * (2 * S.card))) :=
  localLegOfLeg_legOfVertexLocal _ _

/-- The pairing induced on the legs of component part `B`. -/
noncomputable def QuarticDiagram.restrictedPairing {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) :
    Combinatorics.Pairing (2 * B.card) :=
  d.pairing.restrictAlongEquiv (d.legInBlock B)
    (fun leg => d.legInBlock_partner_iff leg) (d.blockLegEquiv hB)

/-- The restricted pairing agrees with the original partner under `blockLegEquiv`. -/
theorem QuarticDiagram.restrictedPairing_partner_blockLegEquiv {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (leg : {leg : Fin (2 * (2 * S.card)) // d.legInBlock B leg}) :
    (d.restrictedPairing hB).partner (d.blockLegEquiv hB leg) =
      d.blockLegEquiv hB (d.restrictedPartner B leg) := by
  simpa only [QuarticDiagram.restrictedPairing, QuarticDiagram.restrictedPartner] using
    d.pairing.restrictAlongEquiv_partner (d.legInBlock B)
      (fun i => d.legInBlock_partner_iff i) (d.blockLegEquiv hB) leg

/-- Restrict `d` to the connected-component part `B`. -/
noncomputable def QuarticDiagram.restrictComponent {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts) : QuarticDiagram Label N B where
  vertexLabel v :=
    d.vertexLabel ((Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S)) (q := (· ∈ B))
      (fun {_} hx => d.vertexGraph.componentPartitionOn.le hB hx)).symm v).1
  pairing := d.restrictedPairing hB

/-- The label of a restricted vertex agrees with the ambient label under the partition's
`equivSigmaParts` inclusion. -/
@[simp]
theorem QuarticDiagram.restrictComponent_vertexLabel_equivSigmaParts
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S)
    (B : d.vertexGraph.componentPartitionOn.parts) (v : ↥(B : Finset (Fin N))) :
    (d.restrictComponent B.2).vertexLabel v =
      d.vertexLabel (d.vertexGraph.componentPartitionOn.equivSigmaParts.symm ⟨B, v⟩) := by
  apply congrArg d.vertexLabel
  apply Subtype.ext
  rfl

/-- Restriction is independent of the choice of flattened or dependent leg
coordinates. -/
theorem quarticDiagramEquivVertexDiagram_restrictComponent {S : Finset (Fin N)}
    (d : QuarticDiagram Label N S) {B : Finset (Fin N)}
    (hB : B ∈ d.vertexGraph.componentPartitionOn.parts)
    (hB' : B ∈ (quarticDiagramEquivVertexDiagram S d).vertexGraph.componentPartitionOn.parts) :
    quarticDiagramEquivVertexDiagram B (d.restrictComponent hB) =
      (quarticDiagramEquivVertexDiagram S d).restrictComponent hB' := by
  let D := quarticDiagramEquivVertexDiagram S d
  let eS : (Σ _ : ↥S, Fin 4) ≃ Fin (2 * (2 * S.card)) :=
    (Equiv.sigmaEquivProd ↥S (Fin 4)).trans (quarticLegEquiv S).symm
  let eB : (Σ _ : ↥B, Fin 4) ≃ Fin (2 * (2 * B.card)) :=
    (Equiv.sigmaEquivProd ↥B (Fin 4)).trans (quarticLegEquiv B).symm
  let h := D.vertexGraph.componentPartitionOn.le hB'
  have hcoord (p : Σ _ : ↥B, Fin 4) :
      eS (D.includeLeg h p) = ((d.blockLegEquiv hB).symm (eB p)).1 := by
    obtain ⟨v, j⟩ := p
    change legOfVertexLocal ⟨v.1, h v.2⟩ j =
      legOfVertexLocal _ (localLegOfLeg (legOfVertexLocal v j))
    simp only [localLegOfLeg_legOfVertexLocal, vertexOfLeg_legOfVertexLocal]
    rfl
  apply Combinatorics.VertexDiagram.equivSigma.injective
  apply Sigma.ext
  · funext v
    rfl
  · apply heq_of_eq
    change (d.restrictedPairing hB).transport eB = (D.restrictComponent hB').pairing
    apply PairingOn.ext
    apply Equiv.ext
    intro p
    have hp := D.restrictComponent_partner hB' p
    change (d.pairing.transport eS).partner (D.includeLeg h p) =
      D.includeLeg h ((D.restrictComponent hB').pairing.partner p) at hp
    have hval := congrArg eS hp
    simp only [PairingOn.transport_partner, Equiv.apply_symm_apply] at hval
    rw [hcoord, hcoord] at hval
    rw [PairingOn.transport_partner]
    apply eB.injective
    rw [Equiv.apply_symm_apply]
    apply (d.blockLegEquiv hB).symm.injective
    apply Subtype.ext
    exact (d.pairing.restrictAlongEquiv_partner_symm_val _
      (fun i => d.legInBlock_partner_iff i) (d.blockLegEquiv hB) (eB p)).trans hval

end Common
end SecondQuantization
