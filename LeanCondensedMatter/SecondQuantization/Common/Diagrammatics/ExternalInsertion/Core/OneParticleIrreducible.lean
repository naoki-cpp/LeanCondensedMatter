import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ComponentRestriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.InvolutionCard

set_option linter.style.header false

/-!
# One-particle irreducibility of external-insertion diagrams

Cut a particular paired propagator, not the simple-graph edge that may represent
several parallel propagators. Proper 1PI diagrams have a nonempty interaction sector
and remain preconnected after cutting any internal propagator. For a connected
quartic diagram, the two sides of a separating propagator each have an odd number
of external legs; hence preserving external connectivity suffices.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ} {S : Finset (Fin N)}

/-- Cut one particular pair in the shared pairing vertex graph. -/
noncomputable abbrev ExternalInsertionDiagram.vertexGraphWithoutPropagator
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (cut : Fin (2 * (2 * S.card + E))) : SimpleGraph (ExternalInsertionVertex E S) :=
  d.pairing.vertexGraphWithoutPair (externalInsertionVertexOfLeg (E := E)) cut

/-- A propagator is internal when both of its endpoints are interaction vertices. -/
def ExternalInsertionDiagram.IsInternalPropagator
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (leg : Fin (2 * (2 * S.card + E))) : Prop :=
  (∃ v : ↥S, (externalInsertionVertexOfLeg (E := E)) leg = Sum.inr v) ∧
    (∃ w : ↥S, (externalInsertionVertexOfLeg (E := E)) (d.pairing.partner leg) = Sum.inr w)

/-- Internal-propagator membership is independent of the chosen end of the paired line. -/
theorem ExternalInsertionDiagram.isInternalPropagator_partner_iff
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (cut : Fin (2 * (2 * S.card + E))) :
    d.IsInternalPropagator (d.pairing.partner cut) ↔
      d.IsInternalPropagator cut := by
  constructor
  · rintro ⟨hleft, ⟨w, hw⟩⟩
    rw [d.pairing.partner_involutive cut] at hw
    exact ⟨⟨w, hw⟩, hleft⟩
  · rintro ⟨⟨v, hv⟩, hright⟩
    refine ⟨hright, ⟨v, ?_⟩⟩
    rw [d.pairing.partner_involutive cut]
    exact hv

/-- Recover the original vertex graph by restoring the edge of the cut pair. -/
theorem ExternalInsertionDiagram.vertexGraph_eq_withoutPropagator_sup_edge
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (cut : Fin (2 * (2 * S.card + E))) :
    d.vertexGraph =
      d.vertexGraphWithoutPropagator cut ⊔
        SimpleGraph.edge ((externalInsertionVertexOfLeg (E := E)) cut)
          ((externalInsertionVertexOfLeg (E := E)) (d.pairing.partner cut)) :=
  d.pairing.vertexGraph_eq_withoutPair_sup_edge (externalInsertionVertexOfLeg (E := E)) cut

/-- A cut component incident to exactly one end of the removed propagator
contains an odd number of original external legs. -/
theorem ExternalInsertionDiagram.cutComponent_external_card_odd
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (cut : Fin (2 * (2 * S.card + E))) (root : ExternalInsertionVertex E S)
    (hends :
      let G := d.vertexGraphWithoutPropagator cut
      let B := G.componentBlock root
      (externalInsertionVertexOfLeg cut ∈ B ∧
        externalInsertionVertexOfLeg (d.pairing.partner cut) ∉ B) ∨
      (externalInsertionVertexOfLeg (d.pairing.partner cut) ∈ B ∧
        externalInsertionVertexOfLeg cut ∉ B)) :
    Odd (Finset.toLeft ((d.vertexGraphWithoutPropagator cut).componentBlock root)).card := by
  classical
  let G := d.vertexGraphWithoutPropagator cut
  let B := G.componentBlock root
  let p : Fin (2 * (2 * S.card + E)) → Prop := fun leg =>
    externalInsertionVertexOfLeg leg ∈ B
  let q : Fin (2 * (2 * S.card + E)) → Prop := fun leg =>
    p leg ∧ leg ≠ cut ∧ d.pairing.partner leg ≠ cut
  have hm (leg : Fin (2 * (2 * S.card + E)))
      (hl : leg ≠ cut) (hp : d.pairing.partner leg ≠ cut) :
      p leg ↔ p (d.pairing.partner leg) := by
    have hr := d.pairing.reachable_partner_withoutPair
      (externalInsertionVertexOfLeg (E := E)) cut leg hl hp
    simp only [p, B, G.mem_componentBlock]
    exact ⟨fun h => hr.symm.trans h, fun h => hr.trans h⟩
  have hq (leg : Fin (2 * (2 * S.card + E))) :
      q leg ↔ q (d.pairing.partner leg) := by
    change (p leg ∧ leg ≠ cut ∧ d.pairing.partner leg ≠ cut) ↔
      (p (d.pairing.partner leg) ∧ d.pairing.partner leg ≠ cut ∧
        d.pairing.partner (d.pairing.partner leg) ≠ cut)
    rw [d.pairing.partner_partner]
    exact ⟨fun h => ⟨(hm leg h.2.1 h.2.2).1 h.1, h.2.2, h.2.1⟩,
      fun h => ⟨(hm leg h.2.2 h.2.1).2 h.1, h.2.2, h.2.1⟩⟩
  let e₁ : (Unit ⊕ {leg // q leg}) ≃ {leg // p leg} :=
    d.pairing.boundaryInteriorEquiv p q (fun _ : Unit => cut)
      (by intro leg; simp [q]) (fun _ => hends)
      (fun _ _ _ => Subsingleton.elim _ _)
  let e₂ : {leg // p leg} ≃
      ↥(Finset.toLeft B) ⊕ (↥(interactionSector B) × Fin 4) :=
    ((externalInsertionLegEquiv E S).subtypeEquiv fun leg => by
      change externalInsertionVertexOfLeg leg ∈ B ↔
        componentLegVertex (externalInsertionLegEquiv E S leg) ∈ B
      unfold externalInsertionVertexOfLeg
      cases externalInsertionLegEquiv E S leg <;> rfl).trans
        (componentLegDataEquiv B)
  have hcard := Fintype.card_congr (e₁.trans e₂)
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe] at hcard
  obtain ⟨k, hk⟩ := (d.pairing.restrict q hq).even_card
  change Odd (Finset.toLeft B).card
  exact ⟨k - (interactionSector B).card * 2, by omega⟩

/-- In a preconnected quartic diagram, a single propagator cut preserves
whole-graph connectivity exactly when it preserves external connectivity. -/
theorem ExternalInsertionDiagram.preconnected_withoutPropagator_iff_allExternalVerticesConnected
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (hconnected : d.vertexGraph.Preconnected)
    (cut : Fin (2 * (2 * S.card + E))) :
    (d.vertexGraphWithoutPropagator cut).Preconnected ↔
      AllExternalVerticesConnected (d.vertexGraphWithoutPropagator cut) := by
  classical
  constructor
  · intro h i j
    exact h _ _
  · intro h
    by_contra hn
    let G := d.vertexGraphWithoutPropagator cut
    let a := externalInsertionVertexOfLeg (E := E) cut
    let b := externalInsertionVertexOfLeg (E := E) (d.pairing.partner cut)
    have hsep : ¬ G.Reachable a b := by
      intro hab
      apply hn
      intro u v
      apply SimpleGraph.reachable_sup_edge_of_reachable G a b hab
      have huv := hconnected u v
      rw [d.vertexGraph_eq_withoutPropagator_sup_edge cut] at huv
      exact huv
    have ha := d.cutComponent_external_card_odd cut a (Or.inl
      ⟨G.self_mem_componentBlock a,
        fun hmem => hsep ((G.mem_componentBlock a b).1 hmem).symm⟩)
    have hb := d.cutComponent_external_card_odd cut b (Or.inr
      ⟨G.self_mem_componentBlock b,
        fun hmem => hsep ((G.mem_componentBlock b a).1 hmem)⟩)
    have ha' : (Finset.toLeft (G.componentBlock a)).Nonempty := by
      apply Finset.card_pos.mp
      obtain ⟨k, hk⟩ := ha
      change (Finset.toLeft (G.componentBlock a)).card = 2 * k + 1 at hk
      omega
    have hb' : (Finset.toLeft (G.componentBlock b)).Nonempty := by
      apply Finset.card_pos.mp
      obtain ⟨k, hk⟩ := hb
      change (Finset.toLeft (G.componentBlock b)).card = 2 * k + 1 at hk
      omega
    obtain ⟨i, hi⟩ := ha'
    obtain ⟨j, hj⟩ := hb'
    exact hsep (((G.mem_componentBlock a (Sum.inl i)).1
      (Finset.mem_toLeft.1 hi)).symm.trans
        ((h i j).trans ((G.mem_componentBlock b (Sum.inl j)).1
          (Finset.mem_toLeft.1 hj))))

/-- The familiar two-point cut criterion is a consequence of the general parity
argument, rather than a separate definition of irreducibility. -/
theorem ExternalInsertionDiagram.preconnected_withoutPropagator_iff_reachable_two
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (hconnected : d.vertexGraph.Preconnected)
    (cut : Fin (2 * (2 * S.card + 1))) :
    (d.vertexGraphWithoutPropagator cut).Preconnected ↔
      (d.vertexGraphWithoutPropagator cut).Reachable
        (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2)) := by
  rw [d.preconnected_withoutPropagator_iff_allExternalVerticesConnected hconnected cut]
  constructor
  · intro h
    exact h 0 1
  · intro h i j
    fin_cases i <;> fin_cases j
    · exact SimpleGraph.Reachable.refl _
    · exact h
    · exact h.symm
    · exact SimpleGraph.Reachable.refl _

/-- A connected diagram is one-particle reducible when cutting one internal
propagator disconnects its vertex graph. -/
def ExternalInsertionDiagram.IsOneParticleReducible
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) : Prop :=
  d.vertexGraph.Preconnected ∧
    ∃ cut : Fin (2 * (2 * S.card + E)),
      d.IsInternalPropagator cut ∧
        ¬ (d.vertexGraphWithoutPropagator cut).Preconnected

/-- A proper one-particle-irreducible diagram remains connected after cutting any
internal propagator and has a nonempty interaction sector. -/
def ExternalInsertionDiagram.IsOneParticleIrreducible
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) : Prop :=
  S.Nonempty ∧ d.vertexGraph.Preconnected ∧
    ∀ cut : Fin (2 * (2 * S.card + E)),
      d.IsInternalPropagator cut →
        (d.vertexGraphWithoutPropagator cut).Preconnected

/-- Among nonempty connected diagrams, proper 1PI is precisely the absence of a
separating internal propagator. -/
theorem ExternalInsertionDiagram.isOneParticleIrreducible_iff_not_isOneParticleReducible
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.IsOneParticleIrreducible ↔
      S.Nonempty ∧ d.vertexGraph.Preconnected ∧ ¬ d.IsOneParticleReducible := by
  constructor
  · rintro ⟨hne, hconnected, hcuts⟩
    refine ⟨hne, hconnected, ?_⟩
    rintro ⟨_, cut, hinternal, hseparates⟩
    exact hseparates (hcuts cut hinternal)
  · rintro ⟨hne, hconnected, hnotReducible⟩
    refine ⟨hne, hconnected, ?_⟩
    intro cut hinternal
    by_contra hseparates
    exact hnotReducible ⟨hconnected, cut, hinternal, hseparates⟩

end Common
end SecondQuantization
