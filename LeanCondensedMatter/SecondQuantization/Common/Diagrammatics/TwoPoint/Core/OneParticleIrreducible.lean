import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.Diagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalComponents
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.EquivFin

set_option linter.style.header false

/-!
# One-particle irreducibility of two-point pairing diagrams

A propagator is a paired pair of legs. Cutting one propagator must therefore remove that
*particular pair*, rather than deleting an edge of the induced simple vertex graph: several
different propagators may join the same two vertices.

For a vacuum-free two-point diagram with quartic interaction vertices, a one-particle-reducible
(1PR) cut is an internal-to-internal propagator whose removal separates the two distinguished
external vertices. The external propagators themselves are not candidates for this cut: they
represent the external legs that are amputated in the usual proper self-energy convention.

A one-particle-irreducible (1PI) diagram has at least one interaction vertex, is externally
connected, and has no such internal cut. The nonempty condition excludes the bare external-to-
external propagator. This is a purely combinatorial predicate, not an assertion that amplitudes
of 1PI diagrams already sum to the Dyson self-energy.

Convention: Fetter and Walecka, *Quantum Theory of Many-Particle Systems* (1971), the
one-particle-irreducible/proper self-energy expansion.
-/

namespace SecondQuantization
namespace Common

variable {ExternalLabel InternalLabel : Type*} {N : ℕ} {S : Finset (Fin N)}

/-- Cut one particular pair in the shared pairing vertex graph. -/
noncomputable abbrev ExternalInsertionDiagram.vertexGraphWithoutPropagator
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (cut : Fin (2 * (2 * S.card + 1))) : SimpleGraph (ExternalInsertionVertex 1 S) :=
  d.pairing.vertexGraphWithoutPair (externalInsertionVertexOfLeg (E := 1)) cut

/-- A propagator is internal when both of its endpoints are interaction vertices. -/
def ExternalInsertionDiagram.IsInternalPropagator
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (leg : Fin (2 * (2 * S.card + 1))) : Prop :=
  (∃ v : ↥S, (externalInsertionVertexOfLeg (E := 1)) leg = Sum.inr v) ∧
    (∃ w : ↥S, (externalInsertionVertexOfLeg (E := 1)) (d.pairing.partner leg) = Sum.inr w)

/-- Internal-propagator membership is independent of the chosen end of the paired line. -/
theorem ExternalInsertionDiagram.isInternalPropagator_partner_iff
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S)
    (cut : Fin (2 * (2 * S.card + 1))) :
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

/-- A connected two-point diagram is one-particle reducible when cutting one internal
propagator disconnects its external vertices. -/
def ExternalInsertionDiagram.IsOneParticleReducible
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S) : Prop :=
  d.vertexGraph.Preconnected ∧
    ∃ cut : Fin (2 * (2 * S.card + 1)),
      d.IsInternalPropagator cut ∧
        ¬ (d.vertexGraphWithoutPropagator cut).Reachable
          (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))

/-- A proper one-particle-irreducible two-point diagram: a nontrivial externally connected
diagram that stays externally connected after cutting *any internal propagator*. -/
def ExternalInsertionDiagram.IsOneParticleIrreducible
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S) : Prop :=
  S.Nonempty ∧ d.vertexGraph.Preconnected ∧
    ∀ cut : Fin (2 * (2 * S.card + 1)),
      d.IsInternalPropagator cut →
        (d.vertexGraphWithoutPropagator cut).Reachable
          (Sum.inl (0 : Fin 2)) (Sum.inl (1 : Fin 2))

/-- Among nonempty externally connected two-point diagrams, proper 1PI is precisely
the absence of an external-separating internal propagator. -/
theorem ExternalInsertionDiagram.isOneParticleIrreducible_iff_not_isOneParticleReducible
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel 1 N S) :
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
