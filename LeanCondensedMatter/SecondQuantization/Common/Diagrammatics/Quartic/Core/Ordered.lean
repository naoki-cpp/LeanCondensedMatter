import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Diagram
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Ordered labelled quartic diagrams

A vertex order identifies a finite diagram's vertices with slots `Fin k`. The induced leg
equivalence transports the pairing to the same slot enumeration, giving an equivalence between a
labelled quartic diagram and slot-indexed labels together with a pairing. The common
`QuarticVertexOrder S` specialization takes `k = S.card`, but the transport itself does not require
that cardinality to appear definitionally in the slot type.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {Label : Type*} {N : ℕ}

/-- A bijection between ordered slots and vertices of a finite vertex set. -/
abbrev QuarticVertexOrder (S : Finset (Fin N)) := Fin S.card ≃ ↥S

/-- The flattened-leg equivalence induced by a vertex order. -/
noncomputable def orderedLegToDiagramLeg (S : Finset (Fin N)) {k : ℕ}
    (order : Fin k ≃ ↥S) :
    Fin (2 * (2 * k)) ≃ Fin (2 * (2 * S.card)) :=
  (orderedQuarticLegEquiv k).trans
    (((Equiv.sigmaEquivProd (Fin k) (Fin 4)).symm.trans toLex).trans
      ((VertexDiagram.orderedLegEquiv (Leg := fun _ : Unit => Fin 4) (fun _ => ()) order).trans
        ((quarticLegEquiv S).trans (Equiv.sigmaEquivProd ↥S (Fin 4)).symm).symm))

/-- Slot-indexed labels together with a pairing in the same slot enumeration. -/
abbrev OrderedQuarticDiagramData (Label : Type*) (n : ℕ) :=
  (Fin n → Label) × Combinatorics.Pairing (2 * n)

/-- A labelled quartic diagram is equivalent to ordered data for any fixed vertex order. -/
noncomputable def quarticDiagramEquivOrderedData {S : Finset (Fin N)} {k : ℕ}
    (order : Fin k ≃ ↥S) :
    QuarticDiagram Label N S ≃ OrderedQuarticDiagramData Label k :=
  (VertexDiagram.orderedDataEquiv order).trans
    ((Equiv.sigmaEquivProd (Fin k → Label)
      (PairingOn (Lex (Σ _ : Fin k, Fin 4)))).trans
      (Equiv.prodCongr (Equiv.refl _)
        (PairingOn.transportEquiv
          ((orderedQuarticLegEquiv k).trans
            ((Equiv.sigmaEquivProd (Fin k) (Fin 4)).symm.trans toLex)))))

/-- A diagram's pairing in its ordered slot coordinates. -/
noncomputable def QuarticDiagram.pairingInOrder {S : Finset (Fin N)} {k : ℕ}
    (d : QuarticDiagram Label N S) (order : Fin k ≃ ↥S) :
    Combinatorics.Pairing (2 * k) :=
  (quarticDiagramEquivOrderedData order d).2

end Common
end SecondQuantization
