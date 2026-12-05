import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import Mathlib

set_option linter.style.header false

/-!
# Constant four-leg diagram coordinates

Four-leg vertex diagrams specialize the dependent-leg `VertexDiagram`.
This module retains the finite-position coordinates of quartic Wick expansions.
General evaluation and integrated amplitudes live in `VertexDysonAmplitude`.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

/-- The constant four-leg specialization of a dependent-leg vertex diagram. -/
abbrev QuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  VertexDiagram (fun _ : Label => Fin 4) S

/-- Flatten the diagram's incident-vertex leg coordinates for finite-position interfaces. -/
noncomputable def QuarticDiagram.flatPairing {Label : Type*} {N : ℕ}
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) : Pairing (2 * S.card) :=
  d.pairing.transport ((FiniteIndex.evenBlockFinsetEquiv 2 S).trans (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)

/-- Connected diagrams in the constant four-leg family. -/
abbrev ConnectedQuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  {d : QuarticDiagram Label N S // d.IsConnected}

noncomputable instance ConnectedQuarticDiagram.instFintype {Label : Type*} [Fintype Label]
    {N : ℕ} {S : Finset (Fin N)} : Fintype (ConnectedQuarticDiagram Label N S) :=
  Fintype.ofFinite _

variable {Label : Type*} {N : ℕ}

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
          ((FiniteIndex.evenBlockEquiv 2 k).trans
            ((Equiv.sigmaEquivProd (Fin k) (Fin 4)).symm.trans toLex)))))

/-- A diagram's pairing in its ordered slot coordinates. -/
noncomputable def QuarticDiagram.pairingInOrder {S : Finset (Fin N)} {k : ℕ}
    (d : QuarticDiagram Label N S) (order : Fin k ≃ ↥S) :
    Combinatorics.Pairing (2 * k) :=
  (quarticDiagramEquivOrderedData order d).2

end Common
end SecondQuantization
