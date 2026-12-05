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

/-- A flattened position is a vertex slot together with a local leg. -/
noncomputable def orderedQuarticLegEquiv (n : ℕ) : Fin (2 * (2 * n)) ≃ Fin n × Fin 4 :=
  Combinatorics.FiniteIndex.blockEquiv (by ring)

/-- Reindex a vertex-indexed family of four local values into the canonical row-major
flattened quartic-leg order. -/
noncomputable def orderedQuarticLegFamily {α : Type*} {n : ℕ}
    (f : Fin n → Fin 4 → α) : Fin (2 * (2 * n)) → α :=
  fun p =>
    let vl := orderedQuarticLegEquiv n p
    f vl.1 vl.2

/-- A flattened position is a vertex of `S` together with a local leg. -/
noncomputable def quarticLegEquiv {N : ℕ} (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card)) ≃ (↥S) × Fin 4 :=
  (orderedQuarticLegEquiv S.card).trans (((finCongr (Fintype.card_coe S)).symm.trans
    (Fintype.equivFin (↥S)).symm).prodCongr (Equiv.refl (Fin 4)))

/-- The constant four-leg specialization of a dependent-leg vertex diagram. -/
abbrev QuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  VertexDiagram (fun _ : Label => Fin 4) S

/-- Flatten the diagram's incident-vertex leg coordinates for finite-position interfaces. -/
noncomputable def QuarticDiagram.flatPairing {Label : Type*} {N : ℕ}
    {S : Finset (Fin N)} (d : QuarticDiagram Label N S) : Pairing (2 * S.card) :=
  d.pairing.transport ((quarticLegEquiv S).trans (Equiv.sigmaEquivProd ↥S (Fin 4)).symm)

/-- Connected diagrams in the constant four-leg family. -/
abbrev ConnectedQuarticDiagram (Label : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  {d : QuarticDiagram Label N S // d.IsConnected}

noncomputable instance ConnectedQuarticDiagram.instFintype {Label : Type*} [Fintype Label]
    {N : ℕ} {S : Finset (Fin N)} : Fintype (ConnectedQuarticDiagram Label N S) :=
  Fintype.ofFinite _

variable {Label : Type*} {N : ℕ}

/-- A bijection between ordered slots and vertices of a finite vertex set. -/
abbrev QuarticVertexOrder (S : Finset (Fin N)) := Fin S.card ≃ ↥S

/-- The flattened-leg equivalence induced by a vertex order. -/
noncomputable def orderedLegToDiagramLeg (S : Finset (Fin N)) {k : ℕ}
    (order : Fin k ≃ ↥S) :
    Fin (2 * (2 * k)) ≃ Fin (2 * (2 * S.card)) :=
  (orderedQuarticLegEquiv k).trans
    ((order.prodCongr (Equiv.refl (Fin 4))).trans (quarticLegEquiv S).symm)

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
