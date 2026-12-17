import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Prod

set_option linter.style.header false

/-!
# Diagrams with finitely many external insertions

This module owns the statistics-independent diagram syntax for an even external sector with quartic
interaction vertices.  The parameter `E` represents `2 * E` one-legged external insertions, so the
total number of legs is automatically even and the existing ordered `Pairing` API applies without
an additional parity witness.

At `E = 1`, this core directly represents two-point diagrams without a separate diagram type.
Odd external sectors are not represented by this paired-diagram type; a fermionic application that
needs them should prove the corresponding vanishing statement separately rather than weakening the
pairing invariant.
-/

namespace SecondQuantization
namespace Common

open Combinatorics

variable {ExternalLabel InternalLabel : Type*} {E N : ℕ}

/-- Vertices with `2 * E` distinguished external insertions and quartic interaction vertices. -/
abbrev ExternalInsertionVertex (E : ℕ) (S : Finset (Fin N)) : Type :=
  Fin (2 * E) ⊕ ↥S

/-! ## Dependent vertex-diagram representation -/

/-- The two label functions enforce the sector constraint by type. Each
external vertex has one leg and each interaction vertex has four, regardless
of the labels. The only pairing is the intrinsic one over these vertices. -/
abbrev ExternalInsertionDiagram (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) :=
  VertexDiagram.Data ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel))
    (fun _ (v : ExternalInsertionVertex E S) => Fin (VertexDiagram.singletonBlockSize 4 v))

/-- Canonical external-first coordinates on the intrinsic legs. -/
private noncomputable def externalInsertionFlatLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (2 * S.card + E)) ≃
      (Σ v : ExternalInsertionVertex E S, Fin (VertexDiagram.singletonBlockSize 4 v)) :=
  (FiniteIndex.singletonBlockEquiv (r := 2) E S).trans (VertexDiagram.singletonBlockLegEquiv 4).symm

/-- Ordered coordinates for evaluation and signs. The inverse uses the same
leg equivalence, so transporting the pairing back recovers the diagram. -/
noncomputable def ExternalInsertionDiagram.equivData {S : Finset (Fin N)} :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (2 * S.card + E) :=
  VertexDiagram.fixedLegDataEquiv (externalInsertionFlatLegEquiv E S)

/-- Labels of the distinguished external vertices. -/
def ExternalInsertionDiagram.externalLabel {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Fin (2 * E) → ExternalLabel := d.1.1

/-- Labels of the interaction vertices. -/
def ExternalInsertionDiagram.vertexLabel {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    ↥S → InternalLabel := d.1.2

/-- Ordered pairing view for signs and timed field evaluation. -/
noncomputable def ExternalInsertionDiagram.pairing {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    Pairing (2 * S.card + E) :=
  (ExternalInsertionDiagram.equivData d).2

/-- Construct the intrinsic diagram from its canonical ordered coordinates. -/
noncomputable def ExternalInsertionDiagram.ofData {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    ExternalInsertionDiagram ExternalLabel InternalLabel E N S :=
  ExternalInsertionDiagram.equivData.symm ((a, q), P)

@[simp]
theorem ExternalInsertionDiagram.ofData_externalLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (ExternalInsertionDiagram.ofData a q P).externalLabel = a := rfl

@[simp]
theorem ExternalInsertionDiagram.ofData_vertexLabel {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (ExternalInsertionDiagram.ofData a q P).vertexLabel = q := rfl

@[simp]
theorem ExternalInsertionDiagram.ofData_pairing {S : Finset (Fin N)}
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (2 * S.card + E)) :
    (ExternalInsertionDiagram.ofData a q P).pairing = P :=
  congrArg Prod.snd (ExternalInsertionDiagram.equivData.apply_symm_apply ((a, q), P))

@[ext]
theorem ExternalInsertionDiagram.ext {S : Finset (Fin N)}
    {d₁ d₂ : ExternalInsertionDiagram ExternalLabel InternalLabel E N S}
    (he : d₁.externalLabel = d₂.externalLabel)
    (hv : d₁.vertexLabel = d₂.vertexLabel) (hp : d₁.pairing = d₂.pairing) : d₁ = d₂ :=
  ExternalInsertionDiagram.equivData.injective (Prod.ext (Prod.ext he hv) hp)

noncomputable instance ExternalInsertionDiagram.instDecidableEq [DecidableEq ExternalLabel]
    [DecidableEq InternalLabel] {S : Finset (Fin N)} :
    DecidableEq (ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :=
  ExternalInsertionDiagram.equivData.decidableEq

noncomputable instance ExternalInsertionDiagram.instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] {S : Finset (Fin N)} :
    Fintype (ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :=
  Fintype.ofEquiv _ ExternalInsertionDiagram.equivData.symm

/-- Product of a commutative local weight over the quartic interaction vertices. External
insertions carry labels but no scalar interaction weight at this statistics-independent layer. -/
noncomputable def ExternalInsertionDiagram.vertexWeight {M : Type*} [CommMonoid M]
    {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S)
    (w : InternalLabel → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

/-- The graph joining distinct external or interaction vertices whose legs are paired. -/
noncomputable def ExternalInsertionDiagram.vertexGraph {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    SimpleGraph (ExternalInsertionVertex E S) :=
  d.pairing.vertexGraph (FiniteIndex.singletonBlockVertex (r := 2) (E := E))

/-- The ordered pairing view induces exactly the intrinsic vertex graph,
including isolated vertices. -/
theorem ExternalInsertionDiagram.vertexGraph_eq_intrinsic {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) :
    d.vertexGraph = VertexDiagram.Data.vertexGraph d := by
  unfold ExternalInsertionDiagram.vertexGraph ExternalInsertionDiagram.pairing
  have h : (FiniteIndex.singletonBlockVertex (r := 2) (E := E) (S := S)) =
      Sigma.fst ∘ externalInsertionFlatLegEquiv E S := by
    funext p
    cases p using FiniteIndex.singletonBlock_cases (r := 2) (S := S) (E := E) <;>
      simp [externalInsertionFlatLegEquiv, FiniteIndex.singletonIndex, FiniteIndex.blockIndex,
        FiniteIndex.singletonBlockVertex, VertexDiagram.singletonBlockLegEquiv]
  rw [h]
  exact VertexDiagram.fixedLegDataEquiv_vertexGraph (externalInsertionFlatLegEquiv E S) d

/-- A proper 1PI diagram has at least one interaction vertex and is irreducible
under cuts of pairs internal to the interaction sector. -/
def ExternalInsertionDiagram.IsOneParticleIrreducible {S : Finset (Fin N)}
    (d : ExternalInsertionDiagram ExternalLabel InternalLabel E N S) : Prop :=
  S.Nonempty ∧ d.pairing.IsBridgeFreeOn (FiniteIndex.singletonBlockVertex (r := 2) (E := E))
    (fun v => ∃ w : ↥S, v = Sum.inr w)

end Common
end SecondQuantization
