import LeanCondensedMatter.Math.Combinatorics.FiniteIndex.Block
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram

set_option linter.style.header false

/-!
# Ordered coordinates for even-block vertex diagrams

Only this specialization fixes the number of external legs and the internal arity
to be even. The underlying diagram is a pairing of the dependent sum of legs.
-/

namespace Combinatorics
namespace VertexDiagram

/-- Labelled diagrams with one leg on the left and `2 * r` on the right.
The two sectors need not share a label type. -/
abbrev EvenBlocks (r : ℕ) (ExternalLabel InternalLabel : Type*) (E N : ℕ)
    (S : Finset (Fin N)) :=
  VertexDiagram.Data ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel))
    (fun _ (v : Fin (2 * E) ⊕ ↥S) => Fin (FiniteIndex.singletonBlockSize (2 * r) v))

namespace EvenBlocks

variable {ExternalLabel InternalLabel : Type*} {r E N : ℕ} {S : Finset (Fin N)}

/-- Canonical external-first coordinates on the intrinsic legs. -/
private noncomputable def blockLegEquiv (E : ℕ) (S : Finset (Fin N)) :
    Fin (2 * (r * S.card + E)) ≃
      (Σ v : Fin (2 * E) ⊕ ↥S, Fin (FiniteIndex.singletonBlockSize (2 * r) v)) :=
  (FiniteIndex.singletonBlockEquiv (r := r) E S).trans (FiniteIndex.singletonBlockSigmaEquiv (2 * r)).symm

/-- Ordered coordinates for evaluation and signs. The inverse uses the same
leg equivalence, so transporting the pairing back recovers the diagram. -/
noncomputable def equivData :
    EvenBlocks r ExternalLabel InternalLabel E N S ≃
      ((Fin (2 * E) → ExternalLabel) × (↥S → InternalLabel)) ×
        Pairing (r * S.card + E) :=
  VertexDiagram.fixedLegDataEquiv (blockLegEquiv (r := r) E S)

/-- Labels of the distinguished external vertices. -/
def externalLabel
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    Fin (2 * E) → ExternalLabel := d.1.1

/-- Labels of the interaction vertices. -/
def vertexLabel
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    ↥S → InternalLabel := d.1.2

/-- Ordered pairing view for signs and timed field evaluation. -/
noncomputable def pairing
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    Pairing (r * S.card + E) :=
  (equivData d).2

/-- Construct the intrinsic diagram from its canonical ordered coordinates. -/
noncomputable def ofData
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    EvenBlocks r ExternalLabel InternalLabel E N S :=
  equivData.symm ((a, q), P)

@[simp]
theorem ofData_externalLabel
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    (ofData a q P).externalLabel = a := rfl

@[simp]
theorem ofData_vertexLabel
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    (ofData a q P).vertexLabel = q := rfl

@[simp]
theorem ofData_pairing
    (a : Fin (2 * E) → ExternalLabel) (q : ↥S → InternalLabel)
    (P : Pairing (r * S.card + E)) :
    (ofData a q P).pairing = P :=
  congrArg Prod.snd (equivData.apply_symm_apply ((a, q), P))

@[ext]
theorem ext
    {d₁ d₂ : EvenBlocks r ExternalLabel InternalLabel E N S}
    (he : d₁.externalLabel = d₂.externalLabel)
    (hv : d₁.vertexLabel = d₂.vertexLabel) (hp : d₁.pairing = d₂.pairing) : d₁ = d₂ :=
  equivData.injective (Prod.ext (Prod.ext he hv) hp)

noncomputable instance instDecidableEq [DecidableEq ExternalLabel]
    [DecidableEq InternalLabel] :
    DecidableEq (EvenBlocks r ExternalLabel InternalLabel E N S) :=
  equivData.decidableEq

noncomputable instance instFintype [Fintype ExternalLabel]
    [Fintype InternalLabel] :
    Fintype (EvenBlocks r ExternalLabel InternalLabel E N S) :=
  Fintype.ofEquiv _ equivData.symm

/-- Product of a commutative local weight over the right-hand vertices. External
insertions carry labels but no scalar interaction weight at this statistics-independent layer. -/
noncomputable def vertexWeight {M : Type*} [CommMonoid M]
    (d : EvenBlocks r ExternalLabel InternalLabel E N S)
    (w : InternalLabel → M) : M :=
  ∏ v : ↥S, w (d.vertexLabel v)

/-- The ordered pairing view induces exactly the intrinsic vertex graph,
including isolated vertices. -/
theorem vertexGraph_eq_ordered
    (d : EvenBlocks r ExternalLabel InternalLabel E N S) :
    d.vertexGraph = d.pairing.vertexGraph (FiniteIndex.singletonBlockVertex (r := r)) := by
  unfold pairing
  have h : (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := S)) =
      Sigma.fst ∘ blockLegEquiv (r := r) E S := by
    funext p
    cases p using FiniteIndex.singletonBlock_cases (r := r) (S := S) (E := E) <;>
      simp [blockLegEquiv, FiniteIndex.singletonIndex, FiniteIndex.blockIndex,
        FiniteIndex.singletonBlockVertex, FiniteIndex.singletonBlockSigmaEquiv]
  rw [h]
  exact (VertexDiagram.fixedLegDataEquiv_vertexGraph (blockLegEquiv (r := r) E S) d).symm

section SlotCongr

variable {M : ℕ} {T : Finset (Fin N)} {U : Finset (Fin M)}

/-- The transport is an equivalence of diagram types. -/
noncomputable def slotCongrEquiv (e : ↥T ≃ ↥U) :
    EvenBlocks r ExternalLabel InternalLabel E N T ≃
      EvenBlocks r ExternalLabel InternalLabel E M U :=
  equivData.trans
    ((Equiv.prodCongr
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr e (Equiv.refl InternalLabel)))
      (PairingOn.transportEquiv (FiniteIndex.singletonBlockCongr (r := r) (E := E) e).symm)).trans
        equivData.symm)

@[simp]
theorem slotCongrEquiv_externalLabel (e : ↥T ≃ ↥U)
    (d : EvenBlocks r ExternalLabel InternalLabel E N T) :
    (slotCongrEquiv (M := M) e d).externalLabel = d.externalLabel := rfl

/-- Relabelling slots transports the flattened pairing by the induced permutation. -/
@[simp] theorem slotCongrEquiv_pairing (e : ↥T ≃ ↥U) (d : EvenBlocks r ExternalLabel InternalLabel E N T) :
    (slotCongrEquiv e d).pairing = d.pairing.transport (FiniteIndex.singletonBlockCongr (r := r) (E := E) e).symm :=
  congrArg Prod.snd (equivData.apply_symm_apply _)

/-- Relabeling interaction slots preserves every commutative product of vertex weights.
The result does not depend on any fermionic or time-ordering conventions. -/
theorem slotCongrEquiv_vertexWeight
    {M : Type*} [CommMonoid M] (e : ↥T ≃ ↥U)
    (d : EvenBlocks r ExternalLabel InternalLabel E N T)
    (w : InternalLabel → M) :
    (slotCongrEquiv e d).vertexWeight w = d.vertexWeight w := by
  exact Equiv.prod_comp e.symm (fun v : ↥T => w (d.vertexLabel v))

/-- Interaction-slot relabeling induces an isomorphism of vertex graphs. -/
noncomputable def slotCongrVertexGraphIso (e : ↥T ≃ ↥U)
    (d : EvenBlocks r ExternalLabel InternalLabel E N T) :
    d.vertexGraph ≃g (slotCongrEquiv (M := M) e d).vertexGraph where
  toEquiv := Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e
  map_rel_iff' := by
    intro u v
    simp only [vertexGraph_eq_ordered, slotCongrEquiv_pairing]
    exact (d.pairing.vertexGraphTransportIso (FiniteIndex.singletonBlockCongr (r := r) (E := E) e)
      (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := T))
      (FiniteIndex.singletonBlockVertex (r := r) (E := E) (S := U))
      (Equiv.sumCongr (Equiv.refl (Fin (2 * E))) e)
      (fun p => by
        cases p using FiniteIndex.singletonBlock_cases (r := r) (S := T) (E := E) <;> simp)).map_rel_iff'

end SlotCongr
end EvenBlocks

end VertexDiagram
end Combinatorics
