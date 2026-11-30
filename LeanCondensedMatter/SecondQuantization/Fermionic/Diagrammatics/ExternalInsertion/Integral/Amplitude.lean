import LeanCondensedMatter.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SupportStandardization
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.OwnerSlotCongr
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude

set_option linter.style.header false

/-!
# Ordered-simplex amplitudes of external-insertion diagrams

Integrate one diagram's fixed-time amplitude, with or without the Dyson sign, using either its
consecutive interaction slots or an explicit interaction order. Component factorization and
shuffle sums are separate consumers of these amplitudes.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- Ordered-simplex contribution of one arbitrary external-insertion diagram, before the Dyson
sign. -/
noncomputable def ExternalInsertionWickDiagram.orderedSimplexContribution
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun σ => d.fixedTimeAmplitude ε β g externalTime σ)

/-- Integrated arbitrary-external-insertion amplitude including the order-`n` Dyson sign. -/
noncomputable def ExternalInsertionWickDiagram.dysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  (-1 : ℂ) ^ n * d.orderedSimplexContribution ε β g externalTime


/-- Dyson amplitude with the interaction vertices assigned to the ordered-simplex slots by an
explicit global interaction order. -/
noncomputable def ExternalInsertionWickDiagram.orderedDysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order : QuarticVertexOrder (Finset.univ : Finset (Fin n))) : ℂ :=
  intervalIntegral.orderedSimplexIntegral
    (Finset.univ : Finset (Fin n)).card β
    (fun τ =>
      d.dysonFixedTimeAmplitude ε β g externalTime
        (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩)))

/-- Integrating the Dyson-signed fixed-time amplitude is the integrated Dyson amplitude. -/
theorem ExternalInsertionWickDiagram.orderedSimplexIntegral_dysonFixedTimeAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.orderedSimplexIntegral n β
        (fun σ => d.dysonFixedTimeAmplitude ε β g externalTime σ) =
      d.dysonAmplitude ε β g externalTime := by
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
    ExternalInsertionWickDiagram.dysonAmplitude
    ExternalInsertionWickDiagram.orderedSimplexContribution
  exact intervalIntegral.orderedSimplexIntegral_smul n β
    ((-1 : ℂ) ^ n) (fun σ => d.fixedTimeAmplitude ε β g externalTime σ)

/-- The physical Dyson amplitude is the ordered-simplex amplitude for
the increasing ambient interaction order. No factorial is introduced. -/
theorem ExternalInsertionWickDiagram.orderedDysonAmplitude_canonicalOrder
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    d.orderedDysonAmplitude ε β g externalTime
      ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv =
      d.dysonAmplitude ε β g externalTime := by
  classical
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  rw [← d.orderedSimplexIntegral_dysonFixedTimeAmplitude ε β g externalTime]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [intervalIntegral.orderedSimplexIntegral_cast hcard β _]
  apply intervalIntegral.orderedSimplexIntegral_congr
  intro τ
  apply congrArg (d.dysonFixedTimeAmplitude ε β g externalTime)
  funext v
  apply congrArg τ
  apply Fin.ext
  simp only [Fin.val_cast]
  change (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).symm
    ⟨v, Finset.mem_univ v⟩).val = v.val
  exact Combinatorics.univ_orderIsoOfFin_symm_val rfl _


/-- Every strictly decreasing ordered-simplex time assignment remains
injective after pulling it back along an arbitrary global interaction
vertex order. Thus interaction-vertex time collisions can be discarded
when checking an ordered Dyson amplitude identity. -/
theorem quarticVertexOrderedTime_injective_of_strictAnti
    {n : ℕ}
    (order : QuarticVertexOrder (Finset.univ : Finset (Fin n)))
    (τ : Fin (Finset.univ : Finset (Fin n)).card → ℝ)
    (hτ : StrictAnti τ) :
    Function.Injective
      (fun v : Fin n => τ (order.symm ⟨v, Finset.mem_univ v⟩)) := by
  intro a b hab
  have h := order.symm.injective (hτ.injective hab)
  exact congrArg Subtype.val h

/-- A Dyson-amplitude covariance identity needs to be checked only on
strictly decreasing ambient time slots, assuming the physical inverse
temperature interval satisfies `0 ≤ β`.

The pointwise hypothesis is deliberately about the **full Dyson-signed
Wick amplitude**, not just the individual pair contraction. Relabeling
four-leg vertices changes the mixed-time pairing normalization and its
fermionic sign; those must cancel before this integral theorem applies.
Equal-time tie breakers do not enter the integral equality. -/
theorem ExternalInsertionWickDiagram.orderedDysonAmplitude_congr_of_strictAnti
    {E n : ℕ}
    (d d' : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order order' : QuarticVertexOrder (Finset.univ : Finset (Fin n)))
    (hpoint : ∀ τ : Fin (Finset.univ : Finset (Fin n)).card → ℝ,
      StrictAnti τ → (∀ i, τ i < β) →
        d.dysonFixedTimeAmplitude ε β g externalTime
          (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩)) =
        d'.dysonFixedTimeAmplitude ε β g externalTime
          (fun v => τ (order'.symm ⟨v, Finset.mem_univ v⟩))) :
    d.orderedDysonAmplitude ε β g externalTime order =
      d'.orderedDysonAmplitude ε β g externalTime order' := by
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  exact intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti
    _ β hβ _ _ hpoint



/-- The *integrated* physical Dyson contribution is invariant when
interaction-vertex slots are relabeled together with the global
interaction order.

The key input is exact equality of the **full** Dyson-signed Wick
amplitudes on injective-time assignments. On the ordered simplex,
injectivity follows from strict antitonicity almost everywhere; the
strict-chamber congruence already accounts for the lower-dimensional
time-collision set. Importantly, the order must be transported along
`e`: the canonical-order integral need not be invariant under an
arbitrary permutation when the order is held fixed. -/
theorem ExternalInsertionWickDiagram.orderedDysonAmplitude_slotCongr
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order : QuarticVertexOrder (Finset.univ : Finset (Fin n))) :
    d.orderedDysonAmplitude ε β g externalTime order =
      ExternalInsertionWickDiagram.orderedDysonAmplitude (d.slotCongr e) ε β g externalTime
        (order.trans e) := by
  apply d.orderedDysonAmplitude_congr_of_strictAnti
    (d.slotCongr e) ε β hβ g externalTime order (order.trans e)
  intro τ hτ _
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
  exact (congrArg (fun a : ℂ => (-1 : ℂ) ^ n * a)
    (d.slotCongr_fixedTimeAmplitude_eq_of_injective e ε β g externalTime
      (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩))
      (quarticVertexOrderedTime_injective_of_strictAnti order τ hτ))).symm


/-- A canonical Dyson integral of one **physical** diagram is the
ordered-simplex amplitude of its relabeled diagram with the global
interaction order transported accordingly. This is the exact termwise
bridge needed before reindexing the physical fixed-partition fiber:
it does **not** assert invariance of individual canonical Dyson
integrals under arbitrary interaction-slot permutations. -/
theorem ExternalInsertionWickDiagram.dysonAmplitude_eq_slotCongr_orderedDysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    d.dysonAmplitude ε β g externalTime =
      ExternalInsertionWickDiagram.orderedDysonAmplitude (d.slotCongr e)
        ε β g externalTime
        (((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv.trans e) := by
  calc
    d.dysonAmplitude ε β g externalTime =
        d.orderedDysonAmplitude ε β g externalTime
          ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv :=
      (d.orderedDysonAmplitude_canonicalOrder ε β g externalTime).symm
    _ = _ :=
      d.orderedDysonAmplitude_slotCongr e ε β hβ g externalTime
        ((Finset.univ : Finset (Fin n)).orderIsoOfFin rfl).toEquiv

end Fermionic
end SecondQuantization
