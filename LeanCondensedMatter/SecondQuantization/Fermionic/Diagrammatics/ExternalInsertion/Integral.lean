import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Pairing.MixedOrder
import Mathlib.Data.Fintype.Perm
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude

set_option linter.style.header false

/-!
# Ordered-simplex amplitudes

Integrate the Dyson-signed fixed-time amplitude in canonical or explicitly
chosen interaction order. The factorial appears only after summing over
a family closed under relabelling, not for a single diagram.
-/

namespace SecondQuantization
namespace Fermionic

open Common

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The physical Dyson amplitude integrates the signed integrand in canonical slot order. -/
noncomputable def ExternalInsertionWickDiagram.dysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β (d.dysonFixedTimeAmplitude ε β g externalTime)

/-- Dyson amplitude with the interaction vertices assigned to the ordered-simplex slots by an
explicit global interaction order. -/
noncomputable def ExternalInsertionWickDiagram.orderedDysonAmplitude
    {E n : ℕ} (d : ExternalInsertionWickDiagram Mode E n)
    (ε : Mode → ℝ) (β : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order : Equiv.Perm (Fin n)) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β
    (fun τ => d.dysonFixedTimeAmplitude ε β g externalTime (τ ∘ order.symm))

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
    (order : Equiv.Perm (Fin n)) :
    d.orderedDysonAmplitude ε β g externalTime order =
      ExternalInsertionWickDiagram.orderedDysonAmplitude (d.slotCongr e) ε β g externalTime
        (order.trans (externalInsertionInteractionSlotPerm e)) := by
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  refine intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti _ β hβ _ _ ?_
  intro τ hτ _
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
  exact (congrArg (fun a : ℂ => (-1 : ℂ) ^ n * a)
    (d.slotCongr_fixedTimeAmplitude_eq_of_injective e ε β g externalTime
      (τ ∘ order.symm) (hτ.injective.comp order.symm.injective))).symm

open Classical in
/-- Summing all labelled interaction orders in a finite family closed
under slot relabelling multiplies the canonical diagram sum by the
interaction factorial. The external labels remain fixed. -/
theorem sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
    {K n : ℕ} {D : Type*} [Fintype D]
    (diagram : D → ExternalInsertionWickDiagram Mode K n)
    (relabel : (↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n))) → D ≃ D)
    (hrelabel : ∀ e d, diagram (relabel e d) = (diagram d).slotCongr e)
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : QuarticVertexLabel Mode → ℂ)
    (labels : Fin (2 * K) → Common.FieldLabel Mode)
    (times : Fin (2 * K) → ℝ) :
    (∑ d : D, if (diagram d).externalLabel = labels then
        ∑ order, (diagram d).orderedDysonAmplitude ε β g times order
      else 0) =
      (n.factorial : ℂ) *
        ∑ d : D, if (diagram d).externalLabel = labels then
          (diagram d).dysonAmplitude ε β g times else 0 := by
  classical
  let u := Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)
  let C (d : D) : ℂ :=
    if (diagram d).externalLabel = labels then
      (diagram d).dysonAmplitude ε β g times else 0
  have horder (order : Equiv.Perm (Fin n)) :
      (∑ d : D, if (diagram d).externalLabel = labels then
          (diagram d).orderedDysonAmplitude ε β g times order else 0) = ∑ d, C d := by
    let e := u.symm.permCongr order
    have he : (Equiv.refl _).trans (externalInsertionInteractionSlotPerm e) = order := by
      ext i; rfl
    symm
    refine Fintype.sum_equiv (relabel e) C _ fun d => ?_
    rw [hrelabel, ExternalInsertionDiagram.slotCongr_externalLabel]
    apply if_congr Iff.rfl _ rfl
    have h := (diagram d).orderedDysonAmplitude_slotCongr e ε β hβ g times (Equiv.refl _)
    rw [he] at h
    exact h
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  simp_rw [horder]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end Fermionic
end SecondQuantization
