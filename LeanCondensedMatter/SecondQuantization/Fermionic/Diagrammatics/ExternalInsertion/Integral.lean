import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Core.SlotCongr
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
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
    (order : (Fin (Finset.univ : Finset (Fin n)).card ≃ ↥(Finset.univ : Finset (Fin n)))) : ℂ :=
  intervalIntegral.orderedSimplexIntegral
    (Finset.univ : Finset (Fin n)).card β
    (fun τ =>
      d.dysonFixedTimeAmplitude ε β g externalTime
        (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩)))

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
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude ExternalInsertionWickDiagram.dysonAmplitude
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
    (order : (Fin (Finset.univ : Finset (Fin n)).card ≃ ↥(Finset.univ : Finset (Fin n)))) :
    d.orderedDysonAmplitude ε β g externalTime order =
      ExternalInsertionWickDiagram.orderedDysonAmplitude (d.slotCongr e) ε β g externalTime
        (order.trans e) := by
  unfold ExternalInsertionWickDiagram.orderedDysonAmplitude
  refine intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti _ β hβ _ _ ?_
  intro τ hτ _
  have htime : Function.Injective
      (fun v : Fin n => τ (order.symm ⟨v, Finset.mem_univ v⟩)) := by
    intro a b hab
    exact congrArg Subtype.val (order.symm.injective (hτ.injective hab))
  unfold ExternalInsertionWickDiagram.dysonFixedTimeAmplitude
  exact (congrArg (fun a : ℂ => (-1 : ℂ) ^ n * a)
    (d.slotCongr_fixedTimeAmplitude_eq_of_injective e ε β g externalTime
      (fun v => τ (order.symm ⟨v, Finset.mem_univ v⟩))
      htime)).symm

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
  let S : Finset (Fin n) := Finset.univ
  let canonical : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let C (d : D) : ℂ :=
    if (diagram d).externalLabel = labels then
      (diagram d).dysonAmplitude ε β g times else 0
  have horder (order : Fin S.card ≃ ↥S) :
      (∑ d : D, if (diagram d).externalLabel = labels then
          (diagram d).orderedDysonAmplitude ε β g times order else 0) = ∑ d, C d := by
    let e := canonical.symm.trans order
    have he : canonical.trans e = order := by ext i; simp [e]
    symm
    refine Fintype.sum_equiv (relabel e) C _ fun d => ?_
    rw [hrelabel, ExternalInsertionDiagram.slotCongr_externalLabel]
    apply if_congr Iff.rfl _ rfl
    have h := (diagram d).orderedDysonAmplitude_slotCongr e ε β hβ g times canonical
    rw [he] at h
    exact ((diagram d).orderedDysonAmplitude_canonicalOrder ε β g times).symm.trans h
  have hcard : Fintype.card (Fin S.card ≃ ↥S) = n.factorial := by
    rw [Fintype.card_equiv canonical, Fintype.card_fin]
    simp [S]
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  simp_rw [horder]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end Fermionic
end SecondQuantization
