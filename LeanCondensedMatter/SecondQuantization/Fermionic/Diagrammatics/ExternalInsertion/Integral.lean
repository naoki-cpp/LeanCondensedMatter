import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.SlotSplit.SupportStandardization
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.ExternalInsertion.Components.ConnectedAssembly
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.ExternalInsertion.Amplitude

set_option linter.style.header false

/-!
# Ordered-simplex amplitudes

## Ordered-simplex amplitudes of external-insertion diagrams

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
    (order : (Fin (Finset.univ : Finset (Fin n)).card ≃ ↥(Finset.univ : Finset (Fin n)))) : ℂ :=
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

open Classical in
/-- Averaging all labelled interaction orders in a finite family closed
under interaction-slot relabeling multiplies the canonical diagram sum
by the interaction factorial. The external labels remain fixed. -/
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
  let A (d : D) (order : Fin S.card ≃ ↥S) : ℂ :=
    if (diagram d).externalLabel = labels then
      (diagram d).orderedDysonAmplitude ε β g times order else 0
  let C (d : D) : ℂ :=
    if (diagram d).externalLabel = labels then
      (diagram d).dysonAmplitude ε β g times else 0
  have horder (order : Fin S.card ≃ ↥S) :
      (∑ d : D, C d) = ∑ d : D, A d order := by
    let e := canonical.symm.trans order
    have he : canonical.trans e = order := by ext i; simp [e]
    refine Fintype.sum_equiv (relabel e) C (fun d => A d order) ?_
    intro d
    dsimp only [C, A]
    rw [hrelabel, ExternalInsertionDiagram.slotCongr_externalLabel]
    have hamplitude := (diagram d).dysonAmplitude_eq_slotCongr_orderedDysonAmplitude
      e ε β hβ g times
    change _ = ExternalInsertionWickDiagram.orderedDysonAmplitude ((diagram d).slotCongr e)
      ε β g times (canonical.trans e) at hamplitude
    rw [he] at hamplitude
    exact if_congr Iff.rfl hamplitude rfl
  have hcard : Fintype.card (Fin S.card ≃ ↥S) = n.factorial := by
    rw [Fintype.card_equiv canonical, Fintype.card_fin]
    simp [S]
  calc
    _ = ∑ d : D, ∑ order : Fin S.card ≃ ↥S, A d order := by
      apply Finset.sum_congr rfl
      intro d _
      by_cases hl : (diagram d).externalLabel = labels
      · simp only [A, hl, ite_true]
        apply Finset.sum_congr
        · ext order
          exact ⟨fun _ => Finset.mem_univ order, fun _ => Finset.mem_univ order⟩
        · intro order _; rfl
      · simp [A, hl]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← horder]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

end Fermionic
end SecondQuantization
