import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.OrderedInsertions
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.MixedTimeOrdering
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ThermalContraction
import Mathlib.Data.Fintype.Perm

set_option linter.style.header false

/-!
# Fermionic Dyson diagram amplitudes

A diagram's fixed-time weight multiplies its signed mixed-time Wick contraction
by its vertex couplings. Stable equal-time slot order is part of this definition.
Integrate on an ordered simplex in the canonical or a specified vertex order.
The factorial normalization applies to families closed under vertex relabelling,
not to a single diagram.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics Common
open Combinatorics.VertexDiagram.EvenBlocks (slotCongrEquiv)
open scoped BigOperators

section FixedTime

/-- Fermionic external-insertion diagrams with ordered interaction slots of width `2 * r`. -/
abbrev WickDiagram (Mode : Type*) (r E n : ℕ) : Type _ :=
  VertexDiagram.EvenBlocks r (Common.LadderLabel Mode) (Common.NumberConservingVertexLabel Mode r)
    E n (Finset.univ : Finset (Fin n))

variable {Mode : Type*} [LinearOrder Mode]

/-- Free Gibbs pair contraction on mixed-time atomic positions. -/
noncomputable def timeOrderedPairValue
    [Fintype Mode] {r E n : ℕ}
    (ε : Mode → ℝ) (β : ℝ)
    (externalLabel : Fin (2 * E) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ)
    (a b : Fin (2 * (r * n + E))) : ℂ :=
  grandCanonicalContraction ε β 0
    (timeOrderedInsertions externalLabel externalTime q σ a)
    (timeOrderedInsertions externalLabel externalTime q σ b)

/-- The actual finite-mode free-Gibbs contraction is invariant under the induced
relabeling of atomic legs, with both times and ladder labels pulled back along the
same slot maps. The endpoints retain the order `a, b`; reversing an *ambient
normalized pair* is a separate issue when transporting fermionic signs. -/
theorem timeOrderedPairValue_map
    [Fintype Mode] {r E₁ E₂ m n : ℕ}
    (ε : Mode → ℝ) (β : ℝ)
    (fExternal : Fin (2 * E₁) → Fin (2 * E₂))
    (fInteraction : Fin m → Fin n)
    (externalLabel : Fin (2 * E₂) → Common.LadderLabel Mode)
    (externalTime : Fin (2 * E₂) → ℝ)
    (q : Fin n → Common.NumberConservingVertexLabel Mode r) (σ : Fin n → ℝ)
    (a b : Fin (2 * (r * m + E₁))) :
    let localLeg := timeOrderedLegEquiv (r := r)
      (externalTime ∘ fExternal) (σ ∘ fInteraction)
    timeOrderedPairValue ε β
        externalLabel externalTime q σ
        (timeOrderedLegPosition (r := r) externalTime σ
          (Sum.map fExternal (Prod.map fInteraction id) (localLeg a)))
        (timeOrderedLegPosition (r := r) externalTime σ
          (Sum.map fExternal (Prod.map fInteraction id) (localLeg b))) =
      timeOrderedPairValue ε β
        (externalLabel ∘ fExternal) (externalTime ∘ fExternal)
        (q ∘ fInteraction) (σ ∘ fInteraction) a b := by
  dsimp only
  simp only [timeOrderedPairValue, timeOrderedInsertions, timeOrderedLegPosition,
    Equiv.apply_symm_apply, legInsertion_map]

variable [Fintype Mode]

/-- Fermionic pairing evaluation of one external-insertion diagram in mixed-time atomic order.
Interaction couplings and the external time-ordering sign are not included here. -/
noncomputable def WickDiagram.mixedPairingValue {r E n : ℕ}
    (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  let p := d.pairingInMixedOrder externalTime σ
  p.evaluation (p.weight .fermion)
    (timeOrderedPairValue ε β
      d.externalLabel externalTime d.vertexLabelSequence σ)

/-- Fixed-time amplitude of a Wick diagram with an even number of external legs. -/
noncomputable def WickDiagram.fixedTimeAmplitude {r E n : ℕ}
    (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  sourceOrderSign externalTime *
    d.vertexWeight g *
      d.mixedPairingValue ε β externalTime σ

/-- The Dyson-signed amplitude uses the negative coupling at each interaction vertex.
The external ordering sign is independent of the coupling. -/
noncomputable def WickDiagram.dysonFixedTimeAmplitude {r E n : ℕ}
    (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) : ℂ :=
  d.fixedTimeAmplitude ε β (fun q => (-1 : ℂ) * g q) externalTime σ

/-- A product of Dyson signs over interaction vertices is the usual order-`n` sign. -/
theorem WickDiagram.dysonFixedTimeAmplitude_eq_sign_mul {r E n : ℕ}
    (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ) :
    d.dysonFixedTimeAmplitude ε β g externalTime σ =
      (-1 : ℂ) ^ n * d.fixedTimeAmplitude ε β g externalTime σ := by
  simp only [WickDiagram.dysonFixedTimeAmplitude,
    WickDiagram.fixedTimeAmplitude, VertexDiagram.EvenBlocks.vertexWeight,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin]
  ring

/-- The complete fixed-time physical Wick diagram amplitude, including
its fermionic ordering sign, interaction coupling product, and oriented
free-Gibbs pairing evaluation, is invariant under any permutation of
number-conserving interaction vertices and their time/label assignments, provided
the interaction times are injective. -/
theorem WickDiagram.slotCongr_fixedTimeAmplitude_eq_of_injective
    {r E n : ℕ} (d : WickDiagram Mode r E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) (σ : Fin n → ℝ)
    (hσ : Function.Injective σ) :
    WickDiagram.fixedTimeAmplitude (slotCongrEquiv e d) ε β g externalTime
        (σ ∘ fun v => (e.symm ⟨v, Finset.mem_univ v⟩).1) =
      d.fixedTimeAmplitude ε β g externalTime σ := by
  simp only [WickDiagram.fixedTimeAmplitude,
    d.slotCongrEquiv_vertexWeight e g, WickDiagram.mixedPairingValue,
    d.slotCongr_pairingInMixedOrder_eq_of_injective e externalTime σ hσ]
  apply congrArg (sourceOrderSign externalTime * d.vertexWeight g * ·)
  apply congrArg ((d.pairingInMixedOrder externalTime σ).evaluation _)
  exact congrArg (fun fields : Fin (2 * (r * n + E)) → ℝ × Common.LadderLabel Mode =>
      fun a b => grandCanonicalContraction ε β 0 (fields a) (fields b))
    (timeOrderedInsertions_perm_slots
      d.externalLabel externalTime d.vertexLabelSequence σ hσ
      ((Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)).permCongr e))

/-- The arbitrary-external fermionic Dyson fixed-time integrand is measurable
and uniformly bounded on each finite interaction-time cube. -/
theorem WickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude
    {r E n : ℕ} (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ) (g : Common.NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) :
    intervalIntegral.MeasurableLocallyBounded
      (fun σ : Fin n → ℝ => d.dysonFixedTimeAmplitude ε β g externalTime σ) := by
  let legEquiv := FiniteIndex.singletonBlockUnivEquiv (r := r) E n
  let pairing (order : Fin (2 * (r * n + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin (2 * r))) :=
    d.pairing.transport (order.trans legEquiv.symm)
  let factor := sourceOrderSign externalTime *
    d.vertexWeight (fun q => (-1 : ℂ) * g q)
  let fields (order : Fin (2 * (r * n + E)) ≃ Fin (2 * E) ⊕ (Fin n × Fin (2 * r)))
      (σ : Fin n → ℝ) (a : Fin (2 * (r * n + E))) :=
    legInsertion d.externalLabel externalTime d.vertexLabelSequence σ (order a)
  apply intervalIntegral.measurableLocallyBounded_of_finite_continuous_signature
    (signature := timeOrderedLegEquiv (r := r) externalTime)
    (branch := fun order σ => factor * (pairing order).evaluation ((pairing order).weight .fermion)
      (fun a b => grandCanonicalContraction ε β 0 (fields order σ a) (fields order σ b)))
  · intro order
    refine intervalIntegral.measurableSet_preimage_of_finite_comparisons
      (fun σ (a : Fin (2 * E) ⊕ Fin n) => Sum.elim externalTime σ a) ?_
      (timeOrderedLegEquiv (r := r) externalTime)
      (timeOrderedLegEquiv_eq_of_comparisons (r := r) externalTime) {order}
    rintro (e | v)
    · exact measurable_const
    · exact measurable_pi_apply v
  · intro order
    refine continuous_const.mul ?_
    have htime (a : Fin (2 * (r * n + E))) :
        Continuous (fun σ : Fin n → ℝ => (fields order σ a).1) := by
      dsimp only [fields]
      cases h : order a with
      | inl _ => exact continuous_const
      | inr leg => exact continuous_apply leg.1
    have hfield (a : Fin (2 * (r * n + E))) (σ : Fin n → ℝ) :
        (⟨(fields order σ a).1, (fields order 0 a).2⟩ : ℝ × Common.LadderLabel Mode) = fields order σ a := by
      dsimp only [fields]
      cases order a <;> rfl
    simpa only [hfield] using continuous_grandCanonicalPairingEvaluation
      (X := Fin n → ℝ) (α := Fin (2 * (r * n + E))) ε β 0 (pairing order) ((pairing order).weight .fermion)
      (fun a => (fields order 0 a).2) (fun a σ => (fields order σ a).1) htime
  · intro σ
    unfold WickDiagram.dysonFixedTimeAmplitude WickDiagram.fixedTimeAmplitude
    rfl

end FixedTime

section OrderedSimplex

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The physical Dyson amplitude integrates the signed integrand in canonical slot order. -/
noncomputable def WickDiagram.dysonAmplitude
    {r E n : ℕ} (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ) : ℂ :=
  intervalIntegral.orderedSimplexIntegral n β (d.dysonFixedTimeAmplitude ε β g externalTime)

/-- Dyson amplitude with the interaction vertices assigned to the ordered-simplex slots by an
explicit global interaction order. -/
noncomputable def WickDiagram.orderedDysonAmplitude
    {r E n : ℕ} (d : WickDiagram Mode r E n)
    (ε : Mode → ℝ) (β : ℝ) (g : NumberConservingVertexLabel Mode r → ℂ)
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
theorem WickDiagram.orderedDysonAmplitude_slotCongr
    {r E n : ℕ} (d : WickDiagram Mode r E n)
    (e : ↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n)))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (externalTime : Fin (2 * E) → ℝ)
    (order : Equiv.Perm (Fin n)) :
    d.orderedDysonAmplitude ε β g externalTime order =
      WickDiagram.orderedDysonAmplitude (slotCongrEquiv e d) ε β g externalTime
        (order.trans
          ((Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)).permCongr e)) := by
  unfold WickDiagram.orderedDysonAmplitude
  refine intervalIntegral.orderedSimplexIntegral_congr_of_strictAnti (s := ∅) (by simp)
    _ β hβ _ _ ?_ ?_
  · exact (WickDiagram.measurableLocallyBounded_dysonFixedTimeAmplitude (slotCongrEquiv e d) ε β g
      externalTime).comp_finCoordinateSelection
        (order.trans ((Equiv.subtypeUnivEquiv (fun v : Fin n => Finset.mem_univ v)).permCongr e)).symm
  intro τ hτ _
  exact (d.slotCongr_fixedTimeAmplitude_eq_of_injective e ε β (fun q => (-1 : ℂ) * g q)
    externalTime (τ ∘ order.symm) (hτ.injective.comp order.symm.injective)).symm

open Classical in
/-- Summing all labelled interaction orders in a finite family closed
under slot relabelling multiplies the canonical diagram sum by the
interaction factorial. The external labels remain fixed. -/
theorem sum_orderedDysonAmplitude_eq_factorial_mul_of_slotCongr
    {r K n : ℕ} {D : Type*} [Fintype D]
    (diagram : D → WickDiagram Mode r K n)
    (relabel : (↥(Finset.univ : Finset (Fin n)) ≃
      ↥(Finset.univ : Finset (Fin n))) → D ≃ D)
    (hrelabel : ∀ e d, diagram (relabel e d) = slotCongrEquiv e (diagram d))
    (ε : Mode → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (g : NumberConservingVertexLabel Mode r → ℂ)
    (labels : Fin (2 * K) → Common.LadderLabel Mode)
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
    symm
    refine Fintype.sum_equiv (relabel e) C _ fun d => ?_
    rw [hrelabel, VertexDiagram.EvenBlocks.slotCongrEquiv_externalLabel]
    apply if_congr Iff.rfl _ rfl
    exact (diagram d).orderedDysonAmplitude_slotCongr e ε β hβ g times (Equiv.refl _)
  simp_rw [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  simp_rw [horder]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

end OrderedSimplex

end Fermionic
end SecondQuantization
