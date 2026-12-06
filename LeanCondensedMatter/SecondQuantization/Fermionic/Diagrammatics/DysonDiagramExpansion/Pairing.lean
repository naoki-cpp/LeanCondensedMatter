import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.DysonDiagramExpansion.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VertexDiagram
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction

set_option linter.style.header false

/-!
# Dyson diagram expansion: canonical pairing evaluation

The fermionic operator-flattening identity is a proof-local step of the Dyson-moment endpoint.
Public Dyson pairing statements use the combinatorics-owned `PairingOn.evaluation` boundary with
the finite Gibbs expectation pair kernel at explicit μ = 0.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

variable {Mode : Type*}

/-- The time-labelled fermionic field at a flattened leg position for an arbitrary vertex-label
sequence and time assignment. -/
noncomputable def legFieldForSequence {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (q : Fin n → Label) (τ : Fin n → ℝ) (p : Fin (2 * (r * n))) :
    TimedField Mode :=
  let slotLeg := FiniteIndex.evenBlockEquiv r n p
  ⟨τ slotLeg.1, legs (q slotLeg.1) slotLeg.2⟩

section PairEvaluation

variable [LinearOrder Mode] [Fintype Mode]

/-- μ = 0 grand-canonical contraction of two flattened field-vertex legs. -/
noncomputable def flatVertexLegPairValue {Label : Type*} (r : ℕ) (legs : Label → Fin (2 * r) → Common.FieldLabel Mode) {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → Label)
    (τ : Fin n → ℝ) : Fin (2 * (r * n)) → Fin (2 * (r * n)) → ℂ :=
  fun a b => grandCanonicalTimedFieldPairContraction ε β 0
    (legFieldForSequence r legs q τ a) (legFieldForSequence r legs q τ b)

end PairEvaluation

variable [LinearOrder Mode]

variable [Fintype Mode]

/-- The Wick expansion of an interaction-picture vertex sequence in its dependent ordered
leg coordinates. Only the total number of legs needs to be even for this pointwise identity. -/
theorem finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn
    {Label : Type*} {width : Label → ℕ}
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode)
    (ε : Mode → ℝ) (β μ : ℝ) {n m : ℕ} (q : Fin n → Label)
    (e : Fin (2 * m) ≃o Lex (Σ i : Fin n, Fin (width (q i))))
    (τ : Fin n → ℝ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.sequenceInteractionPicture (fermionEnergy ε)
        (Common.fieldVertexOperator create annihilate legs) q τ) =
      ∑ p : PairingOn (Lex (Σ i : Fin n, Fin (width (q i)))),
        p.evaluation (p.weight .fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            ⟨τ (ofLex a).1, legs (q (ofLex a).1) (ofLex a).2⟩
            ⟨τ (ofLex b).1, legs (q (ofLex b).1) (ofLex b).2⟩) := by
  let fields : Lex (Σ i : Fin n, Fin (width (q i))) → TimedField Mode :=
    fun p => ⟨τ (ofLex p).1, legs (q (ofLex p).1) (ofLex p).2⟩
  have hprod :
      (List.ofFn (fun p => timedFieldOperator ε (fields (e.toEquiv p)))).prod =
        Common.sequenceInteractionPicture (fermionEnergy ε)
          (Common.fieldVertexOperator create annihilate legs) q τ := by
    calc
      _ = (List.ofFn fun i : Fin n =>
          (List.ofFn fun l : Fin (width (q i)) =>
            timedFieldOperator ε ⟨τ i, legs (q i) l⟩).prod).prod :=
        FiniteIndex.prod_ofFn_dependentBlockOrderIso e
          (fun i l => timedFieldOperator ε ⟨τ i, legs (q i) l⟩)
      _ = _ := by
        unfold Common.sequenceInteractionPicture Common.interactionPicture
        apply congrArg List.prod
        apply congrArg List.ofFn
        funext i
        simp only [timedFieldOperator, externalFieldOperator, imaginaryTimeEvolve,
          Common.fieldVertexOperator, Common.orderedOperatorProduct,
          map_list_prod, List.map_ofFn, Function.comp_def]
  rw [← hprod]
  exact grandCanonicalGibbsExpectation_prod_timedFieldOperator_eq_sum_pairingOn ε β μ e fields

/-! ## Integrating the dependent pairing sum over the ordered simplex -/

/-- The field-interaction Dyson coefficient is a sum over dependent ordered Wick data.
Physical evolution uses ε; the Gibbs weight uses ε - μ. -/
theorem finiteGibbsExpectation_dysonCoeff_fieldInteraction_eq_sum_pairing_explicitMu
    {Label : Type*} [Fintype Label] {width : Label → ℕ}
    (heven : ∀ a, 2 ∣ width a)
    (legs : ∀ q, Fin (width q) → Common.FieldLabel Mode) (ε : Mode → ℝ) (β μ : ℝ)
    (g : Label → ℂ) (n : ℕ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
      (Common.dysonCoeff (fermionEnergy ε) (Common.fieldInteractionOn Finset.univ create annihilate legs g) n β) =
      ∑ x : (Σ q : Fin n → Label, PairingOn (Lex (Σ i : Fin n, Fin (width (q i))))),
        (-1 : ℂ) ^ n * (∏ i, g (x.1 i)) *
          intervalIntegral.orderedSimplexIntegral n β
            (fun τ => x.2.evaluation (x.2.weight .fermion)
              (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
                ⟨τ (ofLex a).1, legs (x.1 (ofLex a).1) (ofLex a).2⟩
                ⟨τ (ofLex b).1, legs (x.1 (ofLex b).1) (ofLex b).2⟩)) := by
  classical
  rw [finiteGibbsExpectation_dysonCoeff_fieldInteraction
    legs ε (fermionEnergy (fun i => ε i - μ)) β g n β, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  let I := Lex (Σ i : Fin n, Fin (width (q i)))
  change ((-1 : ℂ) ^ n * ((∏ i, g (q i)) *
      intervalIntegral.orderedSimplexIntegral n β
        (fun τ => Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
          (Common.sequenceInteractionPicture (fermionEnergy ε)
            (Common.fieldVertexOperator create annihilate legs) q τ)))) =
    ∑ p : PairingOn I, (-1 : ℂ) ^ n * (∏ i, g (q i)) *
      intervalIntegral.orderedSimplexIntegral n β
        (fun τ => p.evaluation (p.weight .fermion)
          (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
            ⟨τ (ofLex a).1, legs (q (ofLex a).1) (ofLex a).2⟩
            ⟨τ (ofLex b).1, legs (q (ofLex b).1) (ofLex b).2⟩))
  rw [← mul_assoc, ← Finset.mul_sum]
  apply congrArg (fun z : ℂ => (-1 : ℂ) ^ n * (∏ i, g (q i)) * z)
  obtain ⟨m, hm⟩ : 2 ∣ ∑ i : Fin n, width (q i) :=
    Finset.dvd_sum fun i _ => heven (q i)
  let e := FiniteIndex.dependentBlockOrderIso (fun i => width (q i)) hm
  rw [intervalIntegral.orderedSimplexIntegral_congr
    (finiteGibbsExpectation_sequenceInteractionPicture_eq_sum_pairingOn legs ε β μ q e),
    intervalIntegral.orderedSimplexIntegral_finsetSum _ n β _]
  intro p _
  exact continuous_grandCanonicalTimedFieldPairingEvaluation
    (X := Fin n → ℝ) (α := I) ε β μ p (p.weight .fermion)
    (fun a => legs (q (ofLex a).1) (ofLex a).2)
    (fun a τ => τ (ofLex a).1) (fun a => continuous_apply (ofLex a).1)

end Fermionic
end SecondQuantization
