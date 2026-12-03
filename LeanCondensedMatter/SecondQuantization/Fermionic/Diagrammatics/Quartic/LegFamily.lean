import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.Quartic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.QuarticInteraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ImaginaryTimeEvolution
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction

set_option linter.style.header false

/-!
# Fermionic quartic leg families

This module owns the diagram-independent fermionic semantics of local quartic vertex legs and
flattened sequences of those legs, their time-labelled fields, and the common pair kernel.

Dyson and Wick diagrammatics share these fields and pairing evaluations.
-/

namespace SecondQuantization
namespace Fermionic

open Common
open Combinatorics

variable {Mode : Type*}

/-- The time-labelled fermionic field at a flattened leg position for an arbitrary vertex-label
sequence and time assignment. -/
noncomputable def quarticLegFieldForSequence {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) (τ : Fin n → ℝ) (p : Fin (2 * (2 * n))) :
    TimedField Mode :=
  let slotLeg := Common.orderedQuarticLegEquiv n p
  ⟨τ slotLeg.1, Common.quarticLocalLeg (q slotLeg.1) slotLeg.2⟩

variable [LinearOrder Mode] [Fintype Mode]

/-- μ = 0 grand-canonical contraction of two flattened quartic legs. -/
noncomputable def flatVertexLegPairValue {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (τ : Fin n → ℝ) (a b : Fin (2 * (2 * n))) : ℂ :=
  grandCanonicalTimedFieldPairContraction ε β 0
    (quarticLegFieldForSequence q τ a) (quarticLegFieldForSequence q τ b)

/-- Canonical scalar value of a flattened-leg pairing. -/
noncomputable def flatVertexLegPairingEvaluation {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (τ : Fin n → ℝ) (pairing : Pairing (2 * n)) : ℂ :=
  pairing.evaluation (pairing.weight Common.Statistics.fermion)
    (flatVertexLegPairValue ε β q τ)

/-! ## Pair-kernel regularity -/

/-- Continuity of a flattened-leg pairing at arbitrary chemical potential. -/
theorem continuous_quarticLegPairingEvaluation {n : ℕ}
    (ε : Mode → ℝ) (β μ : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (pairing : Pairing (2 * n)) :
    Continuous (fun τ : Fin n → ℝ =>
      pairing.evaluation (pairing.weight Common.Statistics.fermion)
        (fun a b => grandCanonicalTimedFieldPairContraction ε β μ
          (quarticLegFieldForSequence q τ a)
          (quarticLegFieldForSequence q τ b))) := by
  simpa only [quarticLegFieldForSequence] using
    (continuous_grandCanonicalTimedFieldPairingEvaluation ε β μ pairing
      (pairing.weight Common.Statistics.fermion)
      (fun p => Common.quarticLocalLeg (q (Common.orderedQuarticLegEquiv n p).1)
          (Common.orderedQuarticLegEquiv n p).2)
      (fun p (τ : Fin n → ℝ) => τ (Common.orderedQuarticLegEquiv n p).1)
      (fun p => continuous_apply _))

/-- Continuity of the canonical zero-chemical-potential pairing evaluation. -/
theorem continuous_flatVertexLegPairingEvaluation {n : ℕ}
    (ε : Mode → ℝ) (β : ℝ) (q : Fin n → QuarticVertexLabel Mode)
    (pairing : Pairing (2 * n)) :
    Continuous (fun τ : Fin n → ℝ => flatVertexLegPairingEvaluation ε β q τ pairing) :=
  continuous_quarticLegPairingEvaluation ε β 0 q pairing

end Fermionic
end SecondQuantization
