import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Connected
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.QuarticInteraction
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.Quartic.LegFamily
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.Analysis.OrderedSimplex.Integral

set_option linter.style.header false

/-!
# Ordered-simplex quartic Wick-diagram amplitudes

Fermionic diagrams specialize the common quartic data to fermionic vertex labels.
This module assembles vertex-order transport and scalar ordered-simplex integration into the
quartic Wick-diagram amplitude. Pair contractions use the canonical time-labelled-field free-Gibbs
kernel; finite Gibbs coordinate formulas remain downstream evaluation tools.
-/

namespace SecondQuantization
namespace Fermionic

open Combinatorics
open Common

/-- A quartic diagram whose vertex labels describe fermionic interaction vertices. -/
abbrev QuarticWickDiagram (Mode : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  Common.QuarticDiagram (QuarticVertexLabel Mode) N S

/-- A connected fermionic quartic diagram. -/
abbrev ConnectedQuarticWickDiagram (Mode : Type*) (N : ℕ) (S : Finset (Fin N)) :=
  Common.ConnectedQuarticDiagram (QuarticVertexLabel Mode) N S

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode] {N : ℕ}

/-! ## Pair contraction values -/

/-- The μ = 0 grand-canonical pair value of two flattened leg positions. -/
noncomputable def orderedQuarticPairValue (ε : Mode → ℝ) (β : ℝ) {S : Finset (Fin N)}
    (d : QuarticWickDiagram Mode N S) (order : Common.QuarticVertexOrder S) (τ : Fin S.card → ℝ)
    (a b : Fin (2 * (2 * S.card))) : ℂ :=
  grandCanonicalTimedFieldPairContraction ε β 0
    (quarticLegFieldForSequence (fun i => d.vertexLabel (order i)) τ a)
    (quarticLegFieldForSequence (fun i => d.vertexLabel (order i)) τ b)

/-! ## Fixed-order Wick integrand and ordered-simplex contribution -/

/-- The fixed-order Wick contraction integrand. -/
noncomputable def QuarticWickDiagram.contractionIntegrand (ε : Mode → ℝ) (β : ℝ)
    {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) (order : Common.QuarticVertexOrder S)
    (τ : Fin S.card → ℝ) : ℂ :=
  (d.pairingInOrder order).evaluation
    ((d.pairingInOrder order).weight Common.Statistics.fermion)
    (orderedQuarticPairValue ε β d order τ)

/-- The fixed-order contribution integrated over the ordered simplex. -/
noncomputable def QuarticWickDiagram.orderedSimplexContribution (ε : Mode → ℝ) (β : ℝ)
    {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) (order : Common.QuarticVertexOrder S) : ℂ :=
  intervalIntegral.orderedSimplexIntegral S.card β (d.contractionIntegrand ε β order)

/-! ## Continuity in the time assignment -/

/-- The fixed-order contraction integrand is continuous. -/
theorem continuous_contractionIntegrand (ε : Mode → ℝ) (β : ℝ) {S : Finset (Fin N)}
    (d : QuarticWickDiagram Mode N S) (order : Common.QuarticVertexOrder S) :
    Continuous (d.contractionIntegrand ε β order) := by
  change Continuous (fun τ : Fin S.card → ℝ =>
    (d.pairingInOrder order).evaluation
      ((d.pairingInOrder order).weight Common.Statistics.fermion)
      (fun a b => grandCanonicalTimedFieldPairContraction ε β 0
        (quarticLegFieldForSequence (fun i => d.vertexLabel (order i)) τ a)
        (quarticLegFieldForSequence (fun i => d.vertexLabel (order i)) τ b)))
  simpa only [quarticLegFieldForSequence] using
    (continuous_grandCanonicalTimedFieldPairingEvaluation ε β 0
      (d.pairingInOrder order)
      ((d.pairingInOrder order).weight Common.Statistics.fermion)
      (fun p => quarticLocalLegExternalFieldLabel
        (Common.quarticLocalLeg (d.vertexLabel (order (Common.orderedQuarticLegEquiv S.card p).1))
          (Common.orderedQuarticLegEquiv S.card p).2))
      (fun p (τ : Fin S.card → ℝ) => τ (Common.orderedQuarticLegEquiv S.card p).1)
      (fun p => continuous_apply _))

/-! ## The diagram amplitude -/

/-- The quartic Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def quarticWickDiagramAmplitude (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Common.QuarticVertexOrder S, d.orderedSimplexContribution ε β order

end Fermionic
end SecondQuantization
