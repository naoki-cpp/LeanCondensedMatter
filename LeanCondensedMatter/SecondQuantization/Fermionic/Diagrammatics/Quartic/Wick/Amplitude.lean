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

/-! ## Fixed-order Wick integrand and ordered-simplex contribution -/

/-- The fixed-order Wick contraction integrand. -/
noncomputable def QuarticWickDiagram.contractionIntegrand (ε : Mode → ℝ) (β : ℝ)
    {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) (order : Common.QuarticVertexOrder S)
    (τ : Fin S.card → ℝ) : ℂ :=
  flatVertexLegPairingEvaluation ε β (fun i => d.vertexLabel (order i)) τ
    (d.pairingInOrder order)

/-- The fixed-order contribution integrated over the ordered simplex. -/
noncomputable def QuarticWickDiagram.orderedSimplexContribution (ε : Mode → ℝ) (β : ℝ)
    {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) (order : Common.QuarticVertexOrder S) : ℂ :=
  intervalIntegral.orderedSimplexIntegral S.card β (d.contractionIntegrand ε β order)

/-! ## The diagram amplitude -/

/-- The quartic Wick-diagram amplitude, including the Dyson sign and all vertex orders. -/
noncomputable def quarticWickDiagramAmplitude (ε : Mode → ℝ) (β : ℝ)
    (g : QuarticVertexLabel Mode → ℂ) {S : Finset (Fin N)} (d : QuarticWickDiagram Mode N S) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    ∑ order : Common.QuarticVertexOrder S, d.orderedSimplexContribution ε β order

end Fermionic
end SecondQuantization
