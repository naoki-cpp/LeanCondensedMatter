import LeanCondensedMatter.SecondQuantization.Common.Perturbation.QuarticDysonExpansion
import LeanCondensedMatter.SecondQuantization.Bosonic.Diagrammatics.Quartic.Thermal.ThermalField
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Ordered
import LeanCondensedMatter.SecondQuantization.Common.Thermal.BlochDeDominicis.PairingWeight
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Concrete bosonic quartic diagram amplitudes

This module places the free-boson thermal pair kernel from the concrete thermal layer on the existing
ordered quartic-diagram structure.  A vertex order turns the diagram labels into a finite ordered
list, and `pairingInOrder` selects one perfect pairing of the resulting local thermal fields.  The
scalar diagram value is evaluated through `Combinatorics.PairingOn.evaluation`.

The coefficientwise amplitude includes the quartic coupling product and Dyson sign. The physical
Dyson amplitude attaches the ordered-simplex coefficient and sums over vertex orders without
factorial averaging. No completed-space boundedness claim is made.
-/

namespace SecondQuantization
namespace Bosonic

open Common Combinatorics

noncomputable section

section Coefficientwise

variable {Mode : Type*} {N : ℕ}

/-- File-local classical equality matches the concrete free-thermal kernel. -/
local instance instDecidableEqQuarticThermalAmplitude : DecidableEq Mode := Classical.decEq Mode

/-- The flattened free thermal fields of a bosonic quartic diagram in a chosen vertex order. -/
noncomputable def QuarticDiagram.orderedFreeThermalFieldFamily {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (Common.QuarticVertexLabel Mode) N S)
    (order : Common.QuarticVertexOrder S) :
    Fin (2 * (2 * S.card)) → FreeThermalField Mode :=
  quarticFreeThermalFieldFamily (fun i => d.vertexLabel (order i))

/-- The concrete free thermal contraction value of one ordered bosonic quartic diagram. -/
noncomputable def QuarticDiagram.orderedThermalPairingValue
    (ε : Mode → ℝ) (β μ : ℝ) {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (Common.QuarticVertexLabel Mode) N S)
    (order : Common.QuarticVertexOrder S) : ℂ :=
  (d.pairingInOrder order).evaluation
    ((d.pairingInOrder order).weight .boson)
    (fun a b => freeThermalPairValue (fun i => ε i - μ) β
      (QuarticDiagram.orderedFreeThermalFieldFamily d order a)
      (QuarticDiagram.orderedFreeThermalFieldFamily d order b))

/-- The coefficientwise scalar amplitude of one ordered bosonic quartic diagram, including the
Dyson sign and quartic coupling product. -/
noncomputable def QuarticDiagram.orderedThermalAmplitude
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (Common.QuarticVertexLabel Mode) N S)
    (order : Common.QuarticVertexOrder S) : ℂ :=
  (-1 : ℂ) ^ S.card * d.vertexWeight g *
    QuarticDiagram.orderedThermalPairingValue ε β μ d order


end Coefficientwise

/-! ## Time-integrated Dyson amplitudes -/

variable {Mode : Type*}

/-- Fixed-order physical quartic Dyson diagram amplitude. The scalar Dyson sequence coefficient
contains the ordered-simplex time integration and coupling product, while the diagram contributes
one concrete bosonic thermal pairing value in the same vertex order. -/
noncomputable def QuarticDiagram.orderedDysonThermalAmplitude
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S)
    (order : Common.QuarticVertexOrder S) (t : ℝ) : ℂ :=
  Common.quarticDysonSequenceCoeff ε g (fun i => d.vertexLabel (order i)) t *
    QuarticDiagram.orderedThermalPairingValue ε β μ d order

/-- Physical bosonic quartic Dyson diagram amplitude, summed over all global vertex orders.
The ordered-simplex regions associated with these orders are the pieces that shuffle-factorize over
connected components, so this physical amplitude is a sum over orders, with no factorial
averaging. -/
noncomputable def QuarticDiagram.dysonThermalAmplitude
    (ε : Mode → ℝ) (β μ : ℝ) (g : QuarticVertexLabel Mode → ℂ)
    {N : ℕ} {S : Finset (Fin N)}
    (d : Common.QuarticDiagram (QuarticVertexLabel Mode) N S) (t : ℝ) : ℂ :=
  ∑ order : Common.QuarticVertexOrder S,
    QuarticDiagram.orderedDysonThermalAmplitude ε β μ g d order t

end
end Bosonic
end SecondQuantization
