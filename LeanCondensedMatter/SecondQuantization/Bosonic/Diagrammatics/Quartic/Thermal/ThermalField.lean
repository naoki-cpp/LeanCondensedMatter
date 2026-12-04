import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.FreeThermalField
import LeanCondensedMatter.SecondQuantization.Common.Interaction.Quartic
import LeanCondensedMatter.SecondQuantization.Common.Diagrammatics.Quartic.Core.Leg

set_option linter.style.header false

/-!
# Free-boson thermal fields for quartic vertex legs

This module connects the bosonic quartic diagrammatic leg convention to the free thermal-field
representation.  A finite list of quartic vertices is flattened to `4 n = 2 (2 n)` local thermal
fields using the Common quartic-leg equivalence, and their ordered algebraic product is exposed for
downstream thermal expectations.

The concrete Gibbs/Wick theorem is owned by the bosonic thermal layer and is consumed directly by
the physical Dyson-to-pairing expansion.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- Flatten `n` ordered quartic vertices into their `4 n` free thermal field labels. -/
noncomputable def quarticFreeThermalFieldFamily {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) : Fin (2 * (2 * n)) → FreeThermalField Mode :=
  Common.orderedQuarticLegFamily fun i l => Common.quarticLocalLeg (q i) l

/-- Ordered algebraic product of all local legs of a finite list of quartic vertices. -/
noncomputable def quarticFreeThermalOrderedProduct {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  FreeThermalField.orderedProduct (List.ofFn (quarticFreeThermalFieldFamily q))

/-- The flattened bosonic free-thermal-field product is exactly the Common bare quartic
vertex-sequence operator. This is the operator bridge from the quartic Dyson expansion to the
bosonic Gibbs/Wick layer. -/
theorem quarticFreeThermalOrderedProduct_eq_orderedOperatorProduct {n : ℕ}
    (q : Fin n → QuarticVertexLabel Mode) :
    quarticFreeThermalOrderedProduct q =
      Common.orderedOperatorProduct (Common.fieldVertexOperator Bosonic.create Bosonic.annihilate Common.quarticLocalLeg) q := by
  simp only [quarticFreeThermalOrderedProduct, FreeThermalField.orderedProduct, List.map_ofFn,
    quarticFreeThermalFieldFamily, Common.orderedOperatorProduct]
  exact Combinatorics.FiniteIndex.prod_ofFn_blockEquiv
    (show 2 * (2 * n) = n * 4 by ring)
    (fun i l => (Common.quarticLocalLeg (q i) l).ladderOperator Bosonic.create Bosonic.annihilate)

end
end Bosonic
end SecondQuantization
