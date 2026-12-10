import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition

set_option linter.style.header false

/-!
# Normalized finite-set functions and moment–cumulant equivalence

Moment functions take the value `1` at the empty set, whereas cumulant functions take `0`.
These distinct conditions make the transforms mutually inverse without a nonemptiness hypothesis
at each evaluation. This agrees with the constant coefficients of a normalized generating series
and its formal logarithm. See Speed, Aust. J. Stat. 25 (1983), 378–388, and the exponential formula.
The connected-decomposition inversion theorem identifies nonempty cumulants with connected weights.
-/

namespace Finpartition

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Zero-empty cumulant coordinates and unit-empty moment coordinates are equivalent. -/
noncomputable def momentCumulantEquiv :
    {f : Finset α → R // f ∅ = 0} ≃ {f : Finset α → R // f ∅ = 1} where
  toFun κ := ⟨momentFromCumulant κ.val, momentFromCumulant_empty κ.val⟩
  invFun m := ⟨cumulantFromMoment m.val, cumulantFromMoment_empty m.val⟩
  left_inv κ := by
    apply Subtype.ext
    funext S
    change cumulantFromMoment (momentFromCumulant κ.val) S = κ.val S
    by_cases hS : S = ∅
    · subst S
      rw [cumulantFromMoment_empty, κ.property]
    · exact cumulantFromMoment_momentFromCumulant κ.val hS
  right_inv m := by
    apply Subtype.ext
    funext S
    change momentFromCumulant (cumulantFromMoment m.val) S = m.val S
    by_cases hS : S = ∅
    · subst S
      rw [momentFromCumulant_empty, m.property]
    · exact momentFromCumulant_cumulantFromMoment m.val hS

end Finpartition

namespace Combinatorics

namespace MultiplicativeWeight

variable {α R : Type*} [DecidableEq α] [CommRing R]
variable {D : ConnectedDecomposition α} (W : MultiplicativeWeight D R)

/-- On a nonempty set, the cumulant of the normalized object moment is the connected-object
contribution. -/
theorem normalizedObjectMoment_cumulant_eq_connectedContribution
    {S : Finset α} (hS : S ≠ ∅) :
    Finpartition.cumulantFromMoment W.normalizedObjectMoment.val S = W.connectedContribution S := by
  change Finpartition.cumulantFromMoment W.objectMoment S = W.connectedContribution S
  rw [show W.objectMoment = Finpartition.momentFromCumulant W.connectedContribution from
    funext fun T => W.objectMoment_eq_momentFromCumulant T]
  exact Finpartition.cumulantFromMoment_momentFromCumulant W.connectedContribution
    (S := S) hS

end MultiplicativeWeight
end Combinatorics
