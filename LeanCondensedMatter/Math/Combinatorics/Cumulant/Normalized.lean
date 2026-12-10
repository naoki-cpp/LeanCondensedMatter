import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Cumulant.NormalizedCore

set_option linter.style.header false

/-!
# Normalized finite-set functions and moment–cumulant equivalence

Moment functions take the value `1` at the empty set, whereas cumulant functions take `0`.
These distinct conditions make the transforms mutually inverse without a nonemptiness hypothesis
at each evaluation. This agrees with the constant coefficients of a normalized generating series
and its formal logarithm. See Speed, Aust. J. Stat. 25 (1983), 378–388, and the exponential formula.
The connected-decomposition inversion theorem identifies nonempty cumulants with connected weights.
-/

namespace Combinatorics

namespace NormalizedSetFunction

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Moment transform on normalized finite-set functions. -/
noncomputable def moment (κ : {f : Finset α → R // f ∅ = 0}) :
    NormalizedSetFunction α R where
  toFun := Finpartition.momentFromCumulant κ.val
  map_empty := Finpartition.momentFromCumulant_empty κ.val

/-- Cumulant transform on normalized finite-set functions. -/
noncomputable def cumulant (m : NormalizedSetFunction α R) :
    {f : Finset α → R // f ∅ = 0} :=
  ⟨Finpartition.cumulantFromMoment m, Finpartition.cumulantFromMoment_empty m⟩

@[simp]
theorem moment_apply (κ : {f : Finset α → R // f ∅ = 0}) (S : Finset α) :
    moment κ S = Finpartition.momentFromCumulant κ.val S :=
  rfl

@[simp]
theorem cumulant_apply (m : NormalizedSetFunction α R) (S : Finset α) :
    m.cumulant.val S = Finpartition.cumulantFromMoment m S :=
  rfl

/-- Cumulant after moment is the identity on normalized finite-set functions. -/
theorem cumulant_moment (κ : {f : Finset α → R // f ∅ = 0}) :
    (moment κ).cumulant = κ := by
  apply Subtype.ext
  funext S
  by_cases hS : S = ∅
  · subst S
    exact (cumulant (moment κ)).property.trans κ.property.symm
  · exact Finpartition.cumulantFromMoment_momentFromCumulant κ.val hS

/-- Moment after cumulant is the identity on normalized finite-set functions. -/
theorem moment_cumulant (m : NormalizedSetFunction α R) : moment m.cumulant = m := by
  ext S
  by_cases hS : S = ∅
  · subst S
    rw [(moment m.cumulant).map_empty, m.map_empty]
  · exact Finpartition.momentFromCumulant_cumulantFromMoment m hS

/-- Zero-empty cumulant coordinates and unit-empty moment coordinates are equivalent. -/
noncomputable def momentCumulantEquiv :
    {f : Finset α → R // f ∅ = 0} ≃ NormalizedSetFunction α R where
  toFun := moment
  invFun := cumulant
  left_inv := cumulant_moment
  right_inv := moment_cumulant

end NormalizedSetFunction
end Combinatorics

namespace Combinatorics

namespace MultiplicativeWeight

variable {α R : Type*} [DecidableEq α] [CommRing R]
variable {D : ConnectedDecomposition α} (W : MultiplicativeWeight D R)

/-- On a nonempty set, the cumulant of the normalized object moment is the connected-object
contribution. -/
theorem normalizedObjectMoment_cumulant_eq_connectedContribution
    {S : Finset α} (hS : S ≠ ∅) :
    W.normalizedObjectMoment.cumulant.val S = W.connectedContribution S := by
  change Finpartition.cumulantFromMoment W.objectMoment S = W.connectedContribution S
  rw [show W.objectMoment = Finpartition.momentFromCumulant W.connectedContribution from
    funext fun T => W.objectMoment_eq_momentFromCumulant T]
  exact Finpartition.cumulantFromMoment_momentFromCumulant W.connectedContribution
    (S := S) hS

end MultiplicativeWeight
end Combinatorics
