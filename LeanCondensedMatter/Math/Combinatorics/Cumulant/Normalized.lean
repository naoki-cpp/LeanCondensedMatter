import LeanCondensedMatter.Math.Combinatorics.Cumulant.Inversion
import LeanCondensedMatter.Math.Combinatorics.Cumulant.ConnectedDecomposition
import LeanCondensedMatter.Math.Combinatorics.Cumulant.NormalizedCore

set_option linter.style.header false

/-!
# Normalized finite-set functions and moment–cumulant equivalence

A normalized finite-set function takes the value `1` on the empty set. On this natural domain the
moment and cumulant transforms are genuine mutually inverse endomorphisms, so public users do not
need to carry a nonemptiness side condition at every evaluation. The connected-decomposition
inversion theorem identifies normalized object cumulants with connected contributions.
-/

namespace Combinatorics

namespace NormalizedSetFunction

variable {α R : Type*} [DecidableEq α] [CommRing R]

/-- Moment transform on normalized finite-set functions. -/
noncomputable def moment (κ : NormalizedSetFunction α R) : NormalizedSetFunction α R where
  toFun := Finpartition.momentFromCumulant κ
  map_empty := Finpartition.momentFromCumulant_empty κ

/-- Cumulant transform on normalized finite-set functions. -/
noncomputable def cumulant (m : NormalizedSetFunction α R) : NormalizedSetFunction α R where
  toFun := Finpartition.cumulantFromMoment m
  map_empty := Finpartition.cumulantFromMoment_empty m

@[simp]
theorem moment_apply (κ : NormalizedSetFunction α R) (S : Finset α) :
    κ.moment S = Finpartition.momentFromCumulant κ S :=
  rfl

@[simp]
theorem cumulant_apply (m : NormalizedSetFunction α R) (S : Finset α) :
    m.cumulant S = Finpartition.cumulantFromMoment m S :=
  rfl

/-- Cumulant after moment is the identity on normalized finite-set functions. -/
theorem cumulant_moment (κ : NormalizedSetFunction α R) : κ.moment.cumulant = κ := by
  ext S
  by_cases hS : S = ∅
  · subst S
    rw [κ.moment.cumulant.map_empty, κ.map_empty]
  · exact Finpartition.cumulantFromMoment_momentFromCumulant κ hS

/-- Moment after cumulant is the identity on normalized finite-set functions. -/
theorem moment_cumulant (m : NormalizedSetFunction α R) : m.cumulant.moment = m := by
  ext S
  by_cases hS : S = ∅
  · subst S
    rw [m.cumulant.moment.map_empty, m.map_empty]
  · exact Finpartition.momentFromCumulant_cumulantFromMoment m hS

/-- Moment and cumulant coordinates are equivalent on normalized finite-set functions. -/
noncomputable def momentCumulantEquiv :
    NormalizedSetFunction α R ≃ NormalizedSetFunction α R where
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
    W.normalizedObjectMoment.cumulant S = W.connectedContribution S := by
  change Finpartition.cumulantFromMoment W.objectMoment S = W.connectedContribution S
  rw [show W.objectMoment = Finpartition.momentFromCumulant W.connectedContribution from
    funext fun T => W.objectMoment_eq_momentFromCumulant T]
  exact Finpartition.cumulantFromMoment_momentFromCumulant W.connectedContribution
    (S := S) hS

end MultiplicativeWeight
end Combinatorics
