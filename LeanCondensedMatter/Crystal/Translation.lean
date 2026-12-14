/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Symmetry
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Action.Hom
import Mathlib.Algebra.Group.Action.TypeTags
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Translation symmetries of atomic configurations

Distinguish the pure translations `T` (symmetry operations) from their vectors
`L = {t | (I, t) ∈ T}`, as in [International Tables for Crystallography, Vol. A,
§1.3.3.1, p. 28](https://it.iucr.org/Ac/ch1o3v0001/sec1o3o3o1.pdf#page=1).
Here the action need not be faithful and `L` need not be a lattice.
-/

namespace LeanCondensedMatter.Crystal

namespace AtomicConfiguration

variable {V E Species : Type*}

variable [AddGroup V] [MetricSpace E] [AddAction V E] [IsIsometricVAdd V E]

private def translationIsometryHom : Multiplicative V →* (E ≃ᵢ E) where
  toFun v := IsometryEquiv.constVAdd v.toAdd
  map_one' := IsometryEquiv.ext fun x => zero_vadd V x
  map_mul' v w := IsometryEquiv.ext fun x => add_vadd v.toAdd w.toAdd x

/-- The additive subgroup `L` of vectors whose translations preserve the configuration. -/
def translationVectors (X : AtomicConfiguration E Species) : AddSubgroup V :=
  (X.symmetryGroup.comap (translationIsometryHom (V := V) (E := E))).toAddSubgroup'

@[simp]
theorem mem_translationVectors {X : AtomicConfiguration E Species} {v : V} :
    v ∈ X.translationVectors ↔ (IsometryEquiv.constVAdd v : E ≃ᵢ E) ∈ X.symmetryGroup :=
  Iff.rfl

/-- Realize translation vectors as elements of the full configuration symmetry group. -/
def translationSymmetryHom (X : AtomicConfiguration E Species) :
    Multiplicative (X.translationVectors (V := V)) →* X.symmetryGroup :=
  (translationIsometryHom (V := V) (E := E)).subgroupComap X.symmetryGroup

/-- The subgroup `T` of pure translations in the configuration symmetry group. -/
def translationSymmetrySubgroup (X : AtomicConfiguration E Species) : Subgroup X.symmetryGroup :=
  (X.translationSymmetryHom (V := V)).range

/-- Translation symmetries act canonically on occupied sites. -/
instance translationSiteAddAction (X : AtomicConfiguration E Species) :
    AddAction (X.translationVectors (V := V)) X.Site :=
  AddAction.compHom X.Site (X.translationSymmetryHom (V := V)).toAdditiveRight

@[simp]
theorem coe_vadd_site (X : AtomicConfiguration E Species)
    (v : X.translationVectors (V := V)) (x : X.Site) :
    ((v +ᵥ x : X.Site) : E) = (v : V) +ᵥ (x : E) :=
  rfl

/-- The canonical translation action preserves the species label. -/
@[simp]
theorem species_vadd (X : AtomicConfiguration E Species)
    (v : X.translationVectors (V := V)) (x : X.Site) :
    X.species (v +ᵥ x) = X.species x :=
  X.species_smul (X.translationSymmetryHom (V := V) (Multiplicative.ofAdd v)) x

/-- A free ambient action remains free on the occupied sites under the translation vectors. -/
instance translationSiteIsCancelVAdd [IsCancelVAdd V E] (X : AtomicConfiguration E Species) :
    IsCancelVAdd (X.translationVectors (V := V)) X.Site :=
  isCancelVAdd_iff_eq_zero_of_vadd_eq.mpr fun v x h =>
    Subtype.ext (IsCancelVAdd.eq_zero_of_vadd (g := (v : V)) (x := (x : E))
      (congrArg Subtype.val h))

end AtomicConfiguration

end LeanCondensedMatter.Crystal
