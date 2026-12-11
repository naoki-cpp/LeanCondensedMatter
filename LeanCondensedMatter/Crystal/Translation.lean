/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Symmetry
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Torsor.Defs
import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Translation symmetries of atomic configurations

This file extracts the translation symmetries of an atomic configuration from its full geometric
symmetry group. Translation vectors form the inverse image of that group under the ambient
translation homomorphism; the additive subgroup determines the periodicity and lattice conditions.
-/

namespace LeanCondensedMatter.Crystal

namespace AtomicConfiguration

variable {V E Species : Type*}

section Translation

variable [AddGroup V] [MetricSpace E] [AddAction V E] [IsIsometricVAdd V E]

private def translationIsometryHom : Multiplicative V →* (E ≃ᵢ E) where
  toFun v := IsometryEquiv.constVAdd v.toAdd
  map_one' := by
    ext x
    simp
  map_mul' v w := by
    ext x
    simp [add_vadd]

/-- Translation vectors preserving the configuration, as the inverse image of its symmetry group. -/
def translationSubgroup (X : AtomicConfiguration E Species) : AddSubgroup V :=
  (X.symmetryGroup.comap (translationIsometryHom (V := V) (E := E))).toAddSubgroup'

@[simp]
theorem mem_translationSubgroup {X : AtomicConfiguration E Species} {v : V} :
    v ∈ X.translationSubgroup ↔ (IsometryEquiv.constVAdd v : E ≃ᵢ E) ∈ X.symmetryGroup :=
  Iff.rfl

/-- Realize translation vectors as elements of the full configuration symmetry group. -/
def translationSymmetryHom (X : AtomicConfiguration E Species) :
    Multiplicative (X.translationSubgroup (V := V)) →* X.symmetryGroup where
  toFun v :=
    ⟨IsometryEquiv.constVAdd (v.toAdd : V), mem_translationSubgroup.1 v.toAdd.property⟩
  map_one' := by
    apply Subtype.ext
    ext x
    simp
  map_mul' v w := by
    apply Subtype.ext
    ext x
    simp [add_vadd]

/-- Pure translations, represented as a subgroup of the full configuration symmetry group. -/
def translationSymmetrySubgroup (X : AtomicConfiguration E Species) : Subgroup X.symmetryGroup :=
  (X.translationSymmetryHom (V := V)).range

/-- Translation symmetries act canonically on occupied sites. -/
instance translationSiteAddAction (X : AtomicConfiguration E Species) :
    AddAction (X.translationSubgroup (V := V)) X.Site where
  vadd v x := X.translationSymmetryHom (V := V) (Multiplicative.ofAdd v) • x
  zero_vadd x := by
    apply Subtype.ext
    change (0 : V) +ᵥ (x : E) = (x : E)
    simp
  add_vadd v w x := by
    apply Subtype.ext
    change ((v : V) + (w : V)) +ᵥ (x : E) =
      (v : V) +ᵥ ((w : V) +ᵥ (x : E))
    exact add_vadd (v : V) (w : V) (x : E)

@[simp]
theorem coe_vadd_site (X : AtomicConfiguration E Species)
    (v : X.translationSubgroup (V := V)) (x : X.Site) :
    ((v +ᵥ x : X.Site) : E) = (v : V) +ᵥ (x : E) :=
  rfl

/-- The canonical translation action preserves the species label. -/
@[simp]
theorem species_vadd (X : AtomicConfiguration E Species)
    (v : X.translationSubgroup (V := V)) (x : X.Site) :
    X.species (v +ᵥ x) = X.species x := by
  exact X.species_smul (X.translationSymmetryHom (V := V) (Multiplicative.ofAdd v)) x

end Translation

section TorsorTranslation

variable [AddGroup V] [MetricSpace E] [AddTorsor V E] [IsIsometricVAdd V E]

/-- A free ambient translation action induces a free action of translation symmetries on occupied
sites. -/
instance translationSiteIsCancelVAdd (X : AtomicConfiguration E Species) :
    IsCancelVAdd (X.translationSubgroup (V := V)) X.Site where
  left_cancel' v x y h := by
    apply Subtype.ext
    exact IsLeftCancelVAdd.left_cancel (v : V) (x : E) (y : E) <| by
      simpa using congrArg (fun z : X.Site => (z : E)) h
  right_cancel' v w x h := by
    apply Subtype.ext
    exact vadd_right_cancel (x : E) <| by
      simpa using congrArg (fun z : X.Site => (z : E)) h

end TorsorTranslation

end AtomicConfiguration

end LeanCondensedMatter.Crystal
