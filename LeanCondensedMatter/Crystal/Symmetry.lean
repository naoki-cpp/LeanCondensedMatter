/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Atomic configurations and their symmetries

A configuration stores only occupied sites and a label at each site. Compare the separation
of atomic centers and physical attributes in [Anosova, Kurlin and Senechal, §2, Definition 4](https://journals.iucr.org/m/issues/2024/04/00/gq5017/).
Unlike their periodic crystals, the primitive data here require neither a metric nor a lattice
or motif. A geometric symmetry is an ambient isometry preserving each species-resolved site set.
Uniform separation and local finiteness are separate properties.
-/

namespace LeanCondensedMatter.Crystal

/-- A labeled set of occupied points in an ambient space `E`.

No discreteness or periodicity hypothesis is bundled into the data. -/
structure AtomicConfiguration (E : Type*) (Species : Type*) where
  /-- The occupied points of the configuration. -/
  occupied : Set E
  /-- The species label attached to each occupied point. -/
  species : occupied → Species

namespace AtomicConfiguration

variable {E Species : Type*}

/-- The subtype of sites occupied by a configuration. -/
abbrev Site (X : AtomicConfiguration E Species) := X.occupied

/-- The ambient points occupied by atoms of species `s`. -/
def sitesOfSpecies (X : AtomicConfiguration E Species) (s : Species) : Set E :=
  {x | ∃ hx : x ∈ X.occupied, X.species ⟨x, hx⟩ = s}

@[simp]
theorem mem_sitesOfSpecies {X : AtomicConfiguration E Species} {s : Species} {x : E} :
    x ∈ X.sitesOfSpecies s ↔ ∃ hx : x ∈ X.occupied, X.species ⟨x, hx⟩ = s :=
  Iff.rfl

/-- The occupied set is the union of the species-resolved site sets. -/
theorem occupied_eq_iUnion_sitesOfSpecies (X : AtomicConfiguration E Species) :
    X.occupied = ⋃ s, X.sitesOfSpecies s := by
  ext x
  simp only [Set.mem_iUnion, mem_sitesOfSpecies]
  exact ⟨fun hx => ⟨_, hx, rfl⟩, fun ⟨_, hx, _⟩ => hx⟩

section Symmetry

variable [MetricSpace E]

open scoped Pointwise

/-- Ambient isometries act on points by evaluation. -/
local instance : MulAction (E ≃ᵢ E) E where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The full species-preserving geometric symmetry group of an atomic configuration,
the intersection of the setwise stabilizers of its species-resolved occupied sets. -/
def symmetryGroup (X : AtomicConfiguration E Species) : Subgroup (E ≃ᵢ E) :=
  ⨅ s : Species, MulAction.stabilizer (E ≃ᵢ E) (X.sitesOfSpecies s)

@[simp]
theorem mem_symmetryGroup {X : AtomicConfiguration E Species} {g : E ≃ᵢ E} :
    g ∈ X.symmetryGroup ↔ ∀ s, g '' X.sitesOfSpecies s = X.sitesOfSpecies s := by
  simp only [symmetryGroup, Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
  rfl

/-- Every species-preserving symmetry preserves the total occupied set. -/
theorem image_occupied_eq {X : AtomicConfiguration E Species} {g : E ≃ᵢ E}
    (hg : g ∈ X.symmetryGroup) : g '' X.occupied = X.occupied := by
  rw [X.occupied_eq_iUnion_sitesOfSpecies, Set.image_iUnion]
  exact congrArg Set.iUnion (funext (mem_symmetryGroup.mp hg))

/-- Configuration symmetries act canonically on occupied sites. -/
instance siteMulAction (X : AtomicConfiguration E Species) : MulAction X.symmetryGroup X.Site where
  smul g x := ⟨(g : E ≃ᵢ E) x, Set.mapsTo_iff_image_subset.mpr
    (X.image_occupied_eq g.property).subset x.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem coe_smul_site (X : AtomicConfiguration E Species) (g : X.symmetryGroup) (x : X.Site) :
    ((g • x : X.Site) : E) = (g : E ≃ᵢ E) x :=
  rfl

/-- The canonical site action preserves the species label. -/
@[simp]
theorem species_smul (X : AtomicConfiguration E Species) (g : X.symmetryGroup) (x : X.Site) :
    X.species (g • x) = X.species x := by
  obtain ⟨_, hs⟩ := Set.mapsTo_iff_image_subset.mpr
    ((mem_symmetryGroup.mp g.property) (X.species x)).subset
    (show (x : E) ∈ X.sitesOfSpecies (X.species x) from ⟨x.property, rfl⟩)
  exact hs

/-- Sites in the same symmetry orbit have the same species label. -/
theorem species_eq_of_mem_site_orbit (X : AtomicConfiguration E Species) {x y : X.Site}
    (hy : y ∈ MulAction.orbit X.symmetryGroup x) : X.species y = X.species x := by
  rcases MulAction.mem_orbit_iff.1 hy with ⟨g, rfl⟩
  exact X.species_smul g x

end Symmetry

end AtomicConfiguration

end LeanCondensedMatter.Crystal
