/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.AtomicConfiguration
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.Topology.MetricSpace.Isometry

/-!
# Symmetries of atomic configurations

This file derives the full species-preserving geometric symmetry group of an atomic
configuration. A symmetry is not stored in the primitive configuration: it is an ambient
isometry that preserves the set of sites of every species.
-/

namespace LeanCondensedMatter.Crystal

namespace AtomicConfiguration

variable {E Species : Type*}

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
  constructor
  · intro hx
    refine Set.mem_iUnion.2 ⟨X.species ⟨x, hx⟩, ?_⟩
    exact ⟨hx, rfl⟩
  · intro hx
    rcases Set.mem_iUnion.1 hx with ⟨s, hx⟩
    rcases hx with ⟨hoccupied, _⟩
    exact hoccupied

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
  have hspecies : ∀ s, g '' X.sitesOfSpecies s = X.sitesOfSpecies s :=
    mem_symmetryGroup.1 hg
  rw [X.occupied_eq_iUnion_sitesOfSpecies, Set.image_iUnion]
  simp_rw [hspecies]

/-- Configuration symmetries act canonically on occupied sites. -/
instance siteMulAction (X : AtomicConfiguration E Species) : MulAction X.symmetryGroup X.Site where
  smul g x :=
    ⟨(g : E ≃ᵢ E) x, by
      have hx : (g : E ≃ᵢ E) x ∈ (g : E ≃ᵢ E) '' X.occupied :=
        ⟨x, x.property, rfl⟩
      rwa [X.image_occupied_eq g.property] at hx⟩
  one_smul x := by
    apply Subtype.ext
    rfl
  mul_smul g h x := by
    apply Subtype.ext
    rfl

@[simp]
theorem coe_smul_site (X : AtomicConfiguration E Species) (g : X.symmetryGroup) (x : X.Site) :
    ((g • x : X.Site) : E) = (g : E ≃ᵢ E) x :=
  rfl

/-- The canonical site action preserves the species label. -/
@[simp]
theorem species_smul (X : AtomicConfiguration E Species) (g : X.symmetryGroup) (x : X.Site) :
    X.species (g • x) = X.species x := by
  have hx : (x : E) ∈ X.sitesOfSpecies (X.species x) := ⟨x.property, rfl⟩
  have hgx : (g : E ≃ᵢ E) x ∈ X.sitesOfSpecies (X.species x) := by
    rw [← (mem_symmetryGroup.mp g.property) (X.species x)]
    exact ⟨x, hx, rfl⟩
  obtain ⟨_, hs⟩ := hgx
  exact hs

/-- Sites in the same symmetry orbit have the same species label. -/
theorem species_eq_of_mem_site_orbit (X : AtomicConfiguration E Species) {x y : X.Site}
    (hy : y ∈ MulAction.orbit X.symmetryGroup x) : X.species y = X.species x := by
  rcases MulAction.mem_orbit_iff.1 hy with ⟨g, rfl⟩
  exact X.species_smul g x

end Symmetry

end AtomicConfiguration

end LeanCondensedMatter.Crystal
