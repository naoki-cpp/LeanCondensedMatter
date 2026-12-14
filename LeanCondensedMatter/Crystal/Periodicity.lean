/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Translation
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Normed.Group.AddTorsor
import Mathlib.Data.Set.Finite.Range

/-!
# Periodicity of atomic configurations

Periodicity is derived from the translation vectors rather than stored as unit-cell data.
The finite-motif condition is finiteness of the quotient of occupied sites by translation orbits. Finite representatives and
normal forms follow from the generic additive-action orbit lemmas in
`Combinatorics.OrbitRepresentatives`.
Full periodicity additionally requires the additive group of these vectors, viewed as a
`ℤ`-submodule, to be a Mathlib full `ℤ`-lattice.
-/

namespace LeanCondensedMatter.Crystal

namespace AtomicConfiguration

variable {V E Species : Type*}

section FiniteModuloTranslations

variable [AddGroup V] [MetricSpace E] [AddAction V E] [IsIsometricVAdd V E]

/-- An atomic configuration has finitely many site classes modulo its translation symmetries.

This is the finite-motif condition only. By itself it does not imply periodicity: for example, a
finite configuration with trivial translation subgroup also satisfies this predicate. -/
def FiniteModuloTranslations (X : AtomicConfiguration E Species) : Prop :=
  Finite (AddAction.orbitRel.Quotient (X.translationVectors (V := V)) X.Site)

end FiniteModuloTranslations

section Periodic

variable [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [MetricSpace E] [NormedAddTorsor V E]

/-- A full-dimensional periodic atomic configuration.

The ambient positions form a normed affine torsor for the translation-vector space, so translations
act freely and the ambient metric agrees with the norm of displacement vectors. The vectors
in `translationVectors` must form a full `ℤ`-lattice with finitely many occupied-site orbits. -/
structure Periodic (X : AtomicConfiguration E Species) : Prop where
  /-- The translation vectors form a discrete subgroup. -/
  discreteTranslations :
    DiscreteTopology (AddSubgroup.toIntSubmodule (X.translationVectors (V := V)))
  /-- The translation vectors form a full `ℤ`-lattice in the translation-vector space. -/
  isZLattice :
    @IsZLattice ℝ inferInstance V inferInstance inferInstance
      (AddSubgroup.toIntSubmodule (X.translationVectors (V := V))) discreteTranslations
  /-- There are finitely many occupied-site classes modulo translations. -/
  finiteModuloTranslations : X.FiniteModuloTranslations (V := V)

end Periodic

end AtomicConfiguration

end LeanCondensedMatter.Crystal
