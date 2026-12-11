/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import Mathlib.Data.Set.Basic

/-!
# Atomic configurations

An atomic configuration consists of occupied sites and a species label on each occupied site.
Periodicity, lattice data, unit cells, and crystallographic groups are properties or derived
structures rather than primitive fields.

Metric discreteness and physical bonds are model-specific additional conditions. Uniform
separation can be expressed using `Metric.IsSeparated`; local finiteness in Euclidean space
means finite intersection with each compact set. Neither is part of the primitive configuration.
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


end AtomicConfiguration

end LeanCondensedMatter.Crystal
