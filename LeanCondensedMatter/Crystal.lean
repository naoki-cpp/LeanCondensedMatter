import LeanCondensedMatter.Crystal.AtomicConfiguration
import LeanCondensedMatter.Crystal.Symmetry
import LeanCondensedMatter.Crystal.Translation
import LeanCondensedMatter.Crystal.Periodicity
import LeanCondensedMatter.Crystal.Lattice
import LeanCondensedMatter.Crystal.PointGroup
import LeanCondensedMatter.Crystal.LatticePointGroup.Gram
import LeanCondensedMatter.Crystal.LatticePointGroup.PlanarReduction
import LeanCondensedMatter.Crystal.LatticePointGroup.PlanarStabilizer
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PlanarGram
import LeanCondensedMatter.Crystal.Classification
import LeanCondensedMatter.Crystal.Brillouin
import LeanCondensedMatter.Crystal.OrbitalBloch

set_option linter.style.header false

/-!
# Crystal structure

Crystalline-structure API for atomic configurations, symmetry and translation actions, periodicity,
lattices, point groups, crystallographic classification, and Brillouin-zone constructions.
-/
