import LeanCondensedMatter.Math.LinearAlgebra.AffineSpace.Translation
import LeanCondensedMatter.Math.LinearAlgebra.Eigenspace.Conjugation
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceMonomials
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.SourceExponential
import LeanCondensedMatter.Math.LinearAlgebra.ExteriorAlgebra.PartitionRefinement
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteCollision
import LeanCondensedMatter.Math.LinearAlgebra.FiniteComponents
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.LinearPMap.Composition
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.OperatorNorm
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PlanarGram

set_option linter.style.header false

/-!
# Linear algebra

Affine translations, eigenspace transport, exterior source monomials, exponentials and partition refinements, natural-domain composition of partial linear maps, finite weighted sums, finite-component endomorphisms, finitely supported linear maps, matrix units, coordinate and diagonal endomorphisms and support shifts,
Cartesian matrix projectors, Pauli algebra and planar rotations, integral reflections and planar Gram identities.
-/
