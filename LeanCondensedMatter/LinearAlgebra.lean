import LeanCondensedMatter.LinearAlgebra.AffineSpace.Translation
import LeanCondensedMatter.LinearAlgebra.Eigenspace.Conjugation
import LeanCondensedMatter.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.LinearAlgebra.FiniteComponents
import LeanCondensedMatter.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.LinearAlgebra.Finsupp.MatrixUnit
import LeanCondensedMatter.LinearAlgebra.Finsupp.LocallyFiniteOperator
import LeanCondensedMatter.LinearAlgebra.Finsupp.Diagonal
import LeanCondensedMatter.LinearAlgebra.LinearPMap.Composition
import LeanCondensedMatter.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.LinearAlgebra.Matrix.CartesianProjectors
import LeanCondensedMatter.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.LinearAlgebra.Matrix.IntegralReflection
import LeanCondensedMatter.LinearAlgebra.Matrix.PlanarGram

set_option linter.style.header false

/-!
# Linear algebra

Affine translations, eigenspace transport, natural-domain composition of partial linear maps, finite weighted sums, finite-component endomorphisms, finitely supported linear maps, matrix units, locally finite and diagonal endomorphisms and support shifts,
Cartesian matrix projectors, Pauli algebra and planar rotations, integral reflections and planar Gram identities.
-/
