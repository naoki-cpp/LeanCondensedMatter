import LeanCondensedMatter.Math.LinearAlgebra.AffineSpace.Translation
import LeanCondensedMatter.Math.LinearAlgebra.Eigenspace.Conjugation
import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Math.LinearAlgebra.FiniteComponents
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.MatrixUnit
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.LocallyFiniteOperator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Diagonal
import LeanCondensedMatter.Math.LinearAlgebra.LinearPMap.Composition
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.CartesianProjectors
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PauliRotation
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.IntegralReflection
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PlanarGram

set_option linter.style.header false

/-!
# Linear algebra

Affine translations, eigenspace transport, natural-domain composition of partial linear maps, finite weighted sums, finite-component endomorphisms, finitely supported linear maps, matrix units, locally finite and diagonal endomorphisms and support shifts,
Cartesian matrix projectors, Pauli algebra and planar rotations, integral reflections and planar Gram identities.
-/
