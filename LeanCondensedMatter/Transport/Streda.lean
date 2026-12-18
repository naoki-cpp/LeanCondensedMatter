import LeanCondensedMatter.Transport.Streda.OperatorKernel
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.Integration
import LeanCondensedMatter.Transport.Streda.TraceSpectral
import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.Transport.Streda.PermutationDecomposition
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.Transport.Streda.InterbandIntegral
import LeanCondensedMatter.Transport.Streda.FiniteProjectorBastin
import LeanCondensedMatter.Transport.Streda.LehmannLimit

set_option linter.style.header false

/-!
# Středa transport

Regularized operator and trace kernels, retarded–advanced algebra, spectral and energy-integral
representations, conductivity normalization, and the finite-window interband Lehmann/Bastin limit.
-/
