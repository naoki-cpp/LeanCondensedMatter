import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Complex.Module

set_option linter.style.header false

/-!
# Diagonal position in a site basis

For a site configuration `position : Site → E` and a real linear functional `d`,
`directionalPosition position d` multiplies the amplitude at `x` by `d (position x)`.
The operator depends linearly on `d`, so it can be used in directional current commutators.
No injectivity, discreteness, or periodicity of this function is assumed.
Diagonal site position is the tight-binding approximation of [Ibañez-Azpiroz et al.,
Eqs. (2)–(3)](https://arxiv.org/pdf/1910.06172#page=2): it omits off-diagonal
position matrix elements between Wannier orbitals.
The general commutator identity is `Finsupp.lie_diagonalOperator_single_apply`.
-/

namespace SiteGeometry

variable {Site E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Position along a covector on finitely supported wavefunctions over an arbitrary site type. -/
noncomputable def directionalPosition (position : Site → E) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :=
  ((Finsupp.diagonalOperator (R := ℂ) (Config := Site)).toLinearMap.restrictScalars ℝ).comp
    (LinearMap.pi (R := ℝ) (φ := fun _ : Site => ℂ) fun x =>
      Complex.ofRealCLM.toLinearMap.comp (LinearMap.applyₗ (R := ℝ) (position x)))

end SiteGeometry
