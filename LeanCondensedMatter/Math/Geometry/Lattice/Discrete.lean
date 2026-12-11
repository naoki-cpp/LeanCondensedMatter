import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.LocallyFiniteOperator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Complex.Module

set_option linter.style.header false

/-!
# Site coordinates and diagonal position operators

A configuration is assigned positions by an ordinary function `Site → E`.
No injectivity, discreteness, or periodicity of this function is assumed.
For a real direction functional d, the coordinate operator is diagonal with
entries d(r(x)), as in the usual tight-binding position representation
(Cayssol and Fuchs, J. Phys. Mater. 4, 034007 (2021), doi:10.1088/2515-7639/abf0b5).
The general commutator identity is `Finsupp.lie_diagonalOperator_single_apply`.
-/

namespace SiteGeometry

variable {Site E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scalar oriented coordinate difference from x to y. -/
def bondCoordinate (position : Site → E) (direction : E →ₗ[ℝ] ℝ) (x y : Site) : ℝ :=
  direction (position y - position x)

/-- Position is evaluation at the site coordinates followed by the existing
diagonal representation of scalar functions. No finite-site hypothesis is needed. -/
noncomputable def directionalPosition (position : Site → E) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :=
  ((Finsupp.diagonalOperator (R := ℂ) (Config := Site)).toLinearMap.restrictScalars ℝ).comp
    (LinearMap.pi (R := ℝ) (φ := fun _ : Site => ℂ) fun x =>
      Complex.ofRealCLM.toLinearMap.comp (LinearMap.applyₗ (R := ℝ) (position x)))

end SiteGeometry
