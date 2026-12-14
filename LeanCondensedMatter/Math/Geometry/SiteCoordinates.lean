import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Complex.Module

set_option linter.style.header false

/-!
# Site coordinates and diagonal position operators

A configuration is assigned positions by an ordinary function `Site → E`.
No injectivity, discreteness, or periodicity of this function is assumed.
Diagonal site position is the tight-binding approximation of [Ibañez-Azpiroz et al.,
Eqs. (2)–(3)](https://arxiv.org/pdf/1910.06172#page=2): it omits off-diagonal
position matrix elements between Wannier orbitals.
The general commutator identity is `Finsupp.lie_diagonalOperator_single_apply`.
-/

namespace SiteGeometry

variable {Site E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Scalar oriented coordinate difference from x to y. -/
def bondCoordinate (position : Site → E) (direction : E →ₗ[ℝ] ℝ) (x y : Site) : ℝ :=
  direction (position y - position x)

/-- Affine relabeling pulls back the direction; the origin cancels even for a
noninvertible site map. -/
theorem bondCoordinate_comp_of_affine {position : Site → E} {f : Site → Site}
    {L : E →ₗ[ℝ] E} {a : E} (h : ∀ x, position (f x) = L (position x) + a)
    (d : E →ₗ[ℝ] ℝ) (x y : Site) :
    bondCoordinate position (d.comp L) x y = bondCoordinate position d (f x) (f y) := by
  simp [bondCoordinate, h, map_sub]

/-- Position is evaluation at the site coordinates followed by the existing
diagonal representation of scalar functions. No finite-site hypothesis is needed. -/
noncomputable def directionalPosition (position : Site → E) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :=
  ((Finsupp.diagonalOperator (R := ℂ) (Config := Site)).toLinearMap.restrictScalars ℝ).comp
    (LinearMap.pi (R := ℝ) (φ := fun _ : Site => ℂ) fun x =>
      Complex.ofRealCLM.toLinearMap.comp (LinearMap.applyₗ (R := ℝ) (position x)))

end SiteGeometry
