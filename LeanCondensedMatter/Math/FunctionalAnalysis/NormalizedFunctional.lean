import LeanCondensedMatter.Math.Algebra.ConnectedCorrelation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

set_option linter.style.header false

/-!
# Normalized continuous linear functionals

A continuous complex-linear functional taking a distinguished unit to one.
The interface does not require multiplication, completeness, or positivity.
On a unital C*-algebra, a state additionally requires positivity (Bratteli and
Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, §2.3).
-/

/-- A continuous complex-linear functional normalized at a distinguished unit. -/
structure NormalizedFunctional (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℂ V] [One V] where
  /-- The underlying continuous linear functional. -/
  toContinuousLinearMap : V →L[ℂ] ℂ
  map_one : toContinuousLinearMap 1 = 1

namespace NormalizedFunctional

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [One V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [One W]

instance : CoeFun (NormalizedFunctional V) fun _ => V → ℂ :=
  ⟨fun f => f.toContinuousLinearMap⟩

/-- Pull back a normalized functional along a continuous linear map preserving the unit. -/
noncomputable def pullback (f : NormalizedFunctional W) (Φ : V →L[ℂ] W)
    (hΦ : Φ 1 = 1) : NormalizedFunctional V where
  toContinuousLinearMap := f.toContinuousLinearMap.comp Φ
  map_one := by simpa [hΦ] using f.map_one

@[simp]
theorem pullback_apply (f : NormalizedFunctional W) (Φ : V →L[ℂ] W)
    (hΦ : Φ 1 = 1) (v : V) :
    f.pullback Φ hΦ v = f (Φ v) :=
  rfl

end NormalizedFunctional

namespace NormalizedFunctional

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [MulOneClass A]

@[simp]
theorem connectedCorrelation_one_left (f : NormalizedFunctional A) (a : A) :
    connectedCorrelation f 1 a = 0 := by
  change f (1 * a) - f.toContinuousLinearMap 1 * f a = 0
  simp only [one_mul, f.map_one, sub_self]

@[simp]
theorem connectedCorrelation_one_right (f : NormalizedFunctional A) (a : A) :
    connectedCorrelation f a 1 = 0 := by
  change f (a * 1) - f a * f.toContinuousLinearMap 1 = 0
  simp only [mul_one, f.map_one, sub_self]

end NormalizedFunctional
