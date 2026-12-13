import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Operator.Basic

set_option linter.style.header false

/-!
# Normalized continuous linear functionals

A continuous complex-linear functional taking a distinguished unit to one.
The normalization is `f 1 = 1`, not `‖f‖ = 1`. The interface does not require
multiplication, completeness, or positivity. On a unital C*-algebra, a state is
a positive normalized functional (Bratteli and Robinson, *Operator Algebras and
Quantum Statistical Mechanics 1*, §2.3). For continuous functionals on such an
algebra, Mathlib's `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one`
(`Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional`) characterizes positivity
using the complex order and operator norm. Its stronger hypotheses are not needed here.
-/

/-- A continuous complex-linear functional normalized at a distinguished unit. -/
@[ext] structure NormalizedFunctional (V : Type*) [NormedAddCommGroup V]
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
