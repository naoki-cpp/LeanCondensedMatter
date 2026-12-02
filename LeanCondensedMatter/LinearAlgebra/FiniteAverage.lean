import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Finite weighted averages

The linear weighted sum and its normalized bilinear decomposition are independent
of Hamiltonians, operator multiplication and positivity of the weights.
-/

namespace LinearMap

open scoped BigOperators

noncomputable section

section ScalarWeights

variable {R Ω : Type*} [CommSemiring R] [Fintype Ω] (w : Ω → R)

/-- A finite scalar-weighted sum of module-valued families. -/
noncomputable def finiteWeightedSum {E : Type*} [AddCommMonoid E] [Module R E] :
    (Ω → E) →ₗ[R] E where
  toFun response := ∑ ω, w ω • response ω
  map_add' left right := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c response := by simp [Finset.smul_sum, smul_smul, mul_comm]

theorem finiteWeightedSum_apply {E : Type*} [AddCommMonoid E] [Module R E]
    (response : Ω → E) : finiteWeightedSum w response = ∑ ω, w ω • response ω := rfl

/-- Every linear map commutes with a finite weighted sum. -/
theorem map_finiteWeightedSum {E F : Type*}
    [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]
    (f : E →ₗ[R] F) (response : Ω → E) :
    f (finiteWeightedSum w response) = finiteWeightedSum w (fun ω => f (response ω)) := by
  change f (∑ ω, w ω • response ω) =
    ∑ ω, w ω • f (response ω)
  simp only [map_sum, map_smul]

/-- Normalization makes the finite weighted sum fix constant families. -/
theorem finiteWeightedSum_const {E : Type*} [AddCommMonoid E] [Module R E] (hweight : ∑ ω, w ω = 1) (value : E) :
    finiteWeightedSum w (fun _ => value) = value := by
  change (∑ ω, w ω • value) = value
  rw [← Finset.sum_smul, hweight, one_smul]

/-- A normalized finite average of a bilinear pairing decomposes into the pairing of
the means and the pairing of the centered fluctuations. The modules need no norm,
multiplication, or inner product. -/
theorem finiteWeightedSum_bilinear_eq_mean_add_centered {E F G : Type*}
    [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
    [AddCommGroup G] [Module R G]
    (hweight : ∑ ω, w ω = 1)
    (B : E →ₗ[R] F →ₗ[R] G) (left : Ω → E) (right : Ω → F) :
    finiteWeightedSum w (fun ω => B (left ω) (right ω)) =
      B (finiteWeightedSum w left) (finiteWeightedSum w right) +
        finiteWeightedSum w (fun ω =>
          B (left ω - finiteWeightedSum w left) (right ω - finiteWeightedSum w right)) := by
  let x := finiteWeightedSum w left
  let y := finiteWeightedSum w right
  have hright : finiteWeightedSum w (fun ω => B (left ω) y) = B x y :=
    (map_finiteWeightedSum w (B.flip y) left).symm
  have hleft : finiteWeightedSum w (fun ω => B x (right ω)) = B x y :=
    (map_finiteWeightedSum w (B x) right).symm
  have hcenter :
      (fun ω => B (left ω - x) (right ω - y)) =
        (fun ω => B (left ω) (right ω)) - (fun ω => B (left ω) y) -
          (fun ω => B x (right ω)) + (fun _ => B x y) := by
    funext ω
    simp only [Pi.sub_apply, Pi.add_apply, map_sub, LinearMap.sub_apply]
    abel
  change finiteWeightedSum w (fun ω => B (left ω) (right ω)) =
    B x y + finiteWeightedSum w (fun ω => B (left ω - x) (right ω - y))
  rw [hcenter, map_add, map_sub, map_sub, hright, hleft, finiteWeightedSum_const w hweight]
  abel

end ScalarWeights

variable {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)

/-- A finite real-weighted sum of complex-module-valued families. -/
noncomputable def finiteWeightedAverage {E : Type*} [AddCommMonoid E] [Module ℂ E] :
    (Ω → E) →ₗ[ℂ] E :=
  finiteWeightedSum (fun ω => (w ω : ℂ))

/-- Normalized real weights fix constant families. -/
theorem finiteWeightedAverage_const {E : Type*} [AddCommMonoid E] [Module ℂ E]
    (hsum : ∑ ω, w ω = 1) (value : E) :
    finiteWeightedAverage w (fun _ => value) = value :=
  finiteWeightedSum_const _ (by
    simpa only [map_sum, map_one] using
      congrArg (Complex.ofRealHom : ℝ →+* ℂ) hsum) value

/-- A finite real-weighted average commutes with a compatible star operation. -/
theorem finiteWeightedAverage_star {E : Type*}
    [AddCommMonoid E] [Module ℂ E] [StarAddMonoid E] [StarModule ℂ E]
    (response : Ω → E) :
    finiteWeightedAverage w (fun ω => star (response ω)) =
      star (finiteWeightedAverage w response) := by
  change (∑ ω, (w ω : ℂ) • star (response ω)) =
    star (∑ ω, (w ω : ℂ) • response ω)
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp

end

end LinearMap
