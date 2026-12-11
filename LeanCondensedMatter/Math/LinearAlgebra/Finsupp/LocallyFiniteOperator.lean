import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum

set_option linter.style.header false

/-!
# Finite-support identities for free-module endomorphisms

The hopping operator is an ordinary linear endomorphism of the free module.
Its columns are finitely supported by construction. Local continuity on an
infinite index type uses an explicit finite incident set for the chosen index;
finite-volume operators do not carry redundant support data.
-/

open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearMap

section Semiring

variable {R Site : Type*} [CommSemiring R]

/-- Matrix entry in the canonical coordinate basis (target x, source y). -/
noncomputable abbrev amplitude (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) : R :=
  K (Finsupp.single y 1) x

/-- The ordinary linear endomorphism determined by a finite matrix. -/
noncomputable def ofFiniteAmplitudes [Fintype Site] (A : Site → Site → R) :
    (Site →₀ R) →ₗ[R] (Site →₀ R) :=
  (Finsupp.lift (Site →₀ R) R Site)
    (fun y => Finsupp.equivFunOnFinite.symm (fun x => A x y))

@[simp]
theorem ofFiniteAmplitudes_apply [Fintype Site] (A : Site → Site → R) (x y : Site) :
    (ofFiniteAmplitudes A).amplitude x y = A x y := by
  classical
  simp [amplitude, ofFiniteAmplitudes, Finsupp.lift_apply]

/-- Hermiticity of the coefficient matrix. -/
def HasHermitianAmplitudes [Star R] (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) : Prop :=
  ∀ x y : Site, star (K.amplitude x y) = K.amplitude y x

end Semiring

section Ring

variable {R Site : Type*} [CommRing R]

/-- The antisymmetric pair of matrix elements at indices `x` and `y`:

`h_xy |x⟩⟨y| - h_yx |y⟩⟨x|`.
-/
noncomputable def bondOperator (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) :
    (Site →₀ R) →ₗ[R] (Site →₀ R) :=
  K.amplitude x y • Finsupp.matrixUnit x y - K.amplitude y x • Finsupp.matrixUnit y x

/-- Reversing the bond orientation negates the one-particle bond operator. -/
theorem bondOperator_swap (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) :
    K.bondOperator y x = -K.bondOperator x y := by
  simp [bondOperator]

/-- The commutator with a diagonal matrix unit is the negative finite sum of antisymmetric pairs. -/
theorem lie_matrixUnit_self (K : (Site →₀ R) →ₗ[R] (Site →₀ R))
    (x : Site) (incident : Finset Site)
    (hincident : ∀ y ∉ incident, K.amplitude x y = 0 ∧ K.amplitude y x = 0) :
    ⁅K, (Finsupp.matrixUnit (R := R) x x)⁆ =
      -∑ y ∈ incident, K.bondOperator x y := by
  classical
  let column (y : Site) := K (Finsupp.single y 1)
  have hsingle (y : Site) (c : R) :
      K (Finsupp.single y c) = c • column y := by
    change K (Finsupp.single y c) = c • K (Finsupp.single y 1)
    rw [← map_smul]
    congr 1
    ext z
    simp [Finsupp.single_apply, mul_ite]
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    bondOperator, amplitude, Finset.sum_sub_distrib, neg_sub]
  apply Finsupp.basisSingleOne.ext
  intro z
  simp only [Finsupp.coe_basisSingleOne]
  ext i
  simp only [LinearMap.sub_apply, Finsupp.sub_apply]
  congr 1
  · by_cases hz : z = x
    · subst z
      by_cases hi : i ∈ incident
      · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi]
      · have hzero : column x i = 0 := (hincident i hi).2
        simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi, hzero]
    · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Ne.symm hz]
  · by_cases hi : x = i
    · subst i
      by_cases hz : z ∈ incident
      · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz]
      · have hzero : column z x = 0 := (hincident z hz).1
        simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz, hzero]
    · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply, hi]


end Ring

end LinearMap
