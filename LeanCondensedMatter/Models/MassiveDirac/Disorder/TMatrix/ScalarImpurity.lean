import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix

set_option linter.style.header false

/-!
# Scalar-impurity T-matrix with a supplied Green loop

Onoda–Sugimoto–Nagaosa, Phys. Rev. Lett. 97, 126602 (2006), Eqs. (12)–(13),
doi:10.1103/PhysRevLett.97.126602, use the single-impurity T-matrix
`T = v_imp (1 - v_imp G_loop)⁻¹` and the density-linear self-energy `Σ_T = n_imp T`.
Their subscript 0 means zero electric field, not zero disorder. Here the loop is
supplied, not solved self-consistently with their Dyson equation (5).
No spectral regulator, momentum measure or cutoff is chosen here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter Topology

/-- Scalar-impurity parameters kept separate from the choice of Green loop. -/
structure ScalarImpurityParameters where
  /-- Impurity density `n_imp`, kept separate from the aggregate Born disorder strength. -/
  impurityDensity : ℝ
  /-- Scalar single-impurity potential strength `v_imp`. -/
  impurityStrength : ℝ
  /-- The impurity density is positive. -/
  impurityDensity_pos : 0 < impurityDensity
  /-- The scalar impurity potential is nonzero. -/
  impurityStrength_ne_zero : impurityStrength ≠ 0

/-- Matrix shifted by a supplied Green loop, `1 - v_imp G_loop`. -/
def ScalarImpurityParameters.shiftMatrix
    (params : ScalarImpurityParameters) (greenLoop : Matrix2) : Matrix2 :=
  1 - (params.impurityStrength : ℂ) • greenLoop

/-- Scalar-impurity T-matrix `T = v_imp (1 - v_imp G_loop)⁻¹`. -/
noncomputable def ScalarImpurityParameters.tMatrix
    (params : ScalarImpurityParameters) (greenLoop : Matrix2)
    (hinvertible : IsUnit (params.shiftMatrix greenLoop)) : Matrix2 :=
  QuantumTheory.Transport.scalarImpurityTMatrix
    (params.impurityStrength : ℂ) greenLoop hinvertible

/-- T-matrix self-energy `Σ_T = n_imp T`, with density and single-impurity strength kept distinct. -/
noncomputable def ScalarImpurityParameters.selfEnergy
    (params : ScalarImpurityParameters) (greenLoop : Matrix2)
    (hinvertible : IsUnit (params.shiftMatrix greenLoop)) : Matrix2 :=
  (params.impurityDensity : ℂ) • params.tMatrix greenLoop hinvertible

/-- Two iterations of the single-impurity scattering equation separate the mean potential,
the quadratic term and all further scattering. With a clean loop, the quadratic term
is the non-self-consistent Born self-energy for `W = n_imp v_imp²`. -/
theorem ScalarImpurityParameters.selfEnergy_eq_meanPotential_add_quadratic_add_rescattering
    (params : ScalarImpurityParameters) (greenLoop : Matrix2)
    (hinvertible : IsUnit (params.shiftMatrix greenLoop)) :
    params.selfEnergy greenLoop hinvertible =
      ((params.impurityDensity * params.impurityStrength : ℝ) : ℂ) • (1 : Matrix2) +
      ((params.impurityDensity * params.impurityStrength ^ 2 : ℝ) : ℂ) • greenLoop +
      ((params.impurityDensity * params.impurityStrength ^ 2 : ℝ) : ℂ) •
        (greenLoop ^ 2 * params.tMatrix greenLoop hinvertible) := by
  unfold selfEnergy tMatrix
  have h := Transport.scalarImpurityTMatrix_fixedPoint
    (params.impurityStrength : ℂ) greenLoop hinvertible
  conv_lhs => rw [h, h]
  simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_smul, pow_two, mul_assoc,
    Complex.ofReal_mul, add_assoc]

/-- The shift is invertible near zero for each fixed loop, including at zero itself.
The raw strength varies independently of the nonzero-strength field in the parameters. -/
theorem eventually_isUnit_scalarImpurityShiftMatrix (greenLoop : Matrix2) :
    ∀ᶠ v : ℝ in 𝓝 0, IsUnit ((1 : Matrix2) - (v : ℂ) • greenLoop) := by
  have h : Continuous (fun v : ℝ => (1 : Matrix2) - (v : ℂ) • greenLoop) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    h.matrix_det.continuousAt.eventually_ne (x := 0) (y := 0) (by simp)

end

end QuantumTheory.Models.MassiveDirac
