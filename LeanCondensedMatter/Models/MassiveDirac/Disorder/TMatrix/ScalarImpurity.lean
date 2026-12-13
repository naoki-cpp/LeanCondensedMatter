import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Scalar-impurity T-matrix with a supplied Green loop

The scalar-impurity construction is T = v_imp (1 - v_imp G_loop)⁻¹ and Σ_T = n_imp T.
The loop is an explicit 2×2 matrix argument. Invertibility is supplied through IsUnit;
the quadratic small-strength remainder uses the same fixed loop.

The impurity-density and single-impurity-strength convention follows Onoda, Sugimoto, and Nagaosa,
Phys. Rev. Lett. 97, 126602 (2006), Eqs. (12)–(15), doi:10.1103/PhysRevLett.97.126602.
No spectral regulator, momentum measure, cutoff, or self-consistent loop is chosen here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Asymptotics Filter Topology

/-- Scalar-impurity parameters kept separate from the dressed Green-loop provenance. -/
structure ScalarImpurityParameters where
  /-- Impurity density `n_imp`, kept separate from the aggregate Born disorder strength. -/
  impurityDensity : ℝ
  /-- Scalar single-impurity potential strength `v_imp`. -/
  impurityStrength : ℝ
  /-- The impurity density is positive. -/
  impurityDensity_pos : 0 < impurityDensity
  /-- The scalar impurity potential is nonzero. -/
  impurityStrength_ne_zero : impurityStrength ≠ 0

/-- Matrix shifted by a supplied dressed Green loop, `1 - v_imp G_loop`. -/
def ScalarImpurityParameters.shiftMatrix
    (params : ScalarImpurityParameters) (greenLoop : Matrix2) : Matrix2 :=
  1 - (((params.impurityStrength : ℝ) : ℂ)) • greenLoop

/-- Scalar-impurity T-matrix `T = v_imp (1 - v_imp G_loop)⁻¹`. -/
noncomputable def ScalarImpurityParameters.tMatrix
    (params : ScalarImpurityParameters) (greenLoop : Matrix2)
    (hinvertible : IsUnit (params.shiftMatrix greenLoop)) : Matrix2 :=
  QuantumTheory.Transport.scalarImpurityTMatrix
    ((params.impurityStrength : ℝ) : ℂ) greenLoop hinvertible

/-- T-matrix self-energy `Σ_T = n_imp T`, with density and single-impurity strength kept distinct. -/
noncomputable def ScalarImpurityParameters.selfEnergy
    (params : ScalarImpurityParameters) (greenLoop : Matrix2)
    (hinvertible : IsUnit (params.shiftMatrix greenLoop)) : Matrix2 :=
  (((params.impurityDensity : ℝ) : ℂ)) • params.tMatrix greenLoop hinvertible

/-- Exact separation of the scalar mean-potential term from the T-matrix self-energy.
The first term is `n_imp v_imp I`; the second keeps the full T-matrix remainder explicit rather
than identifying the mean term with the zero-mean Born disorder self-energy. -/
theorem ScalarImpurityParameters.selfEnergy_eq_meanPotential_add_tMatrix_remainder
    (params : ScalarImpurityParameters) (greenLoop : Matrix2)
    (hinvertible : IsUnit (params.shiftMatrix greenLoop)) :
    params.selfEnergy greenLoop hinvertible =
      (((params.impurityDensity : ℝ) : ℂ)) •
          ((((params.impurityStrength : ℝ) : ℂ)) • (1 : Matrix2)) +
        (((params.impurityDensity : ℝ) : ℂ)) •
          (params.tMatrix greenLoop hinvertible -
            (((params.impurityStrength : ℝ) : ℂ)) • (1 : Matrix2)) := by
  unfold ScalarImpurityParameters.selfEnergy
  module

/-- For a fixed Green loop, the scalar-impurity shift is a unit for all impurity strengths
sufficiently close to zero. This is a family-level statement in the raw scalar strength, so the
limit point `v_imp = 0` is not excluded by `ScalarImpurityParameters.impurityStrength_ne_zero`. -/
theorem eventually_isUnit_scalarImpurityShiftMatrix (greenLoop : Matrix2) :
    ∀ᶠ impurityStrength : ℝ in 𝓝 0,
      IsUnit
        ((1 : Matrix2) - (((impurityStrength : ℝ) : ℂ)) • greenLoop) := by
  let φ : Matrix2 ≃⋆ₐ[ℂ] (DiracHilbert →L[ℂ] DiracHilbert) := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  have hcont : Continuous (fun strength : ℝ =>
      (1 : DiracHilbert →L[ℂ] DiracHilbert) - (strength : ℂ) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) greenLoop) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  have ht : Tendsto (fun strength : ℝ =>
      (1 : DiracHilbert →L[ℂ] DiracHilbert) - (strength : ℂ) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) greenLoop)
      (𝓝 0) (𝓝 1) := by
    simpa only [ContinuousAt, Complex.ofReal_zero, zero_smul, sub_zero] using
      hcont.continuousAt (x := (0 : ℝ))
  filter_upwards [ht (Units.nhds (1 : (DiracHilbert →L[ℂ] DiracHilbert)ˣ))] with strength hs
  change IsUnit ((1 : DiracHilbert →L[ℂ] DiracHilbert) -
    (strength : ℂ) • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) greenLoop) at hs
  apply (isUnit_map_iff φ ((1 : Matrix2) - (strength : ℂ) • greenLoop)).mp
  simpa only [φ, map_sub, map_one, map_smul] using hs

end

end QuantumTheory.Models.MassiveDirac
