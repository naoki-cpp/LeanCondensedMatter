import LeanCondensedMatter.Math.Analysis.Fourier.PauliHarmonics
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Transport.Disorder.Ladder
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Isotropic in-plane ladder coefficient algebra

A two-component rung `r = (X,Y)` acts through the matrix
`[[X, -Y], [Y, X]]`. The canonical action, determinant, generic
resummation bridge, and convergence statements use the full coefficient
vector. The fixed-point solution for the first Cartesian basis vector is
explicit when the shifted determinant is nonzero.
-/

namespace QuantumTheory.Transport

noncomputable section

open Filter
open scoped Interval

/-- Two complex coefficients indexed by the in-plane Cartesian directions. -/
abbrev InPlaneCoefficientVector := Fin 2 → ℂ

/-- In-plane coefficient vector with components `(x,y)`. -/
def inPlaneCoefficientVector (x y : ℂ) : InPlaneCoefficientVector := ![x, y]

/-- The matrix `[[X,-Y],[Y,X]]` of a two-component coefficient vector `(X,Y)`.
It is invariant under conjugation by planar rotations; no orthogonality or unitarity is imposed. -/
def inPlaneIsotropicMatrix (rung : InPlaneCoefficientVector) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![rung 0, -(rung 1); rung 1, rung 0]

@[simp] theorem inPlaneIsotropicMatrix_apply_x_x (rung : InPlaneCoefficientVector) :
    inPlaneIsotropicMatrix rung 0 0 = rung 0 := rfl

@[simp] theorem inPlaneIsotropicMatrix_apply_x_y (rung : InPlaneCoefficientVector) :
    inPlaneIsotropicMatrix rung 0 1 = -(rung 1) := rfl

@[simp] theorem inPlaneIsotropicMatrix_apply_y_x (rung : InPlaneCoefficientVector) :
    inPlaneIsotropicMatrix rung 1 0 = rung 1 := rfl

@[simp] theorem inPlaneIsotropicMatrix_apply_y_y (rung : InPlaneCoefficientVector) :
    inPlaneIsotropicMatrix rung 1 1 = rung 0 := rfl

/-- In-plane ladder action on the complete coefficient vector. -/
def inPlaneLadderAction
    (rung coefficients : InPlaneCoefficientVector) : InPlaneCoefficientVector :=
  (inPlaneIsotropicMatrix rung).mulVec coefficients

/-- The two-component ladder as a bounded complex-linear endomorphism, suitable for
the generic ladder resummation API. -/
noncomputable def inPlaneLadderCLM
    (rung : InPlaneCoefficientVector) :
    InPlaneCoefficientVector →L[ℂ] InPlaneCoefficientVector :=
  LinearMap.toContinuousLinearMap (Matrix.mulVecLin (inPlaneIsotropicMatrix rung))

@[simp]
theorem inPlaneLadderCLM_apply
    (rung coefficients : InPlaneCoefficientVector) :
    inPlaneLadderCLM rung coefficients = inPlaneLadderAction rung coefficients :=
  rfl

/-- The represented isotropic matrix depends continuously on the full coefficient vector. -/
theorem continuous_inPlaneIsotropicMatrix :
    Continuous inPlaneIsotropicMatrix := by
  apply continuous_matrix
  simp only [Fin.forall_fin_two]
  exact ⟨⟨continuous_apply 0, (continuous_apply 1).neg⟩, ⟨continuous_apply 1, continuous_apply 0⟩⟩

@[simp]
theorem inPlaneLadderAction_apply_x
    (rung coefficients : InPlaneCoefficientVector) :
    inPlaneLadderAction rung coefficients 0 =
      rung 0 * coefficients 0 - rung 1 * coefficients 1 := by
  simp [inPlaneLadderAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    inPlaneIsotropicMatrix, sub_eq_add_neg]

@[simp]
theorem inPlaneLadderAction_apply_y
    (rung coefficients : InPlaneCoefficientVector) :
    inPlaneLadderAction rung coefficients 1 =
      rung 1 * coefficients 0 + rung 0 * coefficients 1 := by
  simp [inPlaneLadderAction, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    inPlaneIsotropicMatrix]

/-- Convergence of rung and coefficient vectors propagates to the complete ladder action. -/
theorem tendsto_inPlaneLadderAction
    {ι : Type*} {l : Filter ι} {rung coefficients : ι → InPlaneCoefficientVector}
    {rung₀ coefficients₀ : InPlaneCoefficientVector} (hrung : Tendsto rung l (nhds rung₀))
    (hcoefficients : Tendsto coefficients l (nhds coefficients₀)) :
    Tendsto (fun a => inPlaneLadderAction (rung a) (coefficients a)) l
      (nhds (inPlaneLadderAction rung₀ coefficients₀)) := by
  have h : Continuous (fun x : InPlaneCoefficientVector × InPlaneCoefficientVector =>
      inPlaneLadderAction x.1 x.2) :=
    (continuous_inPlaneIsotropicMatrix.comp continuous_fst).matrix_mulVec continuous_snd
  simpa only [Function.comp_def] using (h.tendsto (rung₀, coefficients₀)).comp (hrung.prodMk_nhds hcoefficients)

/-- Integrating the in-plane ladder action against a fixed coefficient vector amounts to
integrating its rung vector. Integrability and the integral identity share the same hypotheses. -/
theorem inPlaneLadderAction_integrable_and_integral_eq
    (rung : ℝ → InPlaneCoefficientVector) (coefficients : InPlaneCoefficientVector)
    (a b : ℝ) (hrung : ∀ i, IntervalIntegrable (fun p => rung p i) MeasureTheory.volume a b)
    (direction : Fin 2) :
    IntervalIntegrable (fun p => inPlaneLadderAction (rung p) coefficients direction)
      MeasureTheory.volume a b ∧
    (∫ p in a..b, inPlaneLadderAction (rung p) coefficients direction) =
      inPlaneLadderAction (fun i => ∫ p in a..b, rung p i) coefficients direction := by
  fin_cases direction <;> simp only [Fin.zero_eta, Fin.mk_one,
    inPlaneLadderAction_apply_x, inPlaneLadderAction_apply_y]
  · exact ⟨((hrung 0).mul_const _).sub ((hrung 1).mul_const _), by
      rw [intervalIntegral.integral_sub ((hrung 0).mul_const _) ((hrung 1).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]⟩
  · exact ⟨((hrung 1).mul_const _).add ((hrung 0).mul_const _), by
      rw [intervalIntegral.integral_add ((hrung 1).mul_const _) ((hrung 0).mul_const _),
        intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]⟩

/-- Determinant of the shifted two-component ladder equation `I - L`. -/
def inPlaneLadderDeterminant (rung : InPlaneCoefficientVector) : ℂ :=
  (1 - rung 0) ^ 2 + (rung 1) ^ 2

/-- The shifted ladder endomorphism is invertible exactly when its matrix determinant is nonzero. -/
theorem inPlaneLadderShift_isUnit_iff
    (rung : InPlaneCoefficientVector) :
    IsUnit (1 - inPlaneLadderCLM rung) ↔ inPlaneLadderDeterminant rung ≠ 0 := by
  let E : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ]
      (InPlaneCoefficientVector →L[ℂ] InPlaneCoefficientVector) :=
    Matrix.toLinAlgEquiv'.trans (Module.End.toContinuousLinearMap InPlaneCoefficientVector)
  change IsUnit (1 - E (inPlaneIsotropicMatrix rung)) ↔ inPlaneLadderDeterminant rung ≠ 0
  rw [← map_one E, ← map_sub E, isUnit_map_iff E]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
  simp [inPlaneLadderDeterminant, pow_two, mul_neg]

/-- Convergence of rung vectors propagates to the shifted-ladder determinant. -/
theorem tendsto_inPlaneLadderDeterminant
    {ι : Type*} {l : Filter ι}
    {rung : ι → InPlaneCoefficientVector} {rung₀ : InPlaneCoefficientVector}
    (hrung : Tendsto rung l (nhds rung₀)) :
    Tendsto (fun a => inPlaneLadderDeterminant (rung a)) l
      (nhds (inPlaneLadderDeterminant rung₀)) := by
  have hc := tendsto_pi_nhds.mp hrung
  exact ((tendsto_const_nhds.sub (hc 0)).pow 2).add ((hc 1).pow 2)

/-- First Cartesian basis vector as the bare source. -/
def inPlaneLadderBareXSource : InPlaneCoefficientVector :=
  inPlaneCoefficientVector 1 0

/-- Exact coefficient vector of the ladder fixed point for the first Cartesian basis vector. -/
def inPlaneLadderSolvedVector (rung : InPlaneCoefficientVector) : InPlaneCoefficientVector :=
  inPlaneCoefficientVector
    ((1 - rung 0) / inPlaneLadderDeterminant rung)
    (rung 1 / inPlaneLadderDeterminant rung)

@[simp] theorem inPlaneLadderSolvedVector_apply_x (rung : InPlaneCoefficientVector) :
    inPlaneLadderSolvedVector rung 0 =
      (1 - rung 0) / inPlaneLadderDeterminant rung := rfl

@[simp] theorem inPlaneLadderSolvedVector_apply_y (rung : InPlaneCoefficientVector) :
    inPlaneLadderSolvedVector rung 1 = rung 1 / inPlaneLadderDeterminant rung := rfl

/-- Convergence of rung vectors propagates to the solved ladder vector whenever the limiting
shifted-ladder determinant is nonzero. -/
theorem tendsto_inPlaneLadderSolvedVector
    {ι : Type*} {l : Filter ι}
    {rung : ι → InPlaneCoefficientVector} {rung₀ : InPlaneCoefficientVector}
    (hrung : Tendsto rung l (nhds rung₀))
    (hdet : inPlaneLadderDeterminant rung₀ ≠ 0) :
    Tendsto
      (fun a => inPlaneLadderSolvedVector (rung a))
      l (nhds (inPlaneLadderSolvedVector rung₀)) := by
  have hcoord := tendsto_pi_nhds.mp hrung
  have hdetLimit := tendsto_inPlaneLadderDeterminant hrung
  refine tendsto_pi_nhds.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · exact (tendsto_const_nhds.sub (hcoord 0)).div hdetLimit hdet
  · exact (hcoord 1).div hdetLimit hdet

/-- A normalized transverse rung limit passes to the dressed transverse
coefficient by division by the limiting shifted-ladder determinant. Neither
the normalization scale nor the bare rung needs a separate nonzero limit. -/
theorem tendsto_inPlaneLadderSolvedVector_y_div
    {ι : Type*} {l : Filter ι} {rung : ι → InPlaneCoefficientVector} {scale : ι → ℂ}
    {b D : ℂ} (hy : Tendsto (fun q => rung q 1 / scale q) l (nhds b))
    (hdet : Tendsto (fun q => inPlaneLadderDeterminant (rung q)) l (nhds D)) (hD : D ≠ 0) :
    Tendsto (fun q => inPlaneLadderSolvedVector (rung q) 1 / scale q) l (nhds (b / D)) := by
  exact (hy.div hdet hD).congr' (.of_forall fun _ => div_right_comm _ _ _)

/-- With no transverse bare source, the transverse action equals the solved coordinate.
This is an algebraic property of the totalized formula, even at a singular rung. -/
theorem inPlaneLadderAction_solved_apply_y (rung : InPlaneCoefficientVector) :
    inPlaneLadderAction rung (inPlaneLadderSolvedVector rung) 1 =
      inPlaneLadderSolvedVector rung 1 := by
  rw [inPlaneLadderAction_apply_y, inPlaneLadderSolvedVector_apply_x, inPlaneLadderSolvedVector_apply_y]
  ring

/-- The explicit coefficient vector solves the two-component ladder fixed-point equation. -/
theorem inPlaneLadderSolvedVector_fixedPoint
    (rung : InPlaneCoefficientVector) (hdet : inPlaneLadderDeterminant rung ≠ 0) :
    inPlaneLadderSolvedVector rung =
      inPlaneLadderBareXSource + inPlaneLadderAction rung (inPlaneLadderSolvedVector rung) := by
  funext direction
  fin_cases direction
  · simp [inPlaneLadderBareXSource, inPlaneCoefficientVector]
    field_simp [hdet]
    unfold inPlaneLadderDeterminant
    ring
  · simpa [inPlaneLadderBareXSource, inPlaneCoefficientVector] using
      (inPlaneLadderAction_solved_apply_y rung).symm

/-- The explicit two-component solution is the generic algebraically resummed ladder vertex. -/
theorem inPlaneLadderSolvedVector_eq_resummedLadderVertex
    (rung : InPlaneCoefficientVector) (hunit : IsUnit (1 - inPlaneLadderCLM rung)) :
    inPlaneLadderSolvedVector rung =
      resummedLadderVertex
        (inPlaneLadderCLM rung) hunit
        inPlaneLadderBareXSource := by
  exact (eq_resummedLadderVertex_iff _ hunit _ _).mpr
    (inPlaneLadderSolvedVector_fixedPoint rung ((inPlaneLadderShift_isUnit_iff rung).mp hunit))

/-- Exact remainder after keeping the transverse coefficient once, as in
Ado et al., arXiv:1504.03658, Eqs. (9)–(11). Use the signed transverse entry of
the supplied rung: the paper uses `Gᴬ σₓ Gᴿ`. The longitudinal rung is held fixed.
No weak-disorder scaling or convergence of the ladder series is assumed. -/
theorem inPlaneLadderSolvedVector_sub_firstOrder
    (rung : InPlaneCoefficientVector)
    (hx : 1 - rung 0 ≠ 0) (hdet : inPlaneLadderDeterminant rung ≠ 0) :
    let F := (1 - rung 0)⁻¹
    inPlaneLadderSolvedVector rung - inPlaneCoefficientVector F (F ^ 2 * rung 1) =
      (-(F * rung 1) ^ 2) • inPlaneLadderSolvedVector rung := by
  intro F
  funext i
  fin_cases i <;>
    simp [F, inPlaneCoefficientVector] <;>
    field_simp [hx, hdet] <;> unfold inPlaneLadderDeterminant <;> ring

/-- With no transverse mixing, the explicit formula reduces to the scalar longitudinal
factor. At `x = 1` both expressions are totalized to zero, not a solution of the
singular ladder equation. -/
theorem inPlaneLadderSolvedVector_zero_transverse (x : ℂ) :
    inPlaneLadderSolvedVector (inPlaneCoefficientVector x 0) =
      inPlaneCoefficientVector (1 - x)⁻¹ 0 := by
  funext direction
  fin_cases direction <;> simp [inPlaneCoefficientVector, inPlaneLadderDeterminant, pow_two]


/-! ## Polar Pauli rung

[Ado et al., Eq. (9)](https://arxiv.org/pdf/1504.03658#page=4) uses `Gᴬ σₓ Gᴿ`;
for the `Gᴿ Γ Gᴬ` ladder convention, only the transverse coefficient changes sign.
The angular integral is a full `2π` integral, not a circle mean; same-side inputs are also allowed.
-/

open InternalSpace MeasureTheory ContinuousLinearMap

/-- Full-angle coefficient vector of an in-plane polar Pauli rung. -/
def pauliRungAngularCoefficient (aR aA dR dA : ℂ) : InPlaneCoefficientVector :=
  fun i => ((2 * Real.pi : ℝ) : ℂ) * pauliSandwichInPlaneCoefficients aR aA dR dA i

/-- The full-angle retarded-advanced polar Pauli rung acts through the canonical in-plane ladder
action, preserving the complete coefficient vector until the operator boundary. -/
theorem integral_inPlanePauliRung
    (aR aA bR bA dR dA : ℂ) (coefficients : InPlaneCoefficientVector) :
    (∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
      polarPauliOperator aR bR dR θ *
        inPlanePauliOperator coefficients *
        polarPauliOperator aA bA dA θ) =
      inPlanePauliOperator
        (inPlaneLadderAction (pauliRungAngularCoefficient aR aA dR dA) coefficients) := by
  let H := polarPauliInPlaneHarmonics aR bR dR aA bA dA coefficients
  let L := (Matrix.toEuclideanCLM : PauliMatrix ≃⋆ₐ[ℂ] PauliOperator).toAlgEquiv.toLinearEquiv.toLinearMap
  calc
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), (H.map L).eval θ := by
      apply intervalIntegral.integral_congr
      intro θ _
      rw [H.eval_map]
      change _ = (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (H.eval θ)
      simp only [polarPauliOperator, inPlanePauliOperator_eq_toEuclideanCLM, ← map_mul]
      rw [polarPauliMatrix_inPlane_sandwich_eq_harmonics]
    _ = _ := by
      rw [(H.map L).integral_eval, inPlanePauliOperator_eq_toEuclideanCLM]
      change (((2 * Real.pi : ℝ) : ℂ) • L H.constant) = L _
      rw [← map_smul]
      apply congrArg L
      simp [H, polarPauliInPlaneHarmonics, pauliRungAngularCoefficient, pauliSandwichInPlaneCoefficients,
        inPlaneLadderAction_apply_x, inPlaneLadderAction_apply_y, smul_add, smul_smul]
      module

/-- Full-angle trace of a polar Pauli rung with a measured in-plane Pauli vertex. -/
theorem integral_trace_inPlanePauliRung
    (measured : Fin 2) (q aL aR bL bR dL dR : ℂ)
    (coefficients : InPlaneCoefficientVector) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      finiteDimensionalOperatorTrace
        ((q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)) *
          polarPauliOperator aL bL dL θ *
          inPlanePauliOperator coefficients *
          polarPauliOperator aR bR dR θ)) =
      2 * q *
        inPlaneLadderAction
          (pauliRungAngularCoefficient aL aR dL dR) coefficients measured := by
  let rung : ℝ → PauliOperator := fun θ =>
    polarPauliOperator aL bL dL θ *
      inPlanePauliOperator coefficients *
      polarPauliOperator aR bR dR θ
  have hrungIntegrable : IntervalIntegrable rung volume 0 (2 * Real.pi) := by
    apply Continuous.intervalIntegrable
    exact ((continuous_polarPauliOperator aL bL dL).mul continuous_const).mul
      (continuous_polarPauliOperator aR bR dR)
  let L : PauliOperator →L[ℂ] ℂ :=
    finiteDimensionalOperatorTrace.comp
      (ContinuousLinearMap.mul ℂ PauliOperator (q • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) (inPlanePauli measured)))
  convert L.intervalIntegral_comp_comm hrungIntegrable using 1
  · simp only [L, rung, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]
  · dsimp only [rung]
    rw [integral_inPlanePauliRung]
    exact (trace_inPlanePauliOperator measured q
      (inPlaneLadderAction (pauliRungAngularCoefficient aL aR dL dR) coefficients)).symm

end

end QuantumTheory.Transport
