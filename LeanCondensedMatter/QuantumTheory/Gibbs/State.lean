import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic
import LeanCondensedMatter.QuantumTheory.DensityOperator.Finite
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

attribute [local instance] IsStarNormal.instContinuousFunctionalCalculus

/-!
# Gibbs density states

For bounded Hamiltonians, compactness of the invertible Gibbs operator is equivalent to finite
dimensionality. The public bounded Gibbs-state API therefore states finite dimensionality directly,
and derives compactness and spectral summability internally.
-/

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unnormalized Gibbs operator `e^{-βH}`. -/
noncomputable def gibbsOp (hamiltonian : Observable H) (β : ℝ) : H →L[ℂ] H :=
  cfc (fun x : ℝ => Real.exp (-β * x)) hamiltonian.1

/-- The Gibbs functional calculus agrees with the Banach-algebra exponential. -/
theorem gibbsOp_eq_exp (hamiltonian : Observable H) (β : ℝ) :
    gibbsOp hamiltonian β = NormedSpace.exp ((-β) • hamiltonian.1) := by
  rw [gibbsOp, cfc_comp_const_mul (-β) Real.exp hamiltonian.1 (ha := hamiltonian.2),
    CFC.real_exp_eq_normedSpace_exp (IsSelfAdjoint.smul (show IsSelfAdjoint (-β) from rfl) hamiltonian.2)]

/-- The two heat factors of the same Hamiltonian compose by addition of
their inverse-temperature parameters, including signed parameters. -/
theorem gibbsOp_mul (hamiltonian : Observable H) (a b : ℝ) :
    gibbsOp hamiltonian a * gibbsOp hamiltonian b = gibbsOp hamiltonian (a + b) := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  simp only [gibbsOp_eq_exp, neg_add, add_smul]
  exact (NormedSpace.exp_add_of_commute
    (((Commute.refl hamiltonian.1).smul_left (-a)).smul_right (-b))).symm

@[simp]
theorem gibbsOp_zero (hamiltonian : Observable H) : gibbsOp hamiltonian 0 = 1 := by
  simp [gibbsOp_eq_exp]

private noncomputable def gibbsOpUnit (hamiltonian : Observable H) (β : ℝ) : (H →L[ℂ] H)ˣ :=
  cfcUnits (fun x : ℝ => Real.exp (-β * x)) hamiltonian.1
    (fun x _ => (Real.exp_pos _).ne') (hf := by fun_prop) (ha := hamiltonian.2)

/-- The Gibbs operator acts on an energy eigenvector by the Boltzmann factor. -/
theorem gibbsOp_apply_eigenvector (hamiltonian : Observable H) (β : ℝ) {v : H} {E : ℝ}
    (hv : (hamiltonian.1 : H →ₗ[ℂ] H) v = (E : ℂ) • v) :
    gibbsOp hamiltonian β v = (Real.exp (-β * E) : ℂ) • v := by
  simpa [gibbsOp] using
    (cfc_apply_eigenvector (T := hamiltonian.1) hamiltonian.2 hv
      (f := fun x : ℝ => Real.exp (-β * x)) (by fun_prop))

/-- A complex star-algebra symmetry fixing the Hamiltonian fixes its Gibbs
operator by functoriality of the real continuous functional calculus. -/
theorem gibbsOp_fixed_of_hamiltonian_fixed
    (hamiltonian : Observable H) (β : ℝ)
    (Φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hH : Φ hamiltonian.1 = hamiltonian.1) :
    Φ (gibbsOp hamiltonian β) = gibbsOp hamiltonian β := by
  have hcontinuous : Continuous Φ :=
    (NonUnitalStarAlgHom.isometry Φ Φ.injective).continuous
  unfold gibbsOp
  rw [StarAlgHomClass.map_cfc Φ (fun x : ℝ => Real.exp (-β * x)) hamiltonian.1
    (hf := by fun_prop) (hφ := hcontinuous) (ha := hamiltonian.2)
    (hφa := by rw [hH]; exact hamiltonian.2), hH]

/-- For bounded Hamiltonians, compactness of the Gibbs operator forces finite dimension. -/
theorem finiteDimensional_of_gibbsOp_isCompact (hamiltonian : Observable H) (β : ℝ)
    (hcompact : IsCompactOperator (gibbsOp hamiltonian β)) : FiniteDimensional ℂ H := by
  let u := gibbsOpUnit hamiltonian β
  have hcompact_u : IsCompactOperator (u : H →L[ℂ] H) := hcompact
  have hmul : IsCompactOperator ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) :=
    hcompact_u.clm_comp (↑u⁻¹ : H →L[ℂ] H)
  have hone : IsCompactOperator (1 : H →L[ℂ] H) := u.inv_val ▸ hmul
  exact FiniteDimensional.of_isCompactOperator_id hone

/-- `gibbsOp` is positive. -/
theorem gibbsOp_isPositive (hamiltonian : Observable H) (β : ℝ) : (gibbsOp hamiltonian β).IsPositive := by
  rw [gibbsOp, ← nonneg_iff_isPositive]
  exact cfc_nonneg (fun x _ => (Real.exp_pos _).le)

/-- On a nontrivial Hilbert space, the Gibbs operator is nonzero because it is invertible. -/
theorem gibbsOp_ne_zero [Nontrivial H] (hamiltonian : Observable H) (β : ℝ) :
    gibbsOp hamiltonian β ≠ 0 := by
  change (gibbsOpUnit hamiltonian β : H →L[ℂ] H) ≠ 0
  exact Units.ne_zero _

/-- The finite-dimensional partition function `Z = Tr exp(-βH)`. -/
noncomputable def gibbsPartitionFunction [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) : ℝ :=
  (isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)).realTrace
    (gibbsOp_isPositive hamiltonian β).isSelfAdjoint

/-- The normalized bounded-Hamiltonian Gibbs density operator. -/
noncomputable def gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) : DensityOperator H :=
  DensityOperator.normalizePositive
    (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β)
    (isTraceClass_of_finiteDimensional _) (gibbsOp_ne_zero hamiltonian β)

@[simp]
theorem gibbsState_op [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    (gibbsState hamiltonian β).op =
      (gibbsPartitionFunction hamiltonian β)⁻¹ • gibbsOp hamiltonian β := by
  rfl

/-- The normalized Gibbs density operator is fixed by every complex
star-algebra symmetry fixing the Hamiltonian. The scalar normalization is
unchanged, and no nondegeneracy of the Hamiltonian is required. -/
theorem gibbsState_op_fixed_of_hamiltonian_fixed
    [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ)
    (Φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))
    (hH : Φ hamiltonian.1 = hamiltonian.1) :
    Φ (gibbsState hamiltonian β).op = (gibbsState hamiltonian β).op := by
  rw [gibbsState_op, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul,
    gibbsOp_fixed_of_hamiltonian_fixed hamiltonian β Φ hH]

/-- The normalized Gibbs state acts diagonally on every energy eigenvector. -/
theorem gibbsState_apply_eigenvector [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) {v : H} {E : ℝ}
    (hv : (hamiltonian.1 : H →ₗ[ℂ] H) v = (E : ℂ) • v) :
    (gibbsState hamiltonian β).op v =
      (((gibbsPartitionFunction hamiltonian β)⁻¹ : ℝ) •
        (Real.exp (-β * E) : ℂ)) • v := by
  rw [gibbsState_op hamiltonian β, smul_apply, gibbsOp_apply_eigenvector hamiltonian β hv]
  exact (smul_assoc _ _ _).symm

/-- The ordinary finite trace of the heat operator is the Gibbs partition
function embedded in the complex field. -/
theorem finiteDimensionalOperatorTrace_gibbsOp [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    finiteDimensionalOperatorTrace (gibbsOp hamiltonian β) =
      (gibbsPartitionFunction hamiltonian β : ℂ) := by
  rw [gibbsPartitionFunction, IsTraceClass.coe_realTrace,
    IsTraceClass.trace_eq_linearMap_trace, finiteDimensionalOperatorTrace_apply]

/-- Gibbs expectations in a finite Hilbert space are the normalized ordinary
trace with the heat operator on the left. -/
theorem gibbsState_expectation_eq_trace_mul_inv [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) (A : H →L[ℂ] H) :
    (gibbsState hamiltonian β).expectation A =
      finiteDimensionalOperatorTrace (gibbsOp hamiltonian β * A) *
        (finiteDimensionalOperatorTrace (gibbsOp hamiltonian β))⁻¹ := by
  rw [DensityOperator.expectation_eq_linearMap_trace]
  change finiteDimensionalOperatorTrace ((gibbsState hamiltonian β).op * A) = _
  rw [gibbsState_op, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_mul_assoc,
    map_smul, smul_eq_mul, finiteDimensionalOperatorTrace_gibbsOp]
  change ((gibbsPartitionFunction hamiltonian β)⁻¹ : ℝ) •
      finiteDimensionalOperatorTrace (gibbsOp hamiltonian β * A) = _
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  push_cast
  exact mul_comm ((gibbsPartitionFunction hamiltonian β : ℂ)⁻¹)
    (finiteDimensionalOperatorTrace (gibbsOp hamiltonian β * A))

end QuantumTheory
