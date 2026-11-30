import LeanCondensedMatter.QuantumTheory.DensityOperator.Normalize
import LeanCondensedMatter.Analysis.FunctionalCalculus.CFC
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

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
  have hcompact_u : IsCompactOperator (u : H →L[ℂ] H) := by
    change IsCompactOperator (gibbsOp hamiltonian β)
    exact hcompact
  have hcompact_one : IsCompactOperator (1 : H →L[ℂ] H) := by
    have hcompact_inv_mul :
        IsCompactOperator ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) := by
      change IsCompactOperator (⇑(↑u⁻¹ : H →L[ℂ] H) ∘ ⇑(u : H →L[ℂ] H))
      exact hcompact_u.clm_comp (↑u⁻¹ : H →L[ℂ] H)
    exact u.inv_val ▸ hcompact_inv_mul
  have hone : (⇑(1 : H →L[ℂ] H)) = (id : H → H) := by
    rfl
  apply FiniteDimensional.of_isCompactOperator_id
  rw [← hone]
  exact hcompact_one

/-- `gibbsOp` is positive. -/
theorem gibbsOp_isPositive (hamiltonian : Observable H) (β : ℝ) : (gibbsOp hamiltonian β).IsPositive := by
  rw [gibbsOp, ← nonneg_iff_isPositive]
  exact cfc_nonneg (fun x _ => (Real.exp_pos _).le)

/-- On a nontrivial Hilbert space, the Gibbs operator is nonzero because it is invertible. -/
theorem gibbsOp_ne_zero [Nontrivial H] (hamiltonian : Observable H) (β : ℝ) :
    gibbsOp hamiltonian β ≠ 0 := by
  change (gibbsOpUnit hamiltonian β : H →L[ℂ] H) ≠ 0
  exact Units.ne_zero _

/-- In finite dimension, the Gibbs operator carries canonical positive spectral-trace-class data. -/
theorem gibbsOp_spectralTraceClass [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    SpectralTraceClass (gibbsOp hamiltonian β) := by
  have hcompact : IsCompactOperator (gibbsOp hamiltonian β) :=
    isCompactOperator_of_locallyCompactSpace_dom _
  have hsummable : HasSummableRealEigenvalues (gibbsOp hamiltonian β) := by
    letI : Finite (EigenvectorIndex (gibbsOp hamiltonian β)) :=
      (orthonormal_eigenvectorFamily hcompact
        (gibbsOp_isPositive hamiltonian β).isSelfAdjoint.isSymmetric).linearIndependent.finite
    exact Summable.of_finite
  exact SpectralTraceClass.ofPositive hcompact (gibbsOp_isPositive hamiltonian β) hsummable

/-- The normalized bounded-Hamiltonian Gibbs density operator. -/
noncomputable def gibbsState [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) : DensityOperator H :=
  DensityOperator.normalizePositive
    (gibbsOp hamiltonian β) (gibbsOp_isPositive hamiltonian β)
    (gibbsOp_spectralTraceClass hamiltonian β).isTraceClass (gibbsOp_ne_zero hamiltonian β)

@[simp]
theorem gibbsState_op [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    (gibbsState hamiltonian β).op =
      (spectralTrace (gibbsOp hamiltonian β))⁻¹ • gibbsOp hamiltonian β := by
  rw [gibbsState, DensityOperator.normalizePositive_op,
    ← IsTraceClass.traceNorm_eq_realTrace _ (gibbsOp_isPositive hamiltonian β),
    (gibbsOp_spectralTraceClass hamiltonian β).traceNorm_eq_spectralTrace (gibbsOp_isPositive hamiltonian β)]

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
      (((spectralTrace (gibbsOp hamiltonian β))⁻¹ : ℝ) • (Real.exp (-β * E) : ℂ)) • v := by
  rw [gibbsState_op hamiltonian β, smul_apply, gibbsOp_apply_eigenvector hamiltonian β hv]
  exact (smul_assoc ((spectralTrace (gibbsOp hamiltonian β))⁻¹ : ℝ)
    (Real.exp (-β * E) : ℂ) v).symm

end QuantumTheory
