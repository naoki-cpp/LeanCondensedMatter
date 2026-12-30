import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic
import LeanCondensedMatter.QuantumTheory.DensityOperator.Finite
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Topology.Instances.RealVectorSpace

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
  rw [gibbsOp, gibbsOp, gibbsOp, ← cfc_mul ..]
  exact cfc_congr fun x _ => by
    rw [← Real.exp_add]
    congr 1
    ring

@[simp]
theorem gibbsOp_zero (hamiltonian : Observable H) : gibbsOp hamiltonian 0 = 1 := by
  simp [gibbsOp_eq_exp]

/-- The Gibbs operator acts on an energy eigenvector by the Boltzmann factor. -/
theorem gibbsOp_apply_eigenvector (hamiltonian : Observable H) (β : ℝ) {v : H} {E : ℝ}
    (hv : (hamiltonian.1 : H →ₗ[ℂ] H) v = (E : ℂ) • v) :
    gibbsOp hamiltonian β v = (Real.exp (-β * E) : ℂ) • v := by
  simpa [gibbsOp] using
    (cfc_apply_eigenvector (T := hamiltonian.1) hamiltonian.2 hv
      (f := fun x : ℝ => Real.exp (-β * x)) (by fun_prop))

/-- A continuous unital ring endomorphism fixing a bounded Hamiltonian fixes its heat
operator. Real inverse temperature permits both unitary and antiunitary conjugation. -/
theorem gibbsOp_fixed_of_hamiltonian_fixed
    (hamiltonian : Observable H) (β : ℝ) {F : Type*}
    [FunLike F (H →L[ℂ] H) (H →L[ℂ] H)] [RingHomClass F (H →L[ℂ] H) (H →L[ℂ] H)]
    (Φ : F) (hΦ : Continuous Φ) (hH : Φ hamiltonian.1 = hamiltonian.1) :
    Φ (gibbsOp hamiltonian β) = gibbsOp hamiltonian β := by
  letI : NormedAlgebra ℚ (H →L[ℂ] H) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [gibbsOp_eq_exp, NormedSpace.map_exp Φ hΦ, map_real_smul Φ hΦ, hH]

/-- For bounded Hamiltonians, compactness of the Gibbs operator forces finite dimension. -/
theorem finiteDimensional_of_gibbsOp_isCompact (hamiltonian : Observable H) (β : ℝ)
    (hcompact : IsCompactOperator (gibbsOp hamiltonian β)) : FiniteDimensional ℂ H := by
  have hc : IsCompactOperator (gibbsOp hamiltonian (-β) * gibbsOp hamiltonian β) :=
    hcompact.clm_comp (gibbsOp hamiltonian (-β))
  rw [gibbsOp_mul, neg_add_cancel, gibbsOp_zero] at hc
  exact FiniteDimensional.of_isCompactOperator_id hc

/-- `gibbsOp` is positive. -/
theorem gibbsOp_isPositive (hamiltonian : Observable H) (β : ℝ) : (gibbsOp hamiltonian β).IsPositive := by
  rw [gibbsOp, ← nonneg_iff_isPositive]
  exact cfc_nonneg (fun x _ => (Real.exp_pos _).le)

/-- On a nontrivial Hilbert space, the Gibbs operator is nonzero because it is invertible. -/
theorem gibbsOp_ne_zero [Nontrivial H] (hamiltonian : Observable H) (β : ℝ) :
    gibbsOp hamiltonian β ≠ 0 := by
  intro hzero
  simpa [hzero] using gibbsOp_mul hamiltonian (-β) β

/-- The finite-dimensional partition function `Z = Tr exp(-βH)`. -/
noncomputable def gibbsPartitionFunction [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) : ℝ :=
  (isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)).realTrace
    (gibbsOp_isPositive hamiltonian β).isSelfAdjoint

/-- The real trace of a finite-dimensional Gibbs operator is strictly positive. -/
theorem gibbsPartitionFunction_pos [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) :
    0 < gibbsPartitionFunction hamiltonian β := by
  let htrace := isTraceClass_of_finiteDimensional (gibbsOp hamiltonian β)
  exact htrace.realTrace_pos (gibbsOp_isPositive hamiltonian β) (gibbsOp_ne_zero hamiltonian β)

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

/-- Fixing the Hamiltonian also fixes its finite Gibbs state: the normalization is real.
This covers the unitary and antiunitary cases of equilibrium response without assuming
a nondegenerate spectrum (compare [Seemann et al., § II](https://arxiv.org/abs/1507.04947)). -/
theorem gibbsState_op_fixed_of_hamiltonian_fixed
    [Nontrivial H] [FiniteDimensional ℂ H] (hamiltonian : Observable H) (β : ℝ) {F : Type*}
    [FunLike F (H →L[ℂ] H) (H →L[ℂ] H)] [RingHomClass F (H →L[ℂ] H) (H →L[ℂ] H)]
    (Φ : F) (hΦ : Continuous Φ) (hH : Φ hamiltonian.1 = hamiltonian.1) :
    Φ (gibbsState hamiltonian β).op = (gibbsState hamiltonian β).op := by
  rw [gibbsState_op, map_real_smul Φ hΦ, gibbsOp_fixed_of_hamiltonian_fixed hamiltonian β Φ hΦ hH]

/-- Any bounded operator commuting with the Hamiltonian commutes with its normalized Gibbs
state. In particular the Hamiltonian itself does, independently of time-reversal symmetry. -/
theorem commute_gibbsState_op [Nontrivial H] [FiniteDimensional ℂ H]
    (hamiltonian : Observable H) (β : ℝ) {A : H →L[ℂ] H} (hA : Commute A hamiltonian.1) :
    Commute A (gibbsState hamiltonian β).op := by
  rw [gibbsState_op, gibbsOp_eq_exp]
  exact (hA.smul_right (-β)).exp_right.smul_right _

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
  have _htrace := trace_ne_zero hamiltonian β
  have _hZ := Complex.ofReal_ne_zero.mpr (gibbsPartitionFunction_pos hamiltonian β).ne'
  rw [DensityOperator.expectation_eq_linearMap_trace]
  change finiteDimensionalOperatorTrace ((gibbsState hamiltonian β).op * A) = _
  rw [gibbsState_op, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_mul_assoc,
    map_smul, smul_eq_mul, finiteDimensionalOperatorTrace_gibbsOp, mul_comm]
  push_cast
  rfl
where
  trace_ne_zero (A : Observable H) (t : ℝ) :
      finiteDimensionalOperatorTrace (gibbsOp A t) ≠ 0 := by
    rw [finiteDimensionalOperatorTrace_gibbsOp]
    exact Complex.ofReal_ne_zero.mpr (gibbsPartitionFunction_pos A t).ne'

end QuantumTheory
