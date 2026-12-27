import LeanCondensedMatter.Math.Analysis.InfiniteSum.Normalization
import LeanCondensedMatter.QuantumTheory.DensityOperator.Pure
import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation

/-!
# Purity of density operators

Purity is the real trace of the square of a density operator.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The purity of a density operator, `Tr(ρ²)`. -/
noncomputable def purity (ρ : DensityOperator H) : ℝ :=
  ρ.realExpectation ⟨ρ.op, ρ.isSelfAdjoint⟩

/-- The expectation of the density operator itself is its purity. -/
@[simp]
theorem DensityOperator.expectation_op (ρ : DensityOperator H) :
    ρ.expectation ρ.op = (purity ρ : ℂ) :=
  (ρ.coe_realExpectation ⟨ρ.op, ρ.isSelfAdjoint⟩).symm

/-- The squared spectral eigenvalues sum to the trace purity. -/
theorem DensityOperator.hasSum_eigenvalue_sq (ρ : DensityOperator H) :
    HasSum (fun a : EigenvectorIndex ρ.isTraceClass.isCompact => a.1.1 ^ 2) (purity ρ) := by
  refine HasSum.congr_fun (ρ.hasSum_real_expectation ⟨ρ.op, ρ.isSelfAdjoint⟩) fun a => ?_
  rw [diagonalExpectationValue_of_apply_eq_smul ρ.isSelfAdjoint
    (apply_eigenvectorFamily ρ.isTraceClass.isCompact a)
    ((orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric).1 a), sq]

/-- A normalized density operator has strictly positive purity, even in infinite dimension. -/
theorem purity_pos (ρ : DensityOperator H) : 0 < purity ρ := by
  obtain ⟨a⟩ : Nonempty (EigenvectorIndex ρ.isTraceClass.isCompact) := not_isEmpty_iff.mp fun _ => by
    simpa using ρ.hasSum_eigenvalues_eq_one.tsum_eq
  rw [← ρ.hasSum_eigenvalue_sq.tsum_eq]
  exact ρ.hasSum_eigenvalue_sq.summable.tsum_pos (fun b => sq_nonneg b.1.1) a
    (sq_pos_of_ne_zero a.1.2)

/-- Purity is at most one. -/
theorem purity_le_one (ρ : DensityOperator H) : purity ρ ≤ 1 := by
  refine hasSum_le (fun a => ?_) ρ.hasSum_eigenvalue_sq ρ.hasSum_eigenvalues_eq_one
  simpa only [sq] using mul_le_of_le_one_right (eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos a)
    (le_hasSum ρ.hasSum_eigenvalues_eq_one a (fun j _ => eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos j))

/-- A rank-one density operator has purity one. -/
theorem purity_pure (ψ : ↥(Metric.sphere (0 : H) 1)) : purity (pure ψ) = 1 := by
  apply Complex.ofReal_injective
  rw [← (pure ψ).expectation_op,
    DensityOperator.expectation_pure ψ (pure ψ).op]
  change inner ℂ ψ.1 ((InnerProductSpace.rankOne ℂ ψ.1 ψ.1) ψ.1) = 1
  simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, (norm_eq_of_mem_sphere ψ)]

/-- A density operator is physically pure exactly when its spectral purity is one. -/
theorem isPureDensity_iff_purity_eq_one (ρ : DensityOperator H) :
    IsPureDensity ρ ↔ purity ρ = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact purity_pure ψ
  · intro hpurity
    classical
    obtain ⟨a, ha, _⟩ := Real.exists_unique_index_of_hasSum_sq_eq_one
      (fun a : EigenvectorIndex ρ.isTraceClass.isCompact => a.1.1)
      (fun a => lt_of_le_of_ne (eigenvalue_nonneg_of_isPositive ρ.isTraceClass.isCompact ρ.pos a) (Ne.symm a.1.2))
      ρ.hasSum_eigenvalues_eq_one (hpurity ▸ ρ.hasSum_eigenvalue_sq)
    let ψ : ↥(Metric.sphere (0 : H) 1) := ⟨eigenvectorFamily ρ.isTraceClass.isCompact a,
      by simpa only [Metric.mem_sphere, dist_zero_right] using
        (orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric).1 a⟩
    refine ⟨ψ, ρ.eq_pure_of_apply_eq_self ψ ?_⟩
    simpa [ψ, ha] using apply_eigenvectorFamily ρ.isTraceClass.isCompact a

end QuantumTheory
