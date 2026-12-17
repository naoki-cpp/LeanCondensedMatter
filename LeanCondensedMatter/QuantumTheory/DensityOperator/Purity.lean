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
  Complex.selfAdjointEquiv ⟨ρ.expectation ρ.op,
    ρ.expectation_isSelfAdjoint_of_isSymmetric ρ.isSymmetric⟩

/-- The expectation of the density operator itself is its purity. -/
@[simp]
theorem DensityOperator.expectation_op (ρ : DensityOperator H) :
    ρ.expectation ρ.op = (purity ρ : ℂ) :=
  (Complex.coe_selfAdjointEquiv
    ⟨ρ.expectation ρ.op, ρ.expectation_isSelfAdjoint_of_isSymmetric ρ.isSymmetric⟩).symm

/-- The squared spectral eigenvalues sum to the trace purity. -/
theorem DensityOperator.hasSum_eigenvalue_sq (ρ : DensityOperator H) :
    HasSum (fun a : EigenvectorIndex ρ.op => a.1.1 ^ 2) (purity ρ) := by
  apply Complex.hasSum_ofReal.mp
  rw [← ρ.expectation_op]
  exact HasSum.congr_fun (ρ.hasSum_expectation_term ρ.op) fun a => by
    have ha :
        ρ.op (eigenvectorFamily ρ.isTraceClass.isCompact a) =
          (a.1.1 : ℂ) • eigenvectorFamily ρ.isTraceClass.isCompact a := by
      simpa using apply_eigenvectorFamily ρ.isTraceClass.isCompact a
    rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric).1 a]
    norm_num
    ring

/-- A normalized density operator has strictly positive purity, even in infinite dimension. -/
theorem purity_pos (ρ : DensityOperator H) : 0 < purity ρ := by
  obtain ⟨a⟩ : Nonempty (EigenvectorIndex ρ.op) := not_isEmpty_iff.mp fun _ => by
    simpa using ρ.hasSum_eigenvalues_eq_one.tsum_eq
  rw [← ρ.hasSum_eigenvalue_sq.tsum_eq]
  exact ρ.hasSum_eigenvalue_sq.summable.tsum_pos (fun b => sq_nonneg b.1.1) a
    (sq_pos_of_ne_zero a.1.2)

/-- Purity is at most one. -/
theorem purity_le_one (ρ : DensityOperator H) : purity ρ ≤ 1 := by
  refine hasSum_le (fun a => ?_) ρ.hasSum_eigenvalue_sq ρ.hasSum_eigenvalues_eq_one
  simpa only [sq] using mul_le_of_le_one_right (eigenvalue_nonneg_of_isPositive ρ.pos a)
    (Real.weight_le_of_hasSum ρ.hasSum_eigenvalues_eq_one (eigenvalue_nonneg_of_isPositive ρ.pos) a)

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
    obtain ⟨a0, ha0, huniq⟩ := Real.exists_unique_index_of_hasSum_sq_eq_one
      (fun a : EigenvectorIndex ρ.op => a.1.1)
      (fun a => lt_of_le_of_ne (eigenvalue_nonneg_of_isPositive ρ.pos a) (Ne.symm a.1.2))
      ρ.hasSum_eigenvalues_eq_one (hpurity ▸ ρ.hasSum_eigenvalue_sq)
    letI : Unique (EigenvectorIndex ρ.op) := { default := a0, uniq := huniq }
    let ψ : ↥(Metric.sphere (0 : H) 1) :=
      ⟨eigenvectorFamily ρ.isTraceClass.isCompact (default : EigenvectorIndex ρ.op),
        by simpa only [Metric.mem_sphere, dist_zero_right] using
          (orthonormal_eigenvectorFamily ρ.isTraceClass.isCompact ρ.isSymmetric).1 (default : EigenvectorIndex ρ.op)⟩
    refine ⟨ψ, ?_⟩
    apply DensityOperator.ext
    change ρ.op = InnerProductSpace.rankOne ℂ ψ.1 ψ.1
    ext x
    simp only [InnerProductSpace.rankOne_apply]
    have hsum := hasSum_eigenvectorFamily
      ρ.isTraceClass.isCompact ρ.isSymmetric x
    rw [← hsum.tsum_eq]
    rw [tsum_eq_single (default : EigenvectorIndex ρ.op) (fun b hb =>
      absurd (Subsingleton.elim b (default : EigenvectorIndex ρ.op)) hb)]
    rw [show (default : EigenvectorIndex ρ.op).1.1 = 1 from ha0]
    simp [ψ]

end QuantumTheory
