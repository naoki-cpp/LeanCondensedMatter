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

/-- The spectral representation of purity. -/
theorem purity_eq_tsum (ρ : DensityOperator H) :
    purity ρ = ∑' a : EigenvectorIndex ρ.op, a.1.1 ^ 2 :=
  ρ.hasSum_eigenvalue_sq.tsum_eq.symm

/-- Purity is nonnegative. -/
theorem purity_nonneg (ρ : DensityOperator H) : 0 ≤ purity ρ := by
  rw [purity_eq_tsum]
  exact tsum_nonneg fun a => sq_nonneg a.1.1

/-- Purity is at most one. -/
theorem purity_le_one (ρ : DensityOperator H) : purity ρ ≤ 1 := by
  have heigen : Summable (fun a : EigenvectorIndex ρ.op => a.1.1) :=
    ρ.hasSum_eigenvalues_eq_one.summable
  rw [purity_eq_tsum]
  calc
    (∑' a : EigenvectorIndex ρ.op, a.1.1 ^ 2) ≤
        ∑' a : EigenvectorIndex ρ.op, a.1.1 :=
      ρ.hasSum_eigenvalue_sq.summable.tsum_mono heigen
        (fun a => by nlinarith [eigenvalue_nonneg_of_isPositive ρ.pos a, Real.weight_le_of_hasSum ρ.hasSum_eigenvalues_eq_one (eigenvalue_nonneg_of_isPositive ρ.pos) a])
    _ = 1 := ρ.hasSum_eigenvalues_eq_one.tsum_eq

/-- A rank-one density operator has purity one. -/
theorem purity_pure (ψ : ↥(Metric.sphere (0 : H) 1)) : purity (pure ψ) = 1 := by
  apply Complex.ofReal_injective
  rw [← (pure ψ).expectation_op,
    DensityOperator.expectation_pure ψ (pure ψ).op]
  change inner ℂ ψ.1 ((InnerProductSpace.rankOne ℂ ψ.1 ψ.1) ψ.1) = 1
  simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, (norm_eq_of_mem_sphere ψ)]

/-- A density operator with purity one is a physical pure state. -/
theorem isPureDensity_of_purity_eq_one (ρ : DensityOperator H)
    (hpurity : purity ρ = 1) : IsPureDensity ρ := by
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

/-- A density operator is physically pure exactly when its spectral purity is one. -/
theorem isPureDensity_iff_purity_eq_one (ρ : DensityOperator H) :
    IsPureDensity ρ ↔ purity ρ = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact purity_pure ψ
  · exact isPureDensity_of_purity_eq_one ρ

end QuantumTheory
