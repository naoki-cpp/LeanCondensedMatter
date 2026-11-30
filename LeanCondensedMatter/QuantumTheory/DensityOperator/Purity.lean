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

/-- The squared eigenvalue family of a density operator is summable. -/
theorem DensityOperator.summable_eigenvalue_sq (ρ : DensityOperator H) :
    Summable (fun a : EigenvectorIndex ρ.op => a.1.1 ^ 2) := by
  have heigen : Summable (fun a : EigenvectorIndex ρ.op => a.1.1) :=
    ρ.hasSum_eigenvalues_eq_one.summable
  exact Summable.of_nonneg_of_le
    (fun a => sq_nonneg a.1.1)
    (fun a => by nlinarith [ρ.eigenvalue_nonneg a, ρ.eigenvalue_le_one a])
    heigen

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

/-- The spectral representation of purity. -/
theorem purity_eq_tsum (ρ : DensityOperator H) :
    purity ρ = ∑' a : EigenvectorIndex ρ.op, a.1.1 ^ 2 := by
  have hexpect := ρ.hasSum_expectation_term ρ.op
  have hpoint :
      (fun a : EigenvectorIndex ρ.op =>
        (a.1.1 : ℂ) * inner ℂ (eigenvectorFamily ρ.spectralTraceClass.compact a)
          (ρ.op (eigenvectorFamily ρ.spectralTraceClass.compact a))) =
      (fun a => ((a.1.1 ^ 2 : ℝ) : ℂ)) := by
    funext a
    have ha :
        ρ.op (eigenvectorFamily ρ.spectralTraceClass.compact a) =
          (a.1.1 : ℂ) • eigenvectorFamily ρ.spectralTraceClass.compact a := by
      simpa using apply_eigenvectorFamily ρ.spectralTraceClass.compact a
    rw [ha, inner_smul_right, inner_self_eq_norm_sq_to_K,
      eigenvectorFamily_norm_eq_one ρ a]
    norm_num
    ring
  rw [hpoint] at hexpect
  have hpurity : HasSum (fun a : EigenvectorIndex ρ.op => ((a.1.1 ^ 2 : ℝ) : ℂ))
      ((∑' a : EigenvectorIndex ρ.op, a.1.1 ^ 2 : ℝ) : ℂ) := by
    exact Complex.hasSum_ofReal.mpr ρ.summable_eigenvalue_sq.hasSum
  apply Complex.ofReal_injective
  rw [← ρ.expectation_op]
  exact hexpect.unique hpurity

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
      ρ.summable_eigenvalue_sq.tsum_mono heigen
        (fun a => by nlinarith [ρ.eigenvalue_nonneg a, ρ.eigenvalue_le_one a])
    _ = 1 := ρ.hasSum_eigenvalues_eq_one.tsum_eq

/-- A rank-one density operator has purity one. -/
theorem purity_pure (ψ : ↥(Metric.sphere (0 : H) 1)) : purity (pure ψ) = 1 := by
  apply Complex.ofReal_injective
  rw [← (pure ψ).expectation_op,
    DensityOperator.expectation_pure ψ (pure ψ).op]
  change inner ℂ ψ.1 ((InnerProductSpace.rankOne ℂ ψ.1 ψ.1) ψ.1) = 1
  simp [InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, (norm_eq_of_mem_sphere ψ)]

/-- Purity one forces every nonzero spectral eigenvalue of a density operator to equal one. -/
theorem DensityOperator.eigenvalue_eq_one_of_purity_eq_one
    (ρ : DensityOperator H) (hpurity : purity ρ = 1)
    (a : EigenvectorIndex ρ.op) : a.1.1 = 1 := by
  have heigen : Summable (fun b : EigenvectorIndex ρ.op => b.1.1) :=
    ρ.hasSum_eigenvalues_eq_one.summable
  have hgap : Summable (fun b : EigenvectorIndex ρ.op => b.1.1 - b.1.1 ^ 2) :=
    heigen.sub ρ.summable_eigenvalue_sq
  have hgap_nonneg : ∀ b : EigenvectorIndex ρ.op, 0 ≤ b.1.1 - b.1.1 ^ 2 := by
    intro b
    nlinarith [ρ.eigenvalue_nonneg b, ρ.eigenvalue_le_one b]
  have hgap_sum : (∑' b : EigenvectorIndex ρ.op, (b.1.1 - b.1.1 ^ 2)) = 0 := by
    rw [heigen.tsum_sub ρ.summable_eigenvalue_sq]
    rw [ρ.hasSum_eigenvalues_eq_one.tsum_eq]
    rw [← purity_eq_tsum, hpurity]
    norm_num
  have hle := hgap.le_tsum a (fun b _ => hgap_nonneg b)
  rw [hgap_sum] at hle
  have hpos : 0 < a.1.1 :=
    lt_of_le_of_ne (ρ.eigenvalue_nonneg a) (Ne.symm a.1.2)
  nlinarith [hgap_nonneg a]

private theorem eigenvectorIndex_nonempty_of_purity_eq_one
    (ρ : DensityOperator H) (hpurity : purity ρ = 1) :
    Nonempty (EigenvectorIndex ρ.op) := by
  classical
  by_contra hnonempty
  haveI : IsEmpty (EigenvectorIndex ρ.op) :=
    ⟨fun a => hnonempty ⟨a⟩⟩
  have hzero : purity ρ = 0 := by
    simp [purity_eq_tsum]
  linarith

private theorem eigenvectorIndex_subsingleton_of_purity_eq_one
    (ρ : DensityOperator H) (hpurity : purity ρ = 1)
    (a b : EigenvectorIndex ρ.op) : a = b := by
  classical
  by_contra hab
  have hle := ρ.summable_eigenvalue_sq.sum_le_tsum ({a, b} : Finset (EigenvectorIndex ρ.op))
    (fun c _ => sq_nonneg c.1.1)
  have ha := ρ.eigenvalue_eq_one_of_purity_eq_one hpurity a
  have hb := ρ.eigenvalue_eq_one_of_purity_eq_one hpurity b
  have hsum :
      ∑ c ∈ ({a, b} : Finset (EigenvectorIndex ρ.op)), c.1.1 ^ 2 = 2 := by
    simp [hab, ha, hb]
    norm_num
  rw [hsum] at hle
  rw [← purity_eq_tsum, hpurity] at hle
  norm_num at hle

/-- A density operator with purity one is a physical pure state. -/
theorem isPureDensity_of_purity_eq_one (ρ : DensityOperator H)
    (hpurity : purity ρ = 1) : IsPureDensity ρ := by
  classical
  have hnonempty := eigenvectorIndex_nonempty_of_purity_eq_one ρ hpurity
  let a0 : EigenvectorIndex ρ.op := Classical.choice hnonempty
  letI : Unique (EigenvectorIndex ρ.op) :=
    { default := a0
      uniq := fun a => eigenvectorIndex_subsingleton_of_purity_eq_one ρ hpurity a a0 }
  let ψ : ↥(Metric.sphere (0 : H) 1) :=
    ⟨eigenvectorFamily ρ.spectralTraceClass.compact (default : EigenvectorIndex ρ.op),
      by simpa only [Metric.mem_sphere, dist_zero_right] using
        eigenvectorFamily_norm_eq_one ρ (default : EigenvectorIndex ρ.op)⟩
  refine ⟨ψ, ?_⟩
  apply DensityOperator.ext
  change ρ.op = InnerProductSpace.rankOne ℂ ψ.1 ψ.1
  ext x
  simp only [InnerProductSpace.rankOne_apply]
  have hsum := hasSum_eigenvectorFamily
    ρ.spectralTraceClass.compact ρ.isSymmetric x
  rw [← hsum.tsum_eq]
  rw [tsum_eq_single (default : EigenvectorIndex ρ.op) (fun b hb =>
    absurd (Subsingleton.elim b (default : EigenvectorIndex ρ.op)) hb)]
  rw [ρ.eigenvalue_eq_one_of_purity_eq_one hpurity (default : EigenvectorIndex ρ.op)]
  simp [ψ]

/-- A density operator is physically pure exactly when its spectral purity is one. -/
theorem isPureDensity_iff_purity_eq_one (ρ : DensityOperator H) :
    IsPureDensity ρ ↔ purity ρ = 1 := by
  constructor
  · rintro ⟨ψ, rfl⟩
    exact purity_pure ψ
  · exact isPureDensity_of_purity_eq_one ρ

end QuantumTheory
