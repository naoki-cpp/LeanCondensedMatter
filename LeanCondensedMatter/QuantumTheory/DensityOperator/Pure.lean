import LeanCondensedMatter.Analysis.Operator.TraceClass.Trace
import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic

/-!
# Pure density states

Rank-one density operators, their purity predicate, and phase equivalence of normalized representatives.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- A unit rank-one projector has no nonzero eigenvalue other than one. -/
theorem eigenspace_rankOne_eq_bot {ψ : H} (hψ : ‖ψ‖ = 1) {μ : ℂ}
    (hμ0 : μ ≠ 0) (hμ1 : μ ≠ 1) :
    Module.End.eigenspace ((InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H) μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  rw [Module.End.mem_eigenspace_iff] at hv
  simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply] at hv
  have h1 : (inner ℂ ψ v : ℂ) = μ * (inner ℂ ψ v : ℂ) := by
    have hcast := congrArg (fun w => (inner ℂ ψ w : ℂ)) hv
    simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] using hcast
  have h1' : (inner ℂ ψ v : ℂ) * (1 - μ) = 0 := by
    rw [mul_sub, mul_one, sub_eq_zero, mul_comm]
    exact h1
  have h2 : (inner ℂ ψ v : ℂ) = 0 :=
    (mul_eq_zero.mp h1').resolve_right (sub_ne_zero.mpr hμ1.symm)
  rw [h2, zero_smul] at hv
  exact (smul_eq_zero.mp hv.symm).resolve_left hμ0

omit [CompleteSpace H] in
/-- The eigenspace at eigenvalue one of a unit rank-one projector is `span {ψ}`. -/
theorem eigenspace_rankOne_one {ψ : H} (hψ : ‖ψ‖ = 1) :
    Module.End.eigenspace ((InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H) 1 =
      Submodule.span ℂ {ψ} := by
  apply le_antisymm
  · intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv
    simp only [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, one_smul] at hv
    exact Submodule.mem_span_singleton.mpr ⟨inner ℂ ψ v, hv⟩
  · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff]
    simp [ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      inner_self_eq_norm_sq_to_K, hψ]

omit [CompleteSpace H] in
/-- The eigenspace at eigenvalue one of a unit rank-one projector has dimension one. -/
theorem finrank_eigenspace_rankOne_one {ψ : H} (hψ : ‖ψ‖ = 1) :
    Module.finrank ℂ (Module.End.eigenspace
      ((InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H) (1 : ℂ)) = 1 := by
  rw [eigenspace_rankOne_one hψ]
  exact finrank_span_singleton (by rw [ne_eq, ← norm_eq_zero, hψ]; norm_num)

/-- The eigenvector index of a unit rank-one projector has a unique element. -/
@[reducible] private def uniqueEigenvectorIndexRankOne {ψ : H} (hψ : ‖ψ‖ = 1) :
    Unique (EigenvectorIndex (InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H)) where
  default := ⟨⟨1, one_ne_zero⟩, ⟨0, by
    change 0 < Module.finrank ℂ (Module.End.eigenspace
      ((InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H) (1 : ℂ))
    rw [finrank_eigenspace_rankOne_one hψ]
    norm_num⟩⟩
  uniq := by
    rintro ⟨⟨μ, hμ0⟩, i⟩
    have hμ1 : μ = 1 := by
      by_contra hne
      have hbot := eigenspace_rankOne_eq_bot (ψ := ψ) hψ (μ := (μ : ℂ))
        (by exact_mod_cast hμ0) (by exact_mod_cast hne)
      have hfr : Module.finrank ℂ (Module.End.eigenspace
          ((InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H) (μ : ℂ)) = 0 := by
        rw [hbot]
        exact finrank_bot ℂ H
      exact (Nat.not_lt_zero i.1) (hfr ▸ i.isLt)
    subst hμ1
    change (⟨⟨(1 : ℝ), hμ0⟩, i⟩ : EigenvectorIndex
      (InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H)) = _
    congr 1
    refine Fin.ext ?_
    have hfr : Module.finrank ℂ (Module.End.eigenspace
        ((InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) : H →ₗ[ℂ] H)
        (((⟨(1 : ℝ), hμ0⟩ : {γ : ℝ // γ ≠ 0}).1 : ℝ) : ℂ)) = 1 :=
      finrank_eigenspace_rankOne_one hψ
    have hilt := i.isLt
    omega

omit [CompleteSpace H] in
/-- The nonzero real eigenvalues of a unit rank-one projector are summable. -/
theorem rankOne_hasSummableRealEigenvalues {ψ : H} (hψ : ‖ψ‖ = 1) :
    HasSummableRealEigenvalues (InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H) := by
  haveI := uniqueEigenvectorIndexRankOne hψ
  exact Summable.of_finite

omit [CompleteSpace H] in
/-- A unit rank-one projector has spectral trace one. -/
theorem rankOne_spectralTrace_eq_one {ψ : H} (hψ : ‖ψ‖ = 1) :
    spectralTrace (InnerProductSpace.rankOne ℂ ψ ψ) = 1 := by
  haveI := uniqueEigenvectorIndexRankOne hψ
  change (∑' a : EigenvectorIndex
    (InnerProductSpace.rankOne ℂ ψ ψ : H →L[ℂ] H), a.1.1) = 1
  rw [tsum_eq_single (uniqueEigenvectorIndexRankOne hψ).default (fun b hb =>
    absurd (Subsingleton.elim b (uniqueEigenvectorIndexRankOne hψ).default) hb)]
  rfl

/-- A normalized pure state defines its rank-one density operator. -/
noncomputable def pure (ψ : ↥(Metric.sphere (0 : H) 1)) : DensityOperator H where
  op := InnerProductSpace.rankOne ℂ ψ.1 ψ.1
  pos := InnerProductSpace.isPositive_rankOne_self ψ.1
  isTraceClass := isTraceClass_rankOne_self ψ.1
  trace_eq_one := by
    rw [(isTraceClass_rankOne_self ψ.1).trace_rankOne, inner_self_eq_norm_sq_to_K, (norm_eq_of_mem_sphere ψ)]
    norm_num

/-- A density operator is physically pure when it is represented by a normalized state vector. -/
def IsPureDensity (ρ : DensityOperator H) : Prop :=
  ∃ ψ : ↥(Metric.sphere (0 : H) 1), ρ = pure ψ

/-- Every rank-one density operator constructed from a normalized vector is physically pure. -/
@[simp]
theorem isPureDensity_pure (ψ : ↥(Metric.sphere (0 : H) 1)) : IsPureDensity (pure ψ) :=
  ⟨ψ, rfl⟩

/-- The rank-one density operator is invariant under multiplication of its representative by a
unit-modulus global phase. -/
theorem pure_smul_of_norm_eq_one (ψ : ↥(Metric.sphere (0 : H) 1)) {c : ℂ} (hc : ‖c‖ = 1) :
    pure ⟨c • ψ.1, by simpa [norm_smul, hc]⟩ = pure ψ := by
  apply DensityOperator.ext
  change InnerProductSpace.rankOne ℂ (c • ψ.1) (c • ψ.1) =
    InnerProductSpace.rankOne ℂ ψ.1 ψ.1
  have hunit : (starRingEnd ℂ) c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    norm_num
  ext x
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  rw [mul_assoc, mul_comm (inner ℂ ψ.1 x) c, ← mul_assoc, hunit, one_mul]

/-- Two normalized vector representatives define the same rank-one density operator exactly when
they differ by a unit-modulus global phase. -/
theorem pure_eq_iff_exists_phase (ψ φ : ↥(Metric.sphere (0 : H) 1)) :
    pure ψ = pure φ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ.1 = c • ψ.1 := by
  constructor
  · intro h
    have hop := congrArg (fun ρ : DensityOperator H => ρ.op) h
    change InnerProductSpace.rankOne ℂ ψ.1 ψ.1 =
      InnerProductSpace.rankOne ℂ φ.1 φ.1 at hop
    have hφeig :
        φ.1 ∈ Module.End.eigenspace
          ((InnerProductSpace.rankOne ℂ φ.1 φ.1 : H →L[ℂ] H) : H →ₗ[ℂ] H) 1 := by
      rw [eigenspace_rankOne_one (norm_eq_of_mem_sphere φ)]
      exact Submodule.subset_span (by simp)
    have hψeig :
        φ.1 ∈ Module.End.eigenspace
          ((InnerProductSpace.rankOne ℂ ψ.1 ψ.1 : H →L[ℂ] H) : H →ₗ[ℂ] H) 1 := by
      rw [hop]
      exact hφeig
    have hspan : φ.1 ∈ Submodule.span ℂ {ψ.1} := by
      rw [← eigenspace_rankOne_one (norm_eq_of_mem_sphere ψ)]
      exact hψeig
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    refine ⟨c, ?_, hc.symm⟩
    have hnorm := congrArg norm hc
    simpa [norm_smul, (norm_eq_of_mem_sphere ψ), (norm_eq_of_mem_sphere φ)] using hnorm
  · rintro ⟨c, hc, hφ⟩
    have hstate :
        φ = (⟨c • ψ.1, by simpa [norm_smul, hc]⟩ : ↥(Metric.sphere (0 : H) 1)) := by
      apply Subtype.ext
      exact hφ
    rw [hstate]
    exact (pure_smul_of_norm_eq_one ψ hc).symm

end QuantumTheory
