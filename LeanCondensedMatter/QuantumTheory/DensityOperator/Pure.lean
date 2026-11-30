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
    have hvec := congrArg (fun T : H →L[ℂ] H => T φ.1) hop
    have hφ : inner ℂ φ.1 φ.1 = 1 := by
      simp [inner_self_eq_norm_sq_to_K, norm_eq_of_mem_sphere φ]
    simp only [InnerProductSpace.rankOne_apply, hφ, one_smul] at hvec
    refine ⟨inner ℂ ψ.1 φ.1, ?_, hvec.symm⟩
    have hnorm := congrArg norm hvec
    simpa [norm_smul, norm_eq_of_mem_sphere ψ, norm_eq_of_mem_sphere φ] using hnorm
  · rintro ⟨c, hc, hφ⟩
    have hstate :
        φ = (⟨c • ψ.1, by simpa [norm_smul, hc]⟩ : ↥(Metric.sphere (0 : H) 1)) := by
      apply Subtype.ext
      exact hφ
    rw [hstate]
    exact (pure_smul_of_norm_eq_one ψ hc).symm

/-- Unitary conjugation transports the normalized representative of a pure state. -/
@[simp]
theorem unitaryConjugate_pure (U : unitary (H →L[ℂ] H))
    (ψ : ↥(Metric.sphere (0 : H) 1)) :
    (pure ψ).unitaryConjugate U =
      pure ⟨(U : H →L[ℂ] H) ψ.1, by
        simpa only [Metric.mem_sphere, dist_zero_right,
          ContinuousLinearMap.norm_map_of_mem_unitary U.property] using ψ.property⟩ := by
  apply DensityOperator.ext
  exact ContinuousLinearMap.adjointConjugate_rankOne (U : H →L[ℂ] H) ψ.1 ψ.1

/-- Unitary conjugation preserves the pure-state predicate. -/
theorem IsPureDensity.unitaryConjugate {ρ : DensityOperator H} (hρ : IsPureDensity ρ)
    (U : unitary (H →L[ℂ] H)) : IsPureDensity (ρ.unitaryConjugate U) := by
  obtain ⟨ψ, rfl⟩ := hρ
  rw [unitaryConjugate_pure]
  exact isPureDensity_pure _

end QuantumTheory
