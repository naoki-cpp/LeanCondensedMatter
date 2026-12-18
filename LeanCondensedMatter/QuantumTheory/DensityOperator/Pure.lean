import LeanCondensedMatter.Math.OperatorAlgebra.TraceClass.Trace
import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic

/-!
# Pure density states

Rank-one density operators, their purity predicate, and phase equivalence of normalized representatives.
-/

noncomputable section

namespace QuantumTheory

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A unit vector represents its ray by the rank-one orthogonal projector `|ψ⟩⟨ψ|`. -/
noncomputable def pure (ψ : ↥(Metric.sphere (0 : H) 1)) : DensityOperator H where
  op := InnerProductSpace.rankOne ℂ ψ.1 ψ.1
  pos := InnerProductSpace.isPositive_rankOne_self ψ.1
  isTraceClass := isTraceClass_rankOne_self ψ.1
  trace_eq_one := by
    rw [(isTraceClass_rankOne_self ψ.1).trace_rankOne, inner_self_eq_norm_sq_to_K, (norm_eq_of_mem_sphere ψ)]
    norm_num

/-- A trace-one density that fixes a unit vector is the projector onto that ray.
No Hamiltonian or diagonalizing basis is required. -/
theorem DensityOperator.eq_pure_of_apply_eq_self (ρ : DensityOperator H)
    (ψ : ↥(Metric.sphere (0 : H) 1)) (hψ : ρ.op ψ.1 = ψ.1) : ρ = pure ψ := by
  let P := (pure ψ).op
  have hP : IsSelfAdjoint P := (pure ψ).isSelfAdjoint
  have hPP : P * P = P :=
    InnerProductSpace.isIdempotentElem_rankOne_self (𝕜 := ℂ) (norm_eq_of_mem_sphere ψ)
  have hρP : ρ.op * P = P := by
    change ρ.op ∘L InnerProductSpace.rankOne ℂ ψ.1 ψ.1 = _
    rw [InnerProductSpace.comp_rankOne, hψ]
    rfl
  have hPρ : P * ρ.op = P := by
    simpa only [star_mul, hP.star_eq, ρ.isSelfAdjoint.star_eq] using congrArg star hρP
  have hpos : (ρ.op - P).IsPositive := by
    have h : (adjointConjugate (1 - P) ρ.op).IsPositive := by
      simpa only [adjointConjugate, ContinuousLinearMap.mul_def, star_eq_adjoint, comp_assoc]
        using ρ.pos.conj_adjoint (1 - P)
    simpa only [adjointConjugate, star_sub, star_one, hP.star_eq, sub_mul, mul_sub,
      one_mul, mul_one, hρP, hPρ, hPP, sub_self, sub_zero] using h
  apply DensityOperator.ext ∘ sub_eq_zero.mp
  by_contra hn
  let R : traceClassSubmodule (H := H) := ⟨ρ.op, ρ.isTraceClass⟩
  let S : traceClassSubmodule (H := H) := ⟨P, (pure ψ).isTraceClass⟩
  have hd : IsTraceClass (ρ.op - P) := (R - S).property
  have hz : hd.trace = 0 := (map_sub traceClassTrace R S).trans
    (sub_eq_zero.mpr (ρ.trace_eq_one.trans (pure ψ).trace_eq_one.symm))
  exact (hd.realTrace_pos hpos hn).ne' (Complex.ofReal_injective <| by
    rw [hd.coe_realTrace, hz, Complex.ofReal_zero])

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
    pure ⟨c • ψ.1, by simp [norm_smul, hc]⟩ = pure ψ := by
  apply DensityOperator.ext
  ext x
  simp only [pure, InnerProductSpace.rankOne_apply, inner_smul_left, smul_smul]
  rw [mul_right_comm, Complex.conj_mul', hc, Complex.ofReal_one, one_pow, one_mul]

/-- Two normalized vector representatives define the same rank-one density operator exactly when
they differ by a unit-modulus global phase. -/
theorem pure_eq_iff_exists_phase (ψ φ : ↥(Metric.sphere (0 : H) 1)) :
    pure ψ = pure φ ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ φ.1 = c • ψ.1 := by
  constructor
  · intro h
    have hφ := ne_zero_of_mem_unit_sphere φ
    obtain ⟨c, _, _, _, hc, _⟩ := InnerProductSpace.exists_of_rankOne_eq_rankOne hφ hφ
      (show InnerProductSpace.rankOne ℂ φ.1 φ.1 = InnerProductSpace.rankOne ℂ ψ.1 ψ.1 from
        congrArg DensityOperator.op h.symm)
    exact ⟨c, by simpa [norm_smul, norm_eq_of_mem_sphere] using congrArg norm hc.symm, hc⟩
  · rintro ⟨c, hc, hφ⟩
    exact (pure_smul_of_norm_eq_one ψ hc).symm.trans (congrArg pure (Subtype.ext hφ.symm))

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
