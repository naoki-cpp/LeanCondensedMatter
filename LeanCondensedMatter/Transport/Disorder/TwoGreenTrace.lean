import LeanCondensedMatter.Math.Algebra.FiniteGeometric
import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.Disorder.Finite
import LeanCondensedMatter.QuantumTheory.Disorder.Resolvent
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.Abel

set_option linter.style.header false

/-!
# Two-Green current traces in a finite disorder ensemble

For fixed vertices `K, J`, averaging `Tr(K Gᴸ J Gᴿ)` before factorization retains the connected
insertion of [Šipr et al., Eq. (6)](https://arxiv.org/pdf/1909.06066#page=2) in the RA case.
For independent nonzero signed regulators and `‖Vω‖ ≤ M`, the mean-product error is bounded by
`dim(H) ‖K‖ ‖J‖ M² / (|γL|² |γR|²)`.

Against supplied propagators `P, Q` and vertex `Γ`, the bound instead uses both one-particle
mismatches and the connected insertion minus `P (Γ − J) Q`. Only the right regulator must
be nonzero here. Neither estimate combines the RA and same-side products in Eq. (2),
derives the coherent potential approximation, or takes a DC limit.
-/

namespace QuantumTheory
open Transport

open scoped BigOperators

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Residual estimate for the two propagators and the connected vertex insertion.
The right regulator must be nonzero for the resolvent estimate. -/
def FiniteDisorderEnsemble.twoGreenInsertionResidualBound [Fintype Ω]
    (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ) (_hregRight : regulatorRight ≠ 0)
    (bareSourceVertex suppliedLeftGreen dressedSourceVertex suppliedRightGreen :
      H →L[ℂ] H) : ℝ :=
    ‖ensemble.averagedGreenOfRegulator energyLeft regulatorLeft -
          suppliedLeftGreen‖ * ‖bareSourceVertex‖ * |regulatorRight|⁻¹ +
      ‖suppliedLeftGreen‖ * ‖bareSourceVertex‖ *
        ‖ensemble.averagedGreenOfRegulator energyRight regulatorRight -
          suppliedRightGreen‖ +
      ‖ensemble.connectedTwoGreenInsertionOfRegulators
            energyLeft regulatorLeft energyRight regulatorRight bareSourceVertex -
          suppliedLeftGreen * (dressedSourceVertex - bareSourceVertex) *
            suppliedRightGreen‖

variable [FiniteDimensional ℂ H] [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- Fourth-order coefficient of the canonical ordered two-Green trace along a real scaling of
one disorder configuration. The term multiplying the fourth power is continuous at zero, so
its value there selects the coefficient rather than just naming five formal words. For the RA
sector use opposite signed regulators; the endpoint words with all four insertions on the same
branch are retained. This is not the full Bastin kernel or a dressed-ladder formula. -/
theorem configurationTwoGreenTrace_fourthOrder
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hL : regulatorLeft ≠ 0) (hR : regulatorRight ≠ 0) (ω : Ω)
    (X Y : H →L[ℂ] H) :
    let V := (ensemble.impurityPotential ω).1
    let L := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
    let R := ensemble.freeGreenOfRegulator energyRight regulatorRight
    let C := fun p q : ℕ =>
      twoGreenVertexTraceKernel X ((L * V) ^ p * L) Y ((R * V) ^ q * R)
    ∃ rem : ℝ → ℂ, ContinuousAt rem 0 ∧
      rem 0 = ∑ p ∈ Finset.range 5, C p (4 - p) ∧
      ∀ t : ℝ,
        twoGreenVertexTraceKernel X
          (resolvent (ensemble.baseHamiltonian.1 + t • V)
            (spectralParameterOfRegulator energyLeft regulatorLeft)) Y
          (resolvent (ensemble.baseHamiltonian.1 + t • V)
            (spectralParameterOfRegulator energyRight regulatorRight)) =
        (∑ p ∈ Finset.range 4, ∑ q ∈ Finset.range (4 - p),
          (t : ℂ) ^ (p + q) * C p q) + (t : ℂ) ^ 4 * rem t := by
  let V := (ensemble.impurityPotential ω).1
  let L := ensemble.freeGreenOfRegulator energyLeft regulatorLeft
  let R := ensemble.freeGreenOfRegulator energyRight regulatorRight
  let C := fun p q : ℕ =>
    twoGreenVertexTraceKernel X ((L * V) ^ p * L) Y ((R * V) ^ q * R)
  let scaledEnsemble (t : ℝ) : FiniteDisorderEnsemble (H := H) (Ω := Ω) :=
    { ensemble with impurityPotential := fun ξ =>
        ⟨t • (ensemble.impurityPotential ξ).1,
          IsSelfAdjoint.smul (show IsSelfAdjoint t from rfl) (ensemble.impurityPotential ξ).2⟩ }
  let scaled (energy regulator t : ℝ) :=
    (scaledEnsemble t).configurationGreenOfRegulator energy regulator ω
  let L' := scaled energyLeft regulatorLeft
  let R' := scaled energyRight regulatorRight
  let rem := fun t : ℝ =>
    (∑ p ∈ Finset.range 4, twoGreenVertexTraceKernel X
      ((L * V) ^ p * L) Y ((R * V) ^ (4 - p) * R' t)) +
    twoGreenVertexTraceKernel X ((L * V) ^ 4 * L' t) Y (R' t)
  refine ⟨rem, ?_, ?_, fun t => ?_⟩
  · have hH : Continuous (fun t : ℝ => ensemble.baseHamiltonian.1 + t • V) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hc (energy regulator : ℝ) (hγ : regulator ≠ 0) : Continuous (scaled energy regulator) :=
      continuous_resolvent_of_isSelfAdjoint hH
        (fun t => ((scaledEnsemble t).configurationHamiltonian ω).2) energy regulator hγ
    have hl := hc energyLeft regulatorLeft hL
    have hr := hc energyRight regulatorRight hR
    exact ((continuous_finsetSum _ fun p _ => continuous_twoGreenVertexTraceKernel X Y
      continuous_const (continuous_const.mul hr)).add
        (continuous_twoGreenVertexTraceKernel X Y (continuous_const.mul hl) hr)).continuousAt
  · have hzero (energy regulator : ℝ) :
        scaled energy regulator 0 = ensemble.freeGreenOfRegulator energy regulator := by
      simp [scaled, scaledEnsemble, configurationGreenOfRegulator, freeGreenOfRegulator,
        configurationHamiltonian]
    change rem 0 = ∑ p ∈ Finset.range 5, C p (4 - p)
    rw [Finset.sum_range_succ]
    simp [rem, C, L', R', hzero, L, R]
  · have dyson (energy regulator : ℝ) (hγ : regulator ≠ 0) :
        scaled energy regulator t = ensemble.freeGreenOfRegulator energy regulator +
          (t : ℂ) • ((ensemble.freeGreenOfRegulator energy regulator * V) *
            scaled energy regulator t) := by
      have h := ((scaledEnsemble t).configurationGreenOfRegulator_isSelfEnergy
        energy regulator hγ ω).leftDyson
      change scaled energy regulator t = ensemble.freeGreenOfRegulator energy regulator +
        ensemble.freeGreenOfRegulator energy regulator * (t • V) * scaled energy regulator t at h
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ), mul_smul_comm, smul_mul_assoc] at h
      exact h
    have hlt : L' t = L + (t : ℂ) • ((L * V) * L' t) := dyson energyLeft regulatorLeft hL
    have hrt : R' t = R + (t : ℂ) • ((R * V) * R' t) := dyson energyRight regulatorRight hR
    change twoGreenVertexTraceKernel X (L' t) Y (R' t) = _ + _ * rem t
    nth_rw 1 [Algebra.eq_sum_smul_pow_mul_add_of_eq_add_smul_mul _ _ _ _ hlt 4]
    simp only [twoGreenVertexTraceKernel, mul_add, add_mul, map_add, Finset.mul_sum,
      Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, rem]
    rw [← add_assoc]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    nth_rw 1 [Algebra.eq_sum_smul_pow_mul_add_of_eq_add_smul_mul _ _ _ _ hrt (4 - p)]
    have hp' : p + (4 - p) = 4 := Nat.add_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hp))
    simp only [mul_add, map_add, Finset.mul_sum, map_sum, mul_smul_comm, map_smul, smul_eq_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro q hq
      simp only [pow_add, mul_assoc]; rfl
    · rw [← mul_assoc, ← pow_add, hp']

/-- The trace of a quenched insertion averages the ordered traces of the
same configuration. The two families may be propagators or their coefficients. -/
theorem trace_averagedOperatorInsertion (L R : Ω → H →L[ℂ] H) (X J : H →L[ℂ] H) :
    ContinuousLinearMap.finiteDimensionalOperatorTrace (X * ensemble.averagedOperatorInsertion L R J) =
      ensemble.average (fun ω => twoGreenVertexTraceKernel X (L ω) J (R ω)) := by
  let T := ContinuousLinearMap.finiteDimensionalOperatorTrace.comp (ContinuousLinearMap.mul ℂ _ X)
  simpa only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.mul_apply', averagedOperatorInsertion, twoGreenVertexTraceKernel, mul_assoc]
    using ensemble.map_average T.toLinearMap (fun ω => L ω * J * R ω)

/-- Exact two-Green Středa trace of the averaged ordered insertion.
Linearity of the trace gives the ensemble average of the configuration traces, not
the trace of products of the mean propagators. This is not a conductivity. -/
noncomputable def averagedTwoGreenVertexTraceKernelOfRegulators
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (measuredVertex sourceVertex : H →L[ℂ] H) : ℂ :=
  ContinuousLinearMap.finiteDimensionalOperatorTrace
    (measuredVertex * ensemble.averagedOperatorInsertion
      (ensemble.configurationGreenOfRegulator energyLeft regulatorLeft)
      (ensemble.configurationGreenOfRegulator energyRight regulatorRight) sourceVertex)

/-- Exact decomposition of the averaged two-Green trace into the trace of mean Green operators
and the trace of the connected disorder insertion, with noncommutative operator order intact.
The retarded/advanced channel is obtained by supplying the corresponding signed regulators. -/
theorem averagedTwoGreenVertexTraceKernelOfRegulators_eq_mean_add_connected
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (measuredVertex sourceVertex : H →L[ℂ] H) :
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight measuredVertex sourceVertex =
      twoGreenVertexTraceKernel measuredVertex
        (ensemble.averagedGreenOfRegulator energyLeft regulatorLeft)
        sourceVertex
        (ensemble.averagedGreenOfRegulator energyRight regulatorRight) +
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredVertex * ensemble.connectedTwoGreenInsertionOfRegulators
          energyLeft regulatorLeft energyRight regulatorRight sourceVertex) := by
  rw [averagedTwoGreenVertexTraceKernelOfRegulators,
    ensemble.averagedOperatorInsertion_eq_mean_add_connected]
  simp only [mul_add, map_add, twoGreenVertexTraceKernel, mul_assoc, averagedGreenOfRegulator,
    connectedTwoGreenInsertionOfRegulators]

/-- Exact deviation of an averaged two-Green trace from a supplied dressed-vertex trace.
The three terms inside the trace respectively measure the left and right one-particle Green
mismatches and the connected vertex remainder. No equality between an exact disorder average
and a noncrossing or SCBA approximation is assumed. -/
theorem averagedTwoGreenVertexTraceKernelOfRegulators_sub_dressed_eq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (measuredVertex bareSourceVertex : H →L[ℂ] H)
    (suppliedLeftGreen dressedSourceVertex suppliedRightGreen : H →L[ℂ] H) :
    ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight
        measuredVertex bareSourceVertex -
      twoGreenVertexTraceKernel
        measuredVertex suppliedLeftGreen dressedSourceVertex suppliedRightGreen =
      ContinuousLinearMap.finiteDimensionalOperatorTrace
        (measuredVertex *
          ((ensemble.averagedGreenOfRegulator energyLeft regulatorLeft -
              suppliedLeftGreen) * bareSourceVertex *
              ensemble.averagedGreenOfRegulator energyRight regulatorRight +
            suppliedLeftGreen * bareSourceVertex *
              (ensemble.averagedGreenOfRegulator energyRight regulatorRight -
                suppliedRightGreen) +
            ensemble.connectedTwoGreenInsertionOfRegulators
              energyLeft regulatorLeft energyRight regulatorRight bareSourceVertex -
            suppliedLeftGreen * (dressedSourceVertex - bareSourceVertex) *
              suppliedRightGreen)) := by
  rw [ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_eq_mean_add_connected]
  simp only [twoGreenVertexTraceKernel, mul_add, mul_sub, sub_mul, mul_assoc, map_add, map_sub]
  abel

/-- The exact disorder-connected contribution to an averaged finite-dimensional two-Green
current trace is second order in a uniform impurity bound at fixed nonzero regulators.
The Hilbert-space dimension factor is explicit; no ladder approximation is assumed. -/
theorem norm_averagedTwoGreenTrace_sub_meanProduct_le_uniformPotential_sq
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregLeft : regulatorLeft ≠ 0) (hregRight : regulatorRight ≠ 0)
    (measuredVertex sourceVertex : H →L[ℂ] H)
    (potentialBound : ℝ)
    (hpotential : ∀ ω, ‖(ensemble.impurityPotential ω).1‖ ≤ potentialBound) :
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight measuredVertex sourceVertex -
      twoGreenVertexTraceKernel measuredVertex
        (ensemble.averagedGreenOfRegulator energyLeft regulatorLeft)
        sourceVertex (ensemble.averagedGreenOfRegulator energyRight regulatorRight)‖ ≤
      ((Module.finrank ℂ H : ℝ) * ‖measuredVertex‖) *
        (((|regulatorLeft|⁻¹) ^ 2 * potentialBound) * ‖sourceVertex‖ *
          ((|regulatorRight|⁻¹) ^ 2 * potentialBound)) := by
  rw [ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_eq_mean_add_connected,
    add_sub_cancel_left]
  exact (ContinuousLinearMap.norm_finiteDimensionalOperatorTrace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left
      (ensemble.norm_connectedTwoGreenInsertion_le_uniformPotential_sq
        energyLeft regulatorLeft energyRight regulatorRight hregLeft hregRight
        sourceVertex potentialBound hpotential)
      (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))

/-- Explicit residual-norm stability of the finite-dimensional two-Green trace against
arbitrary supplied propagators and a dressed source vertex. This bounds the *actual*
connected-vertex mismatch, not the connected insertion alone. -/
theorem norm_averagedTwoGreenTrace_sub_dressed_le_residuals
    (energyLeft regulatorLeft energyRight regulatorRight : ℝ)
    (hregRight : regulatorRight ≠ 0)
    (measuredVertex bareSourceVertex : H →L[ℂ] H)
    (suppliedLeftGreen dressedSourceVertex suppliedRightGreen : H →L[ℂ] H) :
    ‖ensemble.averagedTwoGreenVertexTraceKernelOfRegulators
        energyLeft regulatorLeft energyRight regulatorRight
        measuredVertex bareSourceVertex -
      twoGreenVertexTraceKernel
        measuredVertex suppliedLeftGreen dressedSourceVertex suppliedRightGreen‖ ≤
      ((Module.finrank ℂ H : ℝ) * ‖measuredVertex‖) *
        ensemble.twoGreenInsertionResidualBound energyLeft regulatorLeft energyRight regulatorRight
          hregRight bareSourceVertex suppliedLeftGreen dressedSourceVertex suppliedRightGreen := by
  unfold twoGreenInsertionResidualBound
  let meanR := ensemble.averagedGreenOfRegulator energyRight regulatorRight
  have hmeanR : ‖meanR‖ ≤ |regulatorRight|⁻¹ := by
    unfold meanR averagedGreenOfRegulator
    refine ensemble.law.norm_finiteWeightedAverage_le_of_forall _ _ fun ω => ?_
    exact norm_resolvent_spectralParameterOfRegulator_le
      (ensemble.configurationHamiltonian ω).1
      (ensemble.configurationHamiltonian ω).2 energyRight regulatorRight hregRight
  rw [ensemble.averagedTwoGreenVertexTraceKernelOfRegulators_sub_dressed_eq, add_sub_assoc]
  refine (ContinuousLinearMap.norm_finiteDimensionalOperatorTrace_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)))
  exact norm_add_le_of_le (norm_add_le_of_le
    (norm_mul_le_of_le (norm_mul_le _ _) hmeanR) norm_mul₃_le) le_rfl

end FiniteDisorderEnsemble

end
end QuantumTheory
