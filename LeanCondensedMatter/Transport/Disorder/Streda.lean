import LeanCondensedMatter.Transport.Disorder.TwoGreenTrace
import LeanCondensedMatter.Transport.Streda.TraceRepresentation

set_option linter.style.header false

/-!
# Exact finite quenched Středa trace

Apply the canonical finite-window Bastin–Středa decomposition before averaging.
The RA trace uses the ordered average of configuration insertions, not a
product of averaged Green operators. The same-side, Fermi-sea and cutoff
terms remain present. This does not identify the static trace with a dynamical
source response: electric-field normalization and the static contact/Ward
premise belong to that separate comparison.
-/

namespace QuantumTheory.Transport
namespace FiniteDisorderEnsemble

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] [Fintype Ω]
variable (D : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- A finite quenched RA trace is the average of the ordered sample traces. -/
theorem averagedTwoGreenVertexTraceKernel_eq_average_retarded_advanced
    (E Γ : ℝ) (X Y : H →L[ℂ] H) :
    D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y =
      D.average (fun s => twoGreenVertexTraceKernel X
        (retardedResolvent (D.configurationHamiltonian s).1 E Γ) Y
        (advancedResolvent (D.configurationHamiltonian s).1 E Γ)) := by
  simp only [averagedTwoGreenVertexTraceKernelOfRegulators, averagedOperatorInsertion,
    average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
    Finset.mul_sum, mul_smul_comm, map_sum, map_smul, twoGreenVertexTraceKernel,
    configurationGreenOfRegulator, retardedResolvent, advancedResolvent,
    spectralResolvent_retarded_ofRegulator, spectralResolvent_advanced_ofRegulator, mul_assoc]

private theorem intervalIntegrable_weightedSampleRetardedAdvanced
    (s : Ω) (Γ a b : ℝ) (hΓ : Γ ≠ 0) (g : ℝ → ℂ) (hg : IntervalIntegrable g volume a b)
    (X Y : H →L[ℂ] H) :
    IntervalIntegrable (fun E => g E * twoGreenVertexTraceKernel X
      (retardedResolvent (D.configurationHamiltonian s).1 E Γ) Y
      (advancedResolvent (D.configurationHamiltonian s).1 E Γ)) volume a b := by
  let hG side := continuous_spectralResolvent_energy side _
    (D.configurationHamiltonian s).2 Γ hΓ
  exact hg.mul_continuousOn
    (continuous_twoGreenVertexTraceKernel X Y (hG .retarded) (hG .advanced)).continuousOn

/-- Integrating the exact averaged RA kernel is the same as averaging the
integrals with the same ordered vertices and the same signed regulators.
Only interval integrability of the multiplier is needed. -/
theorem integral_weightedAveragedRetardedAdvanced
    (Γ a b : ℝ) (hΓ : Γ ≠ 0) (g : ℝ → ℂ) (hg : IntervalIntegrable g volume a b)
    (X Y : H →L[ℂ] H) :
    IntervalIntegrable
      (fun E => g E * D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y)
      volume a b ∧
    (∫ E in a..b, g E * D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y) =
      D.average (fun s => ∫ E in a..b, g E * twoGreenVertexTraceKernel X
        (retardedResolvent (D.configurationHamiltonian s).1 E Γ) Y
        (advancedResolvent (D.configurationHamiltonian s).1 E Γ)) := by
  let ra (s : Ω) (E : ℝ) := g E * twoGreenVertexTraceKernel X
    (retardedResolvent (D.configurationHamiltonian s).1 E Γ) Y
    (advancedResolvent (D.configurationHamiltonian s).1 E Γ)
  have hra (s : Ω) : IntervalIntegrable (ra s) volume a b :=
    D.intervalIntegrable_weightedSampleRetardedAdvanced s Γ a b hΓ g hg X Y
  let weighted (s : Ω) (E : ℝ) := (D.law.weights s : ℂ) * ra s E
  have hw : ∀ s ∈ (Finset.univ : Finset Ω), IntervalIntegrable (weighted s) volume a b :=
    fun s _ => (hra s).const_mul _
  have hsum : (fun E => g E * D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y) =
      fun E => ∑ s, weighted s E := by
    funext E
    rw [D.averagedTwoGreenVertexTraceKernel_eq_average_retarded_advanced E Γ X Y]
    simp only [average, LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by simp only [weighted, ra, mul_left_comm]
  rw [hsum]
  have heq : (∑ s, weighted s) = fun E => ∑ s, weighted s E := by
    funext E
    simp only [Finset.sum_apply]
  refine ⟨heq ▸ IntervalIntegrable.sum Finset.univ hw, ?_⟩
  rw [intervalIntegral.integral_finsetSum hw]
  simp only [weighted, intervalIntegral.integral_const_mul, average,
    LinearMap.finiteWeightedAverage, LinearMap.finiteWeightedSum_apply, smul_eq_mul, ra]

/-- In a finite normalized ensemble the canonical static trace has an exact
RA term plus the averaged cutoff, same-side and Fermi-sea terms. This retains
the finite integration window and does not replace any Green operator. -/
theorem average_regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders
    (Γ a b : ℝ) (hΓ : 0 < Γ) (f f' : ℝ → ℂ)
    (hf : ContinuousOn f (Set.uIcc a b))
    (hf' : ∀ E ∈ Set.Ioo (min a b) (max a b), HasDerivAt f (f' E) E)
    (hfi : IntervalIntegrable f' volume a b) (X Y : H →L[ℂ] H) :
    D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y Γ a b f
        (D.configurationHamiltonian s).2 hΓ hf.intervalIntegrable) =
    -(∫ E in a..b, f' E * D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y) +
      D.average (fun s =>
        let K := (D.configurationHamiltonian s).1
        have facts : TracedStredaKernelFacts K Γ a b f f' :=
          ⟨(D.configurationHamiltonian s).2, hΓ, hf, hf', hfi⟩
        have _hs := facts.sameSide_intervalIntegrable X Y
        have _hi := facts.sea_intervalIntegrable X Y
        regularizedTracedStredaBoundaryTerm K X Y Γ a b f +
        (∫ E in a..b, f' E * sameSideVertexTraceRemainder X Y
          (retardedResolvent K E Γ) (advancedResolvent K E Γ)) +
        (∫ E in a..b, f E * regularizedStredaIITraceKernel K X Y E Γ)) := by
  have _hra (s : Ω) := D.intervalIntegrable_weightedSampleRetardedAdvanced s Γ a b hΓ.ne' f' hfi X Y
  rw [(D.integral_weightedAveragedRetardedAdvanced Γ a b hΓ.ne' f' hfi X Y).2,
    ← map_neg, ← map_add]
  apply congrArg D.average
  funext s
  let K := (D.configurationHamiltonian s).1
  have facts : TracedStredaKernelFacts K Γ a b f f' :=
    ⟨(D.configurationHamiltonian s).2, hΓ, hf, hf', hfi⟩
  change regularizedTracedBastinEnergyIntegral K X Y Γ a b f facts.hamiltonian_selfAdjoint hΓ hf.intervalIntegrable = _
  rw [facts.regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders X Y]
  change _ = -(∫ E in a..b, f' E * twoGreenVertexTraceKernel X
      (retardedResolvent K E Γ) Y (advancedResolvent K E Γ)) + _
  ring

/-- Signed correction to the Bastin integral for a supplied RA trace. -/
def retardedAdvancedCorrection (Γ : ℝ) (X Y : H →L[ℂ] H)
    (a d : ℝ) (f' trace : ℝ → ℂ)
    (_hi : IntervalIntegrable (fun E => f' E *
      (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y - trace E)) volume a d) : ℂ :=
  ∫ E in a..d, f' E *
    (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y - trace E)

/-- Integrated residual estimate for any supplied propagators and dressed vertex. -/
theorem norm_retardedAdvancedCorrection_le (Γ : ℝ) (hΓ : Γ ≠ 0)
    (X Y : H →L[ℂ] H) (a d : ℝ) (had : a ≤ d) (f' : ℝ → ℂ)
    (R Z A : ℝ → H →L[ℂ] H)
    (hi : IntervalIntegrable (fun E => f' E *
      (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y -
        twoGreenVertexTraceKernel X (R E) (Z E) (A E))) volume a d) :
    let bound := fun E => ‖f' E‖ * (((Module.finrank ℂ H : ℝ) * ‖X‖) *
      D.twoGreenInsertionResidualBound E Γ E (-Γ) (neg_ne_zero.mpr hΓ) Y (R E) (Z E) (A E))
    IntervalIntegrable bound volume a d →
      ‖D.retardedAdvancedCorrection Γ X Y a d f'
        (fun E => twoGreenVertexTraceKernel X (R E) (Z E) (A E)) hi‖ ≤ ∫ E in a..d, bound E := by
  intro bound hint
  unfold retardedAdvancedCorrection
  refine intervalIntegral.norm_integral_le_of_norm_le had (.of_forall ?_) hint
  intro E _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (D.norm_averagedTwoGreenTrace_sub_dressed_le_residuals E Γ E (-Γ)
      (neg_ne_zero.mpr hΓ) X Y (R E) (Z E) (A E)) (norm_nonneg _)

set_option maxHeartbeats 600000 in
-- Elaborating the lifted ensemble average and the interval-integral rewrites needs a larger budget.
/-- Replacing the RA term leaves the same-side, sea and endpoint terms unchanged. -/
theorem average_bastin_add_retardedAdvancedCorrection
    (Γ : ℝ) (hΓ : 0 < Γ) (trace : ℝ → ℂ)
    (X Y : H →L[ℂ] H) (a d : ℝ) (f f' : ℝ → ℂ)
    (hf : ContinuousOn f (Set.uIcc a d))
    (hf' : ∀ E ∈ Set.Ioo (min a d) (max a d), HasDerivAt f (f' E) E)
    (hfi : IntervalIntegrable f' volume a d)
    (hmodel : IntervalIntegrable (fun E => f' E * trace E) volume a d) :
    D.average (fun s => regularizedTracedBastinEnergyIntegral
      (D.configurationHamiltonian s).1 X Y Γ a d f
        (D.configurationHamiltonian s).2 hΓ hf.intervalIntegrable) +
      D.retardedAdvancedCorrection Γ X Y a d f' trace (by
        have _hra (s : Ω) := D.intervalIntegrable_weightedSampleRetardedAdvanced s Γ a d hΓ.ne' f' hfi X Y
        simp only [mul_sub]
        exact (D.integral_weightedAveragedRetardedAdvanced Γ a d hΓ.ne' f' hfi X Y).1.sub hmodel) =
    -(∫ E in a..d, f' E * trace E) +
      D.average (fun s =>
        let H := (D.configurationHamiltonian s).1
        have facts : TracedStredaKernelFacts H Γ a d f f' :=
          ⟨(D.configurationHamiltonian s).2, hΓ, hf, hf', hfi⟩
        have _hs := facts.sameSide_intervalIntegrable X Y
        have _hi := facts.sea_intervalIntegrable X Y
        regularizedTracedStredaBoundaryTerm H X Y Γ a d f +
        (∫ E in a..d, f' E * sameSideVertexTraceRemainder X Y
          (retardedResolvent H E Γ) (advancedResolvent H E Γ)) +
        (∫ E in a..d, f E * regularizedStredaIITraceKernel H X Y E Γ)) := by
  have _hsample (s : Ω) := D.intervalIntegrable_weightedSampleRetardedAdvanced s Γ a d hΓ.ne' f' hfi X Y
  have hra := D.integral_weightedAveragedRetardedAdvanced Γ a d hΓ.ne' f' hfi X Y
  have _hcorrection : IntervalIntegrable (fun E => f' E *
      (D.averagedTwoGreenVertexTraceKernelOfRegulators E Γ E (-Γ) X Y - trace E)) volume a d := by
    simp only [mul_sub]
    exact hra.1.sub hmodel
  rw [D.average_regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders Γ a d hΓ f f'
    hf hf' hfi X Y, retardedAdvancedCorrection]
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub hra.1 hmodel]
  ring

end
end FiniteDisorderEnsemble
end QuantumTheory.Transport
