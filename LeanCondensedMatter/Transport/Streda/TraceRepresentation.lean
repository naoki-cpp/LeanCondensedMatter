import LeanCondensedMatter.Math.Analysis.Calculus.CompactSupportInterval
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced

set_option linter.style.header false

/-!
# Finite-window Středa trace formula

At fixed positive broadening the traced primitive and its derivative are continuous.
Only the occupation needs separate regularity assumptions. The weighted endpoint
term is retained, not assumed zero for every ordered pair. A constant occupation
can therefore give a nonzero integral even with vanishing conventional II.
Conventional I/II are not the permutation projections; compare
[Bonbien–Manchon, Eqs. (5)–(6), (8)–(10)](https://arxiv.org/pdf/2005.04678#page=2).

An identification with a dynamical response, a DC or zero-broadening limit, and
a trace per unit volume would require separate arguments.
-/

namespace QuantumTheory
namespace Transport

open MeasureTheory QuantumTheory.Transport

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

/-- Regularity shared by all vertex pairs on the same energy window. -/
structure TracedStredaKernelFacts
    (hamiltonian : H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation occupationDerivative : ℝ → ℂ) : Prop where
  /-- The Hamiltonian used in the resolvents is self-adjoint. -/
  hamiltonian_selfAdjoint : IsSelfAdjoint hamiltonian
  /-- The resolvent broadening is strictly positive. -/
  broadening_pos : 0 < broadening
  occupation_continuous :
    ContinuousOn occupation (Set.uIcc lowerEnergy upperEnergy)
  occupation_hasDerivAt :
    ∀ energy ∈ Set.Ioo (min lowerEnergy upperEnergy) (max lowerEnergy upperEnergy),
      HasDerivAt occupation (occupationDerivative energy) energy
  occupationDerivative_intervalIntegrable :
    IntervalIntegrable occupationDerivative volume lowerEnergy upperEnergy

/-- The canonical finite-interval traced Bastin energy integral associated with the supplied
occupation. -/
noncomputable def regularizedTracedBastinEnergyIntegral
    (hamiltonian current₁ current₂ : H →L[ℂ] H)
    (broadening lowerEnergy upperEnergy : ℝ)
    (occupation : ℝ → ℂ) : ℂ :=
  ∫ energy in lowerEnergy..upperEnergy,
    occupation energy *
      regularizedBastinTraceIntegrand
        hamiltonian current₁ current₂ energy broadening

open ContinuousLinearMap in
/-- Simultaneous unitary conjugation of the Hamiltonian and both currents
preserves the finite-window Bastin integral, including its occupation weight. -/
theorem regularizedTracedBastinEnergyIntegral_conjStarAlgEquiv
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (W : H ≃ₗᵢ[ℂ] K)
    (A X Y : H →L[ℂ] H) (Γ a d : ℝ) (f : ℝ → ℂ) :
    let U := W.conjStarAlgEquiv
    regularizedTracedBastinEnergyIntegral (U A) (U X) (U Y) Γ a d f =
      regularizedTracedBastinEnergyIntegral A X Y Γ a d f := by
  intro U
  have traceU (T : H →L[ℂ] H) : finiteDimensionalOperatorTrace (U T) =
      finiteDimensionalOperatorTrace T := by
    have hconj : ((U T : K →L[ℂ] K) :
        K →ₗ[ℂ] K) =
        W.toLinearEquiv.conj (T : H →ₗ[ℂ] H) := by
      ext x
      rfl
    rw [finiteDimensionalOperatorTrace_apply, finiteDimensionalOperatorTrace_apply, hconj]
    exact LinearMap.trace_conj' _ _
  have resU (z : ℂ) : resolvent (U A) z = U (resolvent A z) := by
    unfold resolvent
    rw [map_ringInverse, map_sub, AlgHomClass.commutes]
  have kernelU (E : ℝ) : regularizedBastinTraceIntegrand (U A) (U X) (U Y) E Γ =
      regularizedBastinTraceIntegrand A X Y E Γ := by
    unfold regularizedBastinTraceIntegrand regularizedBastinOperatorIntegrand
      retardedResolvent advancedResolvent spectralResolvent
    simp only [resU, bastinOperatorKernelFromPropagators, ← map_pow, ← map_mul,
      ← map_sub, traceU]
  unfold regularizedTracedBastinEnergyIntegral
  simp_rw [kernelU]

private theorem regularizedBastinTraceIntegrand_mem_selfAdjoint
    (hamiltonian J K : H →L[ℂ] H) (hH : IsSelfAdjoint hamiltonian)
    (hJ : IsSelfAdjoint J) (hK : IsSelfAdjoint K) (E η : ℝ) :
    regularizedBastinTraceIntegrand hamiltonian J K E η ∈ selfAdjoint ℂ :=
  selfAdjoint.mem_iff.mpr (by simpa only [hJ.star_eq, hK.star_eq] using
    star_regularizedBastinTraceIntegrand hamiltonian hH J K E η)

/-- For real occupation and Hermitian vertices the finite-window Bastin integral
is the complex embedding of an ordinary real integral. The real value is extracted
from the proved self-adjoint trace, not by discarding an imaginary part. -/
theorem regularizedTracedBastinEnergyIntegral_eq_realIntegral
    (hamiltonian J K : H →L[ℂ] H) (hH : IsSelfAdjoint hamiltonian)
    (hJ : IsSelfAdjoint J) (hK : IsSelfAdjoint K)
    (η a b : ℝ) (occupation : ℝ → ℝ) :
    regularizedTracedBastinEnergyIntegral hamiltonian J K η a b (fun E => (occupation E : ℂ)) =
      Complex.ofReal (∫ E in a..b, occupation E * Complex.selfAdjointEquiv
        ⟨regularizedBastinTraceIntegrand hamiltonian J K E η,
          regularizedBastinTraceIntegrand_mem_selfAdjoint hamiltonian J K hH hJ hK E η⟩) := by
  refine Eq.trans ?_ intervalIntegral.integral_ofReal
  simp only [regularizedTracedBastinEnergyIntegral, Complex.ofReal_mul, Complex.coe_selfAdjointEquiv]

/-- The cutoff contribution `[f P]ₐᵇ`, with the same orientation as the integral. -/
def regularizedTracedStredaBoundaryTerm
    (hamiltonian X Y : H →L[ℂ] H) (broadening a b : ℝ) (occupation : ℝ → ℂ) : ℂ :=
  occupation b * regularizedStredaSurfacePrimitiveTrace hamiltonian X Y b broadening -
    occupation a * regularizedStredaSurfacePrimitiveTrace hamiltonian X Y a broadening

namespace TracedStredaKernelFacts

variable {hamiltonian : H →L[ℂ] H} {broadening a b : ℝ}
  {occupation occupationDerivative : ℝ → ℂ}
  (data : TracedStredaKernelFacts hamiltonian broadening a b occupation occupationDerivative)
  (X Y : H →L[ℂ] H)

include data

/-- The finite-cutoff counterpart of the conventional I/II decomposition.
Neither endpoint of the weighted primitive is discarded. -/
theorem regularizedTracedBastinEnergyIntegral_eq_boundary_add_surface_add_sea :
    regularizedTracedBastinEnergyIntegral hamiltonian X Y broadening a b occupation =
      regularizedTracedStredaBoundaryTerm hamiltonian X Y broadening a b occupation +
      -(∫ E in a..b, occupationDerivative E *
        regularizedStredaSurfacePrimitiveTrace hamiltonian X Y E broadening) +
      (∫ E in a..b, occupation E * regularizedStredaIITraceKernel hamiltonian X Y E broadening) := by
  have hP := fun E => hasDerivAt_regularizedStredaSurfacePrimitiveTrace hamiltonian
    data.hamiltonian_selfAdjoint X Y E broadening data.broadening_pos
  have hP' := (continuous_regularizedStredaSurfacePrimitiveTraceDerivative_energy
    hamiltonian data.hamiltonian_selfAdjoint X Y broadening data.broadening_pos).intervalIntegrable (μ := volume) a b
  have hII : ContinuousOn (fun E => occupation E * regularizedStredaIITraceKernel
      hamiltonian X Y E broadening) (Set.uIcc a b) :=
    data.occupation_continuous.mul (continuous_regularizedStredaIITraceKernel_energy
      hamiltonian data.hamiltonian_selfAdjoint X Y broadening data.broadening_pos).continuousOn
  unfold regularizedTracedBastinEnergyIntegral regularizedTracedStredaBoundaryTerm
  simp_rw [regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_stredaII, mul_add]
  rw [intervalIntegral.integral_add (hP'.continuousOn_mul data.occupation_continuous)
    hII.intervalIntegrable, intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      data.occupation_continuous (fun E _ => (hP E).continuousAt.continuousWithinAt)
      data.occupation_hasDerivAt (fun E _ => hP E) data.occupationDerivative_intervalIntegrable hP',
    sub_eq_add_neg]

/-- The RA, same-side and conventional II integrals together with the cutoff term.
Positive broadening ensures integrability of the two-Green kernels. -/
theorem regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders :
    regularizedTracedBastinEnergyIntegral hamiltonian X Y broadening a b occupation =
      regularizedTracedStredaBoundaryTerm hamiltonian X Y broadening a b occupation +
      -(∫ E in a..b, occupationDerivative E *
        twoGreenVertexTraceKernel X (retardedResolvent hamiltonian E broadening)
          Y (advancedResolvent hamiltonian E broadening)) +
      (∫ E in a..b, occupationDerivative E *
        sameSideVertexTraceRemainder X Y (retardedResolvent hamiltonian E broadening)
          (advancedResolvent hamiltonian E broadening)) +
      (∫ E in a..b, occupation E *
        regularizedStredaIITraceKernel hamiltonian X Y E broadening) := by
  let R (E : ℝ) := retardedResolvent hamiltonian E broadening
  let A (E : ℝ) := advancedResolvent hamiltonian E broadening
  let ra (E : ℝ) := occupationDerivative E * twoGreenVertexTraceKernel X (R E) Y (A E)
  let ss (E : ℝ) := occupationDerivative E * sameSideVertexTraceRemainder X Y (R E) (A E)
  have hG (side : SpectralSide) := continuous_spectralResolvent_energy side
    hamiltonian data.hamiltonian_selfAdjoint broadening data.broadening_pos.ne'
  have hR : Continuous R := hG .retarded
  have hA : Continuous A := hG .advanced
  have hss : Continuous (fun E => sameSideVertexTraceRemainder X Y (R E) (A E)) := by
    unfold sameSideVertexTraceRemainder
    exact continuous_const.mul ((continuous_twoGreenVertexTraceKernel X Y hR hR).add (continuous_twoGreenVertexTraceKernel Y X hA hA))
  have hraInt : IntervalIntegrable ra volume a b :=
    data.occupationDerivative_intervalIntegrable.mul_continuousOn (continuous_twoGreenVertexTraceKernel X Y hR hA).continuousOn
  have hssInt : IntervalIntegrable ss volume a b :=
    data.occupationDerivative_intervalIntegrable.mul_continuousOn hss.continuousOn
  have hpoint : (fun E => occupationDerivative E *
      regularizedStredaSurfacePrimitiveTrace hamiltonian X Y E broadening) =
      fun E => ra E - ss E := by
    funext E
    rw [regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen]
    simp only [suppliedGreenStredaIPrimitiveTraceKernel, ra, ss, R, A, mul_sub]
  rw [data.regularizedTracedBastinEnergyIntegral_eq_boundary_add_surface_add_sea X Y,
    hpoint, intervalIntegral.integral_sub hraInt hssInt, neg_sub]
  ring

/-- Dropping everything but RA costs the endpoint mismatch as well as the same-side
and conventional II terms. Their smallness needs model input; compare Crépieux–Bruno,
arXiv:cond-mat/0101376, the assumptions before Eq. (29) and the full Eq. (A10). -/
theorem norm_regularizedTracedBastinEnergyIntegral_sub_RA_le :
    ‖regularizedTracedBastinEnergyIntegral hamiltonian X Y broadening a b occupation -
      (-(∫ E in a..b, occupationDerivative E *
        twoGreenVertexTraceKernel X (retardedResolvent hamiltonian E broadening)
          Y (advancedResolvent hamiltonian E broadening)))‖ ≤
      ‖regularizedTracedStredaBoundaryTerm hamiltonian X Y broadening a b occupation‖ +
      (∫ E in Set.uIoc a b, ‖occupationDerivative E *
        sameSideVertexTraceRemainder X Y (retardedResolvent hamiltonian E broadening)
          (advancedResolvent hamiltonian E broadening)‖) +
      (∫ E in Set.uIoc a b, ‖occupation E *
        regularizedStredaIITraceKernel hamiltonian X Y E broadening‖) := by
  rw [data.regularizedTracedBastinEnergyIntegral_eq_RA_add_remainders X Y,
    add_sub_right_comm, add_sub_right_comm, add_sub_cancel_right]
  exact (norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl intervalIntegral.norm_integral_le_integral_norm_uIoc))
        intervalIntegral.norm_integral_le_integral_norm_uIoc)

/-- A vanishing occupation slope removes the surface integral but not the cutoff.
A step inside the interval does not satisfy the occupation hypotheses. -/
theorem regularizedTracedBastinEnergyIntegral_eq_boundary_add_stredaII_of_derivative_ae_zero
    (hzero : ∀ᵐ E ∂volume, E ∈ Set.uIoc a b → occupationDerivative E = 0) :
    regularizedTracedBastinEnergyIntegral hamiltonian X Y broadening a b occupation =
      regularizedTracedStredaBoundaryTerm hamiltonian X Y broadening a b occupation +
      (∫ E in a..b, occupation E * regularizedStredaIITraceKernel hamiltonian X Y E broadening) := by
  have hs : -(∫ E in a..b, occupationDerivative E *
      regularizedStredaSurfacePrimitiveTrace hamiltonian X Y E broadening) = 0 :=
    neg_eq_zero.mpr (intervalIntegral.integral_zero_ae (hzero.mono fun E h hE => by rw [h hE, zero_mul]))
  rw [data.regularizedTracedBastinEnergyIntegral_eq_boundary_add_surface_add_sea X Y, hs, add_zero]

end TracedStredaKernelFacts

/-- For the strict Fermi step, cut the interval at `μ` before integrating by parts.
The upper contribution is the primitive at the Fermi energy (compare Crépieux–Bruno,
arXiv:cond-mat/0101376, Eq. (A14)); the lower cutoff survives at fixed broadening.
This does not differentiate a discontinuous occupation or take a temperature limit. -/
theorem regularizedTracedBastinEnergyIntegral_zeroTemperatureOccupation
    {hamiltonian : H →L[ℂ] H} {broadening a b μ : ℝ}
    (hself : IsSelfAdjoint hamiltonian) (hη : 0 < broadening) (hμ : μ ∈ Set.Icc a b)
    (X Y : H →L[ℂ] H) :
    regularizedTracedBastinEnergyIntegral hamiltonian X Y broadening a b
      (fun E => (zeroTemperatureOccupation μ E : ℂ)) =
      regularizedStredaSurfacePrimitiveTrace hamiltonian X Y μ broadening -
        regularizedStredaSurfacePrimitiveTrace hamiltonian X Y a broadening +
      (∫ E in a..μ, regularizedStredaIITraceKernel hamiltonian X Y E broadening) := by
  let B (E : ℝ) := regularizedBastinTraceIntegrand hamiltonian X Y E broadening
  have hi : IntervalIntegrable B volume a b := by
    simp only [B, regularizedBastinTraceIntegrand_eq_surfaceDerivative_add_stredaII]
    exact ((continuous_regularizedStredaSurfacePrimitiveTraceDerivative_energy
      hamiltonian hself X Y broadening hη).add
      (continuous_regularizedStredaIITraceKernel_energy hamiltonian hself X Y broadening hη)).intervalIntegrable _ _
  have data : TracedStredaKernelFacts hamiltonian broadening a μ (fun _ => 1) (fun _ => 0) :=
    ⟨hself, hη, continuousOn_const, fun E _ => hasDerivAt_const E (1 : ℂ), intervalIntegrable_const⟩
  unfold regularizedTracedBastinEnergyIntegral
  calc
    _ = ∫ E in a..b, (Set.Iio μ).indicator B E := by
      apply intervalIntegral.integral_congr
      intro E _
      by_cases h : E < μ <;> simp [B, zeroTemperatureOccupation, Set.indicator, h]
    _ = ∫ E in a..μ, B E := integral_indicator_Iio B hμ.1 hμ.2 hi
    _ = _ := by
      simpa only [regularizedTracedBastinEnergyIntegral, regularizedTracedStredaBoundaryTerm,
        one_mul, B] using
        data.regularizedTracedBastinEnergyIntegral_eq_boundary_add_stredaII_of_derivative_ae_zero
          X Y (Filter.Eventually.of_forall fun _ _ => rfl)

end
end Transport
end QuantumTheory
