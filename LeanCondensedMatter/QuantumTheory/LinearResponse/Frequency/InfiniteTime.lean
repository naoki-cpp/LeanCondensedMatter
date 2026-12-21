import LeanCondensedMatter.Math.Analysis.ODE
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.FiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.Integrability
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option linter.style.header false

/-!
# Observation-time convergence of adiabatic response

This module owns the representation-independent half-infinite adiabatic transform of a scalar
causal kernel. At fixed frequency `ω` and switching rate `η`, it records

```text
∫₀ᵀ dτ exp ((i ω - η) τ) K(τ)
  ⟶ ∫_(0,∞) dτ exp ((i ω - η) τ) K(τ)
```

under an explicit Bochner-integrability hypothesis on the positive-lag kernel.

For bounded observables, this module also owns convergence of the finite causal observation
window to the fixed-positive-rate susceptibility, using automatic adiabatic integrability.

The layer is independent of particle statistics, Fock-space realizations, current operators,
lattice geometry, and conductivity normalization. Operator-specific sufficient conditions for
integrability remain in `Frequency.Integrability`; physical current realizations consume the generic
stationary `ResponseChannel` interface.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

/-- Bochner integrability of the Fourier–Laplace integrand at positive lags.
Unlike `AdiabaticIntegrable`, this imposes no sign condition on `η`. -/
def FourierLaplaceLagIntegrable (kernel : ℝ → ℂ) (ω η : ℝ) : Prop :=
  MeasureTheory.IntegrableOn
    (fun τ => adiabaticFrequencyPhase ω η τ * kernel τ)
    (Set.Ioi (0 : ℝ)) MeasureTheory.volume

/-- The half-infinite adiabatic transform at fixed frequency and switching rate. -/
noncomputable def infiniteTimeAdiabaticTransform
    (kernel : ℝ → ℂ) (ω η : ℝ) : ℂ :=
  ∫ τ in Set.Ioi (0 : ℝ), adiabaticFrequencyPhase ω η τ * kernel τ

/-- Integrability of the weighted positive-lag kernel is sufficient for the observation-time
limit of the finite-time adiabatic transform. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticTransform
    (kernel : ℝ → ℂ) (ω η : ℝ)
    (hInt : FourierLaplaceLagIntegrable kernel ω η) :
    HasInfiniteObservationTimeLimit
      (finiteTimeAdiabaticTransform kernel ω η)
      (infiniteTimeAdiabaticTransform kernel ω η) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi (b := id) (0 : ℝ) hInt Filter.tendsto_id

open Set MeasureTheory Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- On the causal half-line the commutator lag transform equals the whole-line retarded
susceptibility. This is an identity of totalized integrals, not a regulator-removal limit. -/
theorem infiniteTimeAdiabaticTransform_commutator_eq_susceptibility
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (A B : H →L[ℂ] H) (ω η : ℝ) :
    infiniteTimeAdiabaticTransform
        (fun τ => commutatorSusceptibility U hbar
          expectation A B τ 0) ω η =
      adiabaticFrequencyDomainSusceptibility U hbar expectation A B ω η := by
  rw [infiniteTimeAdiabaticTransform, adiabaticFrequencyDomainSusceptibility,
    integral_adiabaticFrequencySusceptibilityIntegrand_eq_Ioi_zero
      U hbar expectation A B ω η]
  exact setIntegral_congr_fun measurableSet_Ioi
    (adiabaticFrequencySusceptibilityIntegrand_eqOn_Ioi U hbar expectation A B ω η).symm

/-- A bounded scalar kernel has a vanishing upper adiabatic boundary
at strictly positive switching rate. No decay of the kernel itself is assumed. -/
theorem tendsto_adiabaticFrequencyPhase_mul_of_bounded
    (K : ℝ → ℂ) (ω η : ℝ) (hη : 0 < η) (C : ℝ)
    (hK : ∀ t, ‖K t‖ ≤ C) :
    Tendsto (fun T : ℝ => adiabaticFrequencyPhase ω η T * K T) atTop (𝓝 0) := by
  apply NormedSpace.tendsto_zero_of_norm_le_exp_mul _ C (-η) (neg_lt_zero.mpr hη)
  intro T _
  have hphase : ‖adiabaticFrequencyPhase ω η T‖ = Real.exp (-η * T) := by
    rw [adiabaticFrequencyPhase, Complex.norm_exp]
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im]
  rw [norm_mul, hphase, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hK T) (Real.exp_nonneg _)

/-- Restrict an integrable causal susceptibility to the positive-lag commutator. -/
theorem AdiabaticIntegrable.lag
    {U : Multiplicative ℝ →* unitary (H →L[ℂ] H)} {hbar : ℝ}
    {expectation : NormalizedFunctional (H →L[ℂ] H)} {A B : H →L[ℂ] H} {ω η : ℝ}
    (h : AdiabaticIntegrable U hbar expectation A B ω η) :
    FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation A B τ 0) ω η :=
  h.integrable.integrableOn.congr_fun
    (adiabaticFrequencySusceptibilityIntegrand_eqOn_Ioi U hbar expectation A B ω η)
    measurableSet_Ioi

/-- At positive switching rate, bounded free dynamics give an integrable
whole-line retarded integrand, without a separate measurability hypothesis. -/
theorem adiabaticIntegrable_of_bounded_pos
    (system : BoundedFreeSystem H) (expectation : NormalizedFunctional (H →L[ℂ] H))
    (A B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    AdiabaticIntegrable (freePropagatorGroup system) system.hbar expectation A B ω η :=
  (adiabaticIntegrable_iff _ _ _ _ _ _ _).mpr ⟨hη,
    (continuous_commutatorSusceptibility _ _ (t := id) (s := fun _ : ℝ => 0) expectation A B
      (continuous_heisenbergEvolution system A) continuous_const).aestronglyMeasurable⟩

namespace ResponseChannel

/-- Fixed-frequency, fixed-rate half-line lag transform of a channel, including its stationary
contact expectation. Its interpretation as an observation-time limit requires stationarity. -/
noncomputable def infiniteTimeAdiabaticResponse
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
    (expectation : NormalizedFunctional (H →L[ℂ] H)) (ω η : ℝ) : ℂ :=
  infiniteTimeAdiabaticTransform
      (fun τ => commutatorSusceptibility U hbar expectation
        channel.measured channel.source τ 0) ω η +
    expectation channel.observableVariation

/-- At positive switching rate the full response at a fixed source is a
complex-linear functional of the measured observable and contact variation.
Bounded free dynamics supply the integrability required for additivity. -/
noncomputable def infiniteTimeAdiabaticResponseMeasuredLinearMap
    (system : BoundedFreeSystem H) (expectation : NormalizedFunctional (H →L[ℂ] H))
    (B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    ((H →L[ℂ] H) × (H →L[ℂ] H)) →ₗ[ℂ] ℂ := by
  let U := freePropagatorGroup system
  let K := fun τ => adiabaticFrequencyPhase ω η τ •
    (retardedSusceptibilityBilinearMap U system.hbar expectation τ 0).flip B
  have hInt (A : H →L[ℂ] H) : Integrable (fun τ => K τ A) :=
    (adiabaticIntegrable_of_bounded_pos system expectation A B ω η hη).integrable
  have eval (A V : H →L[ℂ] H) :
      infiniteTimeAdiabaticResponse ⟨A, B, V⟩ U system.hbar expectation ω η =
        (∫ τ, K τ A) + expectation V := by
    simp only [infiniteTimeAdiabaticResponse,
      infiniteTimeAdiabaticTransform_commutator_eq_susceptibility]
    rfl
  refine
    { toFun := fun p => infiniteTimeAdiabaticResponse ⟨p.1, B, p.2⟩ U system.hbar expectation ω η
      map_add' := ?_
      map_smul' := ?_ }
  · rintro ⟨A, V⟩ ⟨C, W⟩
    simp only [Prod.fst_add, Prod.snd_add, eval, map_add, integral_add (hInt A) (hInt C)]
    abel
  · rintro c ⟨A, V⟩
    simp only [Prod.smul_fst, Prod.smul_snd, eval, map_smul, integral_smul, smul_add,
      RingHom.id_apply]

/-- Stationarity and integrability of the phase-weighted lag kernel give the observation-time
limit. No sign restriction on the switching rate is imposed beyond that integrability hypothesis. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary U expectation) (ω η : ℝ)
    (hInt : FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation
        channel.measured channel.source τ 0) ω η) :
    HasInfiniteObservationTimeLimit
      (channel.finiteTimeAdiabaticResponse U hbar expectation ω η)
      (channel.infiniteTimeAdiabaticResponse U hbar expectation ω η) := by
  have h := hasInfiniteObservationTimeLimit_finiteTimeAdiabaticTransform
    (fun τ => commutatorSusceptibility U hbar expectation
      channel.measured channel.source τ 0) ω η hInt
  unfold HasInfiniteObservationTimeLimit at h ⊢
  have hC : Tendsto (fun _ : ℝ => expectation channel.observableVariation)
      atTop (𝓝 (expectation channel.observableVariation)) := tendsto_const_nhds
  apply (h.add hC).congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  exact (channel.finiteTimeAdiabaticResponse_eq_stationaryLag
    U hbar expectation hstationary ω η hT).symm

/-- Almost everywhere strong measurability of the commutator at positive lags suffices for the
stationary observation-time limit at fixed positive rate. This is not a rate or volume limit. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary_pos
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary U expectation) (ω η : ℝ) (hη : 0 < η)
    (hMeas : AEStronglyMeasurable (fun τ => commutatorSusceptibility U hbar expectation
      channel.measured channel.source τ 0) (volume.restrict (Ioi (0 : ℝ)))) :
    HasInfiniteObservationTimeLimit
      (channel.finiteTimeAdiabaticResponse U hbar expectation ω η)
      (channel.infiniteTimeAdiabaticResponse U hbar expectation ω η) := by
  apply channel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary
    U hbar expectation hstationary ω η
  exact ((adiabaticIntegrable_iff U hbar expectation _ _ ω η).mpr ⟨hη, hMeas⟩).lag

/-- For a bounded free system the lag kernel is automatically measurable, so
stationarity and positive switching rate alone give the observation-time limit
for any response channel. A fixed scalar normalization preserves this limit. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_bounded_stationary_pos
    (channel : ResponseChannel H) (system : BoundedFreeSystem H)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (ω η : ℝ) (hη : 0 < η) :
    HasInfiniteObservationTimeLimit
      (channel.finiteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar expectation ω η)
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar expectation ω η) :=
  channel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary
    (freePropagatorGroup system) system.hbar expectation hstationary ω η
    (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag

/-- The exact missing causal tail at a nonnegative observation time is the switched
half-line response of the evolved measured vertex, with the original source and
no contact. Stationarity keeps the original contact unchanged; it is not added
a second time in the tail. Both responses use the same positive switching rate. -/
theorem finiteTimeAdiabaticResponse_add_shiftedTail
    (channel : ResponseChannel H) (system : BoundedFreeSystem H)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (ω η : ℝ) (hη : 0 < η) {T : ℝ} (hT : 0 ≤ T) :
    let U := freePropagatorGroup system
    channel.finiteTimeAdiabaticResponse U system.hbar expectation ω η T +
      adiabaticFrequencyPhase ω η T *
        infiniteTimeAdiabaticResponse
          (fixed (heisenbergEvolution U T channel.measured) channel.source) U system.hbar expectation ω η =
      channel.infiniteTimeAdiabaticResponse U system.hbar expectation ω η := by
  let U := freePropagatorGroup system
  let f (t : ℝ) := adiabaticFrequencyPhase ω η t *
    commutatorSusceptibility U system.hbar expectation channel.measured channel.source t 0
  have hf : IntegrableOn f (Ioi 0) :=
    (adiabaticIntegrable_of_bounded_pos system expectation channel.measured channel.source
      ω η hη).lag
  have hshift : (∫ t in Ioi T, f t) = ∫ t in Ioi (0 : ℝ), f (t + T) := by
    have he : MeasurableEmbedding (fun t : ℝ => t + T) :=
      (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding
    calc
      _ = ∫ t in Ioi T, f t ∂Measure.map (fun t => t + T) volume := by
        rw [map_add_right_eq_self]
      _ = _ := by
        rw [he.setIntegral_map]
        congr 1
        ext t
        simp
  have htail :
      (∫ t in Ioi T, f t) =
        adiabaticFrequencyPhase ω η T *
          infiniteTimeAdiabaticResponse
            (fixed (heisenbergEvolution U T channel.measured) channel.source) U system.hbar expectation ω η := by
    simp only [infiniteTimeAdiabaticResponse, infiniteTimeAdiabaticTransform, fixed, map_zero, add_zero]
    rw [hshift, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [f, adiabaticFrequencyPhase, Complex.ofReal_add, mul_add, Complex.exp_add,
      commutatorSusceptibility, heisenbergEvolution_heisenbergEvolution, add_comm T t]
    ring
  dsimp only
  rw [finiteTimeAdiabaticResponse_eq_stationaryLag channel U system.hbar expectation
    hstationary ω η hT, ← htail, infiniteTimeAdiabaticResponse]
  change ((∫ t in (0 : ℝ)..T, f t) + expectation channel.observableVariation) +
    (∫ t in Ioi T, f t) = (∫ t in Ioi (0 : ℝ), f t) + expectation channel.observableVariation
  rw [add_right_comm, intervalIntegral.integral_interval_add_Ioi hf (hf.mono_set (Ioi_subset_Ioi hT))]

/-- A stationary bounded response satisfying the finite displacement boundary
identity has a fixed-positive-rate infinite-time value equal to minus the
adiabatic exponent times the displacement susceptibility. This consumes
the finite-time identity, so model-level realizations do not have to repeat
their measured-operator and contact proofs. -/
theorem infiniteTimeAdiabaticResponse_eq_of_displacement_boundary
    (channel : ResponseChannel H) (system : BoundedFreeSystem H)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η)
    (hfinite : ∀ T : ℝ, 0 ≤ T →
      let K := fun τ => commutatorSusceptibility (freePropagatorGroup system)
        system.hbar expectation D channel.source τ 0
      channel.finiteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar expectation ω η T =
        adiabaticFrequencyPhase ω η T * K T -
          (Complex.I * (ω : ℂ) - (η : ℂ)) *
            finiteTimeAdiabaticTransform K ω η T) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
      system.hbar expectation ω η =
      -(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
          system.hbar expectation D channel.source ω η := by
  let U := freePropagatorGroup system
  let K := fun τ => commutatorSusceptibility U system.hbar expectation D channel.source τ 0
  let z := Complex.I * (ω : ℂ) - (η : ℂ)
  have hboundary : Tendsto (fun T : ℝ => adiabaticFrequencyPhase ω η T * K T)
      atTop (𝓝 0) :=
    tendsto_adiabaticFrequencyPhase_mul_of_bounded K ω η hη _
      (fun T => norm_commutatorSusceptibility_le U system.hbar expectation D channel.source T 0)
  have htransform := hasInfiniteObservationTimeLimit_finiteTimeAdiabaticTransform K ω η
    (adiabaticIntegrable_of_bounded_pos system expectation D channel.source ω η hη).lag
  unfold HasInfiniteObservationTimeLimit at htransform
  have hresponse :=
    channel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_bounded_stationary_pos
      system expectation hstationary ω η hη
  unfold HasInfiniteObservationTimeLimit at hresponse
  rw [neg_mul, ← infiniteTimeAdiabaticTransform_commutator_eq_susceptibility]
  apply tendsto_nhds_unique hresponse
  have h := hboundary.sub (htransform.const_mul z)
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact (hfinite T hT).symm

/-- The full stationary response of a bounded displacement derivative, with
the contact in `ofDisplacement`, is minus the adiabatic phase derivative times
the displacement susceptibility at positive switching rate. This takes the
observation time to infinity, not the switching rate or frequency to zero. -/
theorem infiniteTimeAdiabaticResponse_of_displacement
    (system : BoundedFreeSystem H) (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    (ofDisplacement system.hbar system.hamiltonian.1 D B 1).infiniteTimeAdiabaticResponse
      (freePropagatorGroup system) system.hbar expectation ω η =
      -(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
          system.hbar expectation D B ω η :=
  infiniteTimeAdiabaticResponse_eq_of_displacement_boundary
    (ofDisplacement system.hbar system.hamiltonian.1 D B 1) system expectation
      hstationary D ω η hη (fun T hT =>
        finiteTimeAdiabaticResponse_of_displacement system expectation hstationary D B ω η (T := T) hT)

end ResponseChannel

end
end LinearResponse
end QuantumTheory
