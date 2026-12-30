import LeanCondensedMatter.Math.Analysis.ODE.Laplace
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
For the causal commutator and Fourier sign, compare Rostami et al.,
arXiv:2102.04425, Eqs. (12) and (15): `i(ω+iη) = iω-η`.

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
    (kernel : ℝ → ℂ) (ω η : ℝ)
    (hInt : FourierLaplaceLagIntegrable kernel ω η) : ℂ :=
  have _hi : MeasureTheory.Integrable (fun τ => adiabaticFrequencyPhase ω η τ * kernel τ)
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := hInt
  ∫ τ in Set.Ioi (0 : ℝ), adiabaticFrequencyPhase ω η τ * kernel τ

/-- Restrict a half-line integrability proof to a finite positive observation window. -/
theorem FourierLaplaceLagIntegrable.interval {kernel : ℝ → ℂ} {ω η T : ℝ}
    (h : FourierLaplaceLagIntegrable kernel ω η) (hT : 0 ≤ T) :
    IntervalIntegrable (fun τ => adiabaticFrequencyPhase ω η τ * kernel τ)
      MeasureTheory.volume 0 T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
    (MeasureTheory.IntegrableOn.mono_set h Set.Ioc_subset_Ioi_self)

/-- Integrability of the weighted positive-lag kernel is sufficient for the observation-time
limit of the finite-time adiabatic transform. Projecting the upper endpoint onto the
nonnegative half-line uses only the available positive-lag hypothesis and leaves all
nonnegative observation windows unchanged. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticTransform
    (kernel : ℝ → ℂ) (ω η : ℝ)
    (hInt : FourierLaplaceLagIntegrable kernel ω η) :
    HasInfiniteObservationTimeLimit
      (fun T => finiteTimeAdiabaticTransform kernel ω η (max 0 T)
        (hInt.interval (le_max_left _ _)))
      (infiniteTimeAdiabaticTransform kernel ω η hInt) :=
  MeasureTheory.intervalIntegral_tendsto_integral_Ioi (b := fun T => max 0 T) (0 : ℝ) hInt
    (Filter.tendsto_atTop_mono (fun T => le_max_right 0 T) Filter.tendsto_id)

open Set MeasureTheory Filter Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]

/-- Restrict an integrable causal susceptibility to the positive-lag commutator.
No positivity of the rate is needed for this restriction. -/
theorem fourierLaplaceLagIntegrable_of_integrable
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (A B : H →L[ℂ] H) (ω η : ℝ)
    (hInt : Integrable (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η)) :
    FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation A B τ 0) ω η :=
  hInt.integrableOn.congr_fun
    (adiabaticFrequencySusceptibilityIntegrand_eqOn_Ioi U hbar expectation A B ω η)
    measurableSet_Ioi

/-- On the causal half-line the commutator lag transform equals the whole-line retarded
susceptibility when the switched kernel is integrable. The rate is kept fixed. -/
theorem infiniteTimeAdiabaticTransform_commutator_eq_susceptibility
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (A B : H →L[ℂ] H) (ω η : ℝ)
    (hInt : Integrable (adiabaticFrequencySusceptibilityIntegrand U hbar expectation A B ω η)) :
    infiniteTimeAdiabaticTransform
        (fun τ => commutatorSusceptibility U hbar
          expectation A B τ 0) ω η
        (fourierLaplaceLagIntegrable_of_integrable U hbar expectation A B ω η hInt) =
      adiabaticFrequencyDomainSusceptibility U hbar expectation A B ω η hInt := by
  have hi := hInt.integrableOn (s := Ioi (0 : ℝ))
  have hlag := hi.congr_fun
    (adiabaticFrequencySusceptibilityIntegrand_eqOn_Ioi U hbar expectation A B ω η) measurableSet_Ioi
  rw [infiniteTimeAdiabaticTransform, adiabaticFrequencyDomainSusceptibility,
    integral_adiabaticFrequencySusceptibilityIntegrand_eq_Ioi_zero
      U hbar expectation A B ω η hInt]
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
  simpa [adiabaticFrequencyPhase, Complex.norm_exp, Complex.mul_re, Complex.sub_re,
    Complex.sub_im, mul_comm C] using
    mul_le_mul_of_nonneg_left (hK T) (Real.exp_nonneg (-η * T))

/-- Restrict an integrable causal susceptibility to the positive-lag commutator. -/
theorem AdiabaticIntegrable.lag
    {U : Multiplicative ℝ →* unitary (H →L[ℂ] H)} {hbar : ℝ} [NeZero hbar]
    {expectation : (H →L[ℂ] H) →L[ℂ] ℂ} {A B : H →L[ℂ] H} {ω η : ℝ}
    (h : AdiabaticIntegrable U hbar expectation A B ω η) :
    FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation A B τ 0) ω η :=
  fourierLaplaceLagIntegrable_of_integrable U hbar expectation A B ω η h.integrable

/-- Stationarity transfers a positive-lag convergence proof to every finite response.
At negative endpoints the causal integrand vanishes almost everywhere. -/
theorem intervalIntegrable_retarded_of_stationary
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (hstationary : IsStationary U expectation)
    (A B : H →L[ℂ] H) (ω η T : ℝ)
    (hInt : FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation A B τ 0) ω η) :
    IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      retardedSusceptibility U hbar expectation A B T s) volume 0 T := by
  rcases le_total 0 T with hT | hT
  · exact intervalIntegrable_retarded_of_stationaryLag U hbar expectation hstationary
      A B ω η hT (hInt.interval hT)
  · exact intervalIntegrable_finiteTimeRetardedIntegrand_of_nonpos _ _ _ _ _ _ _ hT

namespace ResponseChannel

/-- Fixed-frequency, fixed-rate half-line lag transform of a channel, including its stationary
contact expectation. Its interpretation as an observation-time limit requires stationarity. -/
noncomputable def infiniteTimeAdiabaticResponse
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
    [_hbar_ne : NeZero hbar] (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (ω η : ℝ)
    (hInt : FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation
        channel.measured channel.source τ 0) ω η) : ℂ :=
  infiniteTimeAdiabaticTransform
      (fun τ => commutatorSusceptibility U hbar expectation
        channel.measured channel.source τ 0) ω η hInt +
    expectation channel.observableVariation

/-- Integrate a family of linear forms whose evaluation on each observable is integrable. -/
private noncomputable def integratedMeasuredKernel (K : ℝ → (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (hK : ∀ A, Integrable (fun τ => K τ A)) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun A :=
    have hA := hK A
    ∫ τ, K τ A
  map_add' A C := by
    have hsum := hK (A + C)
    have hA := hK A
    have hC := hK C
    simp only [map_add, integral_add hA hC]
  map_smul' c A := by
    have hsmul := hK (c • A)
    have hA := hK A
    simp only [map_smul, integral_smul, RingHom.id_apply]

/-- At positive switching rate the full response at a fixed source is a
complex-linear functional of the measured observable and contact variation.
Bounded free dynamics supply the integrability required for additivity. -/
noncomputable def infiniteTimeAdiabaticResponseMeasuredLinearMap
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    ((H →L[ℂ] H) × (H →L[ℂ] H)) →ₗ[ℂ] ℂ := by
  let U := freePropagatorGroup system
  let K := fun τ => adiabaticFrequencyPhase ω η τ •
    (retardedSusceptibilityBilinearMap U system.hbar expectation τ 0).flip B
  have hInt (A : H →L[ℂ] H) : Integrable (fun τ => K τ A) :=
    (adiabaticIntegrable_of_bounded_pos system expectation A B ω η hη).integrable
  let L := integratedMeasuredKernel K hInt
  have eval (A V : H →L[ℂ] H) :
      infiniteTimeAdiabaticResponse ⟨A, B, V⟩ U system.hbar expectation ω η
          (adiabaticIntegrable_of_bounded_pos system expectation A B ω η hη).lag =
        L A + expectation V := by
    have hi := (adiabaticIntegrable_of_bounded_pos system expectation A B ω η hη).integrable
    unfold infiniteTimeAdiabaticResponse
    rw [infiniteTimeAdiabaticTransform_commutator_eq_susceptibility _ _ _ _ _ _ _ hi]
    rfl
  refine
    { toFun := fun p => infiniteTimeAdiabaticResponse ⟨p.1, B, p.2⟩ U system.hbar expectation ω η
        (adiabaticIntegrable_of_bounded_pos system expectation p.1 B ω η hη).lag
      map_add' := ?_
      map_smul' := ?_ }
  · rintro ⟨A, V⟩ ⟨C, W⟩
    simp only [Prod.fst_add, Prod.snd_add, eval, map_add]
    abel
  · rintro c ⟨A, V⟩
    simp only [Prod.smul_fst, Prod.smul_snd, eval, map_smul, smul_add,
      RingHom.id_apply]

/-- Stationarity and integrability of the phase-weighted lag kernel give the observation-time
limit. No sign restriction on the switching rate is imposed beyond that integrability hypothesis. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary U expectation) (ω η : ℝ)
    (hInt : FourierLaplaceLagIntegrable
      (fun τ => commutatorSusceptibility U hbar expectation
        channel.measured channel.source τ 0) ω η) :
    HasInfiniteObservationTimeLimit
      (fun T => channel.finiteTimeAdiabaticResponse U hbar expectation ω η T
        (intervalIntegrable_retarded_of_stationary U hbar expectation hstationary
          _ _ ω η T hInt))
      (channel.infiniteTimeAdiabaticResponse U hbar expectation ω η hInt) := by
  have h := hasInfiniteObservationTimeLimit_finiteTimeAdiabaticTransform
    (fun τ => commutatorSusceptibility U hbar expectation
      channel.measured channel.source τ 0) ω η hInt
  unfold HasInfiniteObservationTimeLimit at h ⊢
  apply (h.add tendsto_const_nhds).congr'
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [max_eq_right hT]
  exact (channel.finiteTimeAdiabaticResponse_eq_stationaryLag
    U hbar expectation hstationary ω η hT (hInt.interval hT)).symm

/-- Almost everywhere strong measurability of the commutator at positive lags suffices for the
stationary observation-time limit at fixed positive rate. This is not a rate or volume limit. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary_pos
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary U expectation) (ω η : ℝ) (hη : 0 < η)
    (hMeas : AEStronglyMeasurable (fun τ => commutatorSusceptibility U hbar expectation
      channel.measured channel.source τ 0) (volume.restrict (Ioi (0 : ℝ)))) :
    HasInfiniteObservationTimeLimit
      (fun T => channel.finiteTimeAdiabaticResponse U hbar expectation ω η T
        (intervalIntegrable_retarded_of_stationary U hbar expectation hstationary _ _ ω η T
          ((adiabaticIntegrable_iff U hbar expectation _ _ ω η).mpr ⟨hη, hMeas⟩).lag))
      (channel.infiniteTimeAdiabaticResponse U hbar expectation ω η
        ((adiabaticIntegrable_iff U hbar expectation _ _ ω η).mpr ⟨hη, hMeas⟩).lag) := by
  exact channel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary
    U hbar expectation hstationary ω η
    ((adiabaticIntegrable_iff U hbar expectation _ _ ω η).mpr ⟨hη, hMeas⟩).lag

/-- For a bounded free system the lag kernel is automatically measurable, so
stationarity and positive switching rate alone give the observation-time limit
for any response channel. A fixed scalar normalization preserves this limit. -/
theorem hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_bounded_stationary_pos
    (channel : ResponseChannel H) (system : BoundedFreeSystem H)
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (ω η : ℝ) (hη : 0 < η) :
    HasInfiniteObservationTimeLimit
      (fun T => channel.finiteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar expectation ω η T
        (intervalIntegrable_finiteTimeRetardedIntegrand_all system expectation _ _ ω η T))
      (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar expectation ω η (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag) :=
  channel.hasInfiniteObservationTimeLimit_finiteTimeAdiabaticResponse_of_stationary
    (freePropagatorGroup system) system.hbar expectation hstationary ω η
    (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag

private theorem integral_interval_add_shifted_Ioi {f g : ℝ → ℂ} {T : ℝ} (hT : 0 ≤ T)
    (c : ℂ) (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (_hinterval : IntervalIntegrable f volume 0 T) (heq : ∀ t, f (t + T) = c * g t) :
    (∫ t in (0 : ℝ)..T, f t) + c * (∫ t in Ioi (0 : ℝ), g t) =
      ∫ t in Ioi (0 : ℝ), f t := by
  have htailInt : IntegrableOn f (Ioi T) := hf.mono_set (Ioi_subset_Ioi hT)
  have hpre := ((measurePreserving_add_right (volume : Measure ℝ) T).integrableOn_comp_preimage
    (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding).mpr htailInt
  have hshifted : IntegrableOn (fun t => f (t + T)) (Ioi (T - T)) := by
    rw [preimage_add_const_Ioi] at hpre
    exact hpre
  have hshiftInt : IntegrableOn (fun t => f (t + T)) (Ioi 0) := by
    rwa [sub_self] at hshifted
  have hphase := hg.const_mul c
  have hshift : (∫ t in Ioi T, f t) = ∫ t in Ioi (0 : ℝ), f (t + T) := by
    rw [← (measurePreserving_add_right (volume : Measure ℝ) T).setIntegral_preimage_emb
      (Homeomorph.addRight T).isClosedEmbedding.measurableEmbedding f (Ioi T),
      preimage_add_const_Ioi, sub_self]
  have htail : (∫ t in Ioi (0 : ℝ), f (t + T)) = c * ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ => heq t
  rw [← htail, ← hshift, intervalIntegral.integral_interval_add_Ioi hf htailInt]

/-- The exact missing causal tail at a nonnegative observation time is the switched
half-line response of the evolved measured vertex, with the original source and
no contact. Stationarity keeps the original contact unchanged; it is not added
a second time in the tail. Both responses use the same positive switching rate. -/
theorem finiteTimeAdiabaticResponse_add_shiftedTail
    (channel : ResponseChannel H) (system : BoundedFreeSystem H)
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (ω η : ℝ) (hη : 0 < η) {T : ℝ} (hT : 0 ≤ T) :
    let U := freePropagatorGroup system
    channel.finiteTimeAdiabaticResponse U system.hbar expectation ω η T
        (intervalIntegrable_finiteTimeRetardedIntegrand system expectation _ _ ω η T hT) +
      adiabaticFrequencyPhase ω η T *
        infiniteTimeAdiabaticResponse
          (fixed (heisenbergEvolution U T channel.measured) channel.source) U system.hbar expectation ω η
            (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag =
      channel.infiniteTimeAdiabaticResponse U system.hbar expectation ω η
        (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag := by
  let U := freePropagatorGroup system
  let f (t : ℝ) := adiabaticFrequencyPhase ω η t *
    commutatorSusceptibility U system.hbar expectation channel.measured channel.source t 0
  have hf : IntegrableOn f (Ioi 0) :=
    (adiabaticIntegrable_of_bounded_pos system expectation channel.measured channel.source
      ω η hη).lag
  have hinterval : IntervalIntegrable f volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr (hf.mono_set Ioc_subset_Ioi_self)
  have hfree := (adiabaticIntegrable_of_bounded_pos system expectation
    (heisenbergEvolution U T channel.measured) channel.source ω η hη).lag
  unfold FourierLaplaceLagIntegrable at hfree
  dsimp only
  rw [finiteTimeAdiabaticResponse_eq_stationaryLag channel U system.hbar expectation
    hstationary ω η hT hinterval]
  simp only [infiniteTimeAdiabaticResponse, fixed, map_zero, add_zero]
  rw [add_right_comm]
  refine congrArg (fun z => z + expectation channel.observableVariation)
    (integral_interval_add_shifted_Ioi hT (adiabaticFrequencyPhase ω η T) hf hfree hinterval ?_)
  intro t
  simp only [adiabaticFrequencyPhase, Complex.ofReal_add, mul_add, Complex.exp_add,
    commutatorSusceptibility, heisenbergEvolution_heisenbergEvolution, add_comm T t]
  ring

/-- A stationary bounded response satisfying the finite displacement boundary
identity has a fixed-positive-rate infinite-time value equal to minus the
adiabatic exponent times the displacement susceptibility. This consumes
the finite-time identity, so model-level realizations do not have to repeat
their measured-operator and contact proofs. -/
theorem infiniteTimeAdiabaticResponse_eq_of_displacement_boundary
    (channel : ResponseChannel H) (system : BoundedFreeSystem H)
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η)
    (hfinite : ∀ (T : ℝ) (hT : 0 ≤ T),
      let K := fun τ => commutatorSusceptibility (freePropagatorGroup system)
        system.hbar expectation D channel.source τ 0
      channel.finiteTimeAdiabaticResponse (freePropagatorGroup system)
        system.hbar expectation ω η T
          (intervalIntegrable_finiteTimeRetardedIntegrand system expectation _ _ ω η T hT) =
        adiabaticFrequencyPhase ω η T * K T -
          (Complex.I * (ω : ℂ) - (η : ℂ)) *
            finiteTimeAdiabaticTransform K ω η T
              (intervalIntegrable_finiteTimeCommutatorIntegrand system expectation D channel.source ω η T)) :
    channel.infiniteTimeAdiabaticResponse (freePropagatorGroup system)
      system.hbar expectation ω η
          (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag =
      -(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
          system.hbar expectation D channel.source ω η
          (adiabaticIntegrable_of_bounded_pos system expectation D channel.source ω η hη).integrable := by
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
  rw [neg_mul, ← infiniteTimeAdiabaticTransform_commutator_eq_susceptibility _ _ _ _ _ _ _
    (adiabaticIntegrable_of_bounded_pos system expectation D channel.source ω η hη).integrable]
  apply tendsto_nhds_unique hresponse
  have h := hboundary.sub (htransform.const_mul z)
  rw [zero_sub] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  simp only [max_eq_right hT]
  exact (hfinite T hT).symm

/-- The full stationary response of a bounded displacement derivative, with
the contact in `ofDisplacement`, is minus the adiabatic phase derivative times
the displacement susceptibility at positive switching rate. This takes the
observation time to infinity, not the switching rate or frequency to zero. -/
theorem infiniteTimeAdiabaticResponse_of_displacement
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D B : H →L[ℂ] H) (ω η : ℝ) (hη : 0 < η) :
    (ofDisplacement system.hbar system.hamiltonian.1 D B 1).infiniteTimeAdiabaticResponse
      (freePropagatorGroup system) system.hbar expectation ω η
        (adiabaticIntegrable_of_bounded_pos system expectation _ _ ω η hη).lag =
      -(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility (freePropagatorGroup system)
          system.hbar expectation D B ω η
          (adiabaticIntegrable_of_bounded_pos system expectation D B ω η hη).integrable :=
  infiniteTimeAdiabaticResponse_eq_of_displacement_boundary
    (ofDisplacement system.hbar system.hamiltonian.1 D B 1) system expectation
      hstationary D ω η hη (fun T hT =>
        finiteTimeAdiabaticResponse_of_displacement system expectation hstationary D B ω η (T := T) hT)

end ResponseChannel

end
end LinearResponse
end QuantumTheory
