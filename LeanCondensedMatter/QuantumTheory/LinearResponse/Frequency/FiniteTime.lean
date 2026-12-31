import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.AdiabaticSwitching
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.LimitOrder
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Symmetry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import LeanCondensedMatter.QuantumTheory.Dynamics.EquationsOfMotion
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RepresentationTheory.Intertwining

set_option linter.style.header false

/-!
# Finite-time scalar adiabatic response

This module owns the representation-independent finite-observation-time transform used by the
frequency-domain response stack. For a scalar causal kernel `K` and the canonical adiabatic phase

```text
exp ((i ω - η) τ),
```

the finite-time transform is

```text
∫₀ᵀ dτ exp ((i ω - η) τ) K(τ).
```

The module also applies the same finite-time phase directly to a neutral `ResponseChannel`, keeping
its retarded measured/source kernel and explicit observable-variation contact expectation together.
It names convergence in the observation-time variable `T → +∞` and remains independent of particle
statistics, Fock-space realizations, current operators, lattice geometry, and conductivity
normalization. Microscopic symmetry extends to the integrated response by finite-sum interchange
under explicit interval-integrability hypotheses, including the contact term. Zero-switching and static-limit orderings are owned by `Frequency.LimitOrder`.
-/

namespace QuantumTheory
namespace LinearResponse

noncomputable section

/-- Multiplication by the continuous phase preserves interval integrability on any finite window. -/
theorem intervalIntegrable_adiabaticFrequencyPhase_mul
    {kernel : ℝ → ℂ} (ω η : ℝ) {T : ℝ}
    (h : IntervalIntegrable kernel MeasureTheory.volume 0 T) :
    IntervalIntegrable (fun t => adiabaticFrequencyPhase ω η t * kernel t)
      MeasureTheory.volume 0 T := by
  have hp : Continuous (adiabaticFrequencyPhase ω η) := by unfold adiabaticFrequencyPhase; fun_prop
  exact h.continuousOn_mul hp.continuousOn

/-- Finite-observation-time adiabatic transform of a scalar causal kernel. No limit is taken. -/
noncomputable def finiteTimeAdiabaticTransform
    (kernel : ℝ → ℂ) (ω η T : ℝ)
    (_hInt : IntervalIntegrable (fun τ => adiabaticFrequencyPhase ω η τ * kernel τ)
      MeasureTheory.volume 0 T) : ℂ :=
  ∫ τ in (0 : ℝ)..T, adiabaticFrequencyPhase ω η τ * kernel τ

@[simp]
theorem finiteTimeAdiabaticTransform_zero_time
    (kernel : ℝ → ℂ) (ω η : ℝ) :
    finiteTimeAdiabaticTransform kernel ω η 0 (by simp) = 0 := by
  simp [finiteTimeAdiabaticTransform]

/-- Integration by parts needs only a derivative within the observation window and
its interval integrability. The equal-time term cancels the lower endpoint, not
the upper boundary. No observation-time limit is taken. -/
theorem finiteTimeAdiabaticTransform_derivative_add_initial
    (K K' : ℝ → ℂ) (ω η T : ℝ)
    (hK : ∀ t ∈ Set.uIcc 0 T, HasDerivWithinAt K (K' t) (Set.uIcc 0 T) t)
    (hK' : IntervalIntegrable K' MeasureTheory.volume 0 T) :
    finiteTimeAdiabaticTransform K' ω η T
        (intervalIntegrable_adiabaticFrequencyPhase_mul ω η hK') + K 0 =
      adiabaticFrequencyPhase ω η T * K T -
        (Complex.I * (ω : ℂ) - (η : ℂ)) *
          finiteTimeAdiabaticTransform K ω η T
            (intervalIntegrable_adiabaticFrequencyPhase_mul ω η
              (ContinuousOn.intervalIntegrable (fun t ht => (hK t ht).continuousWithinAt))) := by
  let z := Complex.I * (ω : ℂ) - (η : ℂ)
  let P := adiabaticFrequencyPhase ω η
  have hP (t : ℝ) : HasDerivAt P (z * P t) t := by
    rw [mul_comm z (P t)]
    simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using!
      ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).cexp
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hc : ContinuousOn K (Set.uIcc 0 T) := fun t ht => (hK t ht).continuousWithinAt
  have hi := hK'.continuousOn_mul hPc.continuousOn
  have hj := (hPc.continuousOn.mul hc).intervalIntegrable (μ := MeasureTheory.volume)
  have hprod := ((continuousOn_const (c := z)).mul hPc.continuousOn |>.mul hc).intervalIntegrable
    (μ := MeasureTheory.volume)
  have hscaled := hj.const_mul z
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun t _ => (hP t).hasDerivWithinAt) hK
    ((continuous_const.mul hPc).intervalIntegrable 0 T) hK'
  rw [← eq_sub_iff_add_eq, sub_right_comm]
  simpa only [finiteTimeAdiabaticTransform, P, adiabaticFrequencyPhase_zero_time, one_mul,
    mul_assoc, intervalIntegral.integral_const_mul] using hparts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The lag susceptibility of a displacement differentiates to the lag
susceptibility of its Hamiltonian time derivative. This uses bounded free
dynamics, not a stationarity or spectral-basis hypothesis. -/
theorem hasDerivAt_commutatorSusceptibility_lag
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (D B : H →L[ℂ] H) (t : ℝ) :
    HasDerivAt
      (fun s => commutatorSusceptibility (freePropagatorGroup system)
        system.hbar expectation D B s 0)
      (commutatorSusceptibility (freePropagatorGroup system) system.hbar expectation
        ((Complex.I / (system.hbar : ℂ)) • ⁅system.hamiltonian.1, D⁆) B t 0) t := by
  have h := heisenbergEquation_initial system D t
  have hcomm := (h.mul_const B).sub (h.const_mul B)
  have hexpect :=
    (expectation.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hcomm
  simp only [commutatorSusceptibility, heisenbergEvolution_zero,
    LieRing.of_associative_ring_bracket]
  exact hexpect.const_mul (Complex.I / (system.hbar : ℂ))

/-- On a nonnegative observation interval the causal kernel of a bounded free
system is continuous, hence its phase-weighted integral exists. -/
theorem intervalIntegrable_finiteTimeRetardedIntegrand
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (A B : H →L[ℂ] H) (ω η T : ℝ) (hT : 0 ≤ T) :
    IntervalIntegrable (fun s : ℝ => adiabaticFrequencyPhase ω η (T - s) *
      retardedSusceptibility (freePropagatorGroup system) system.hbar expectation A B T s)
      MeasureTheory.volume 0 T := by
  let U := freePropagatorGroup system
  have hcomm : Continuous (fun s : ℝ => commutatorSusceptibility U system.hbar expectation A B T s) :=
    continuous_commutatorSusceptibility U system.hbar expectation A B
      continuous_const (continuous_heisenbergEvolution system B)
  have hp : Continuous (fun s : ℝ => adiabaticFrequencyPhase ω η (T - s)) := by
    unfold adiabaticFrequencyPhase
    fun_prop
  apply ContinuousOn.intervalIntegrable
  refine (hp.mul hcomm).continuousOn.congr ?_
  intro s hs
  rw [Set.uIcc_of_le hT] at hs
  exact congrArg (adiabaticFrequencyPhase ω η (T - s) * ·)
    (retardedSusceptibility_eq_commutatorSusceptibility_of_le U system.hbar expectation A B hs.2)

/-- A bounded free system has a continuous commutator lag kernel in both time directions. -/
theorem intervalIntegrable_finiteTimeCommutatorIntegrand
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (A B : H →L[ℂ] H) (ω η T : ℝ) :
    IntervalIntegrable (fun t => adiabaticFrequencyPhase ω η t *
      commutatorSusceptibility (freePropagatorGroup system) system.hbar expectation A B t 0)
      MeasureTheory.volume 0 T :=
  intervalIntegrable_adiabaticFrequencyPhase_mul ω η
    ((continuous_commutatorSusceptibility _ _ _ _ _
      (continuous_heisenbergEvolution system A) continuous_const).intervalIntegrable 0 T)

/-- On a reversed interval the retarded kernel vanishes away from the endpoint. -/
theorem intervalIntegrable_finiteTimeRetardedIntegrand_of_nonpos
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (A B : H →L[ℂ] H) (ω η : ℝ) {T : ℝ} (hT : T ≤ 0) :
    IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      retardedSusceptibility U hbar expectation A B T s) MeasureTheory.volume 0 T := by
  refine (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo ?_
  intro s hs
  rw [Set.uIoo_of_ge hT] at hs
  simp [retardedSusceptibility_eq_zero_of_lt _ _ _ _ _ hs.1]

/-- The finite causal integrand is integrable at every real endpoint for bounded free dynamics. -/
theorem intervalIntegrable_finiteTimeRetardedIntegrand_all
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (A B : H →L[ℂ] H) (ω η T : ℝ) :
    IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      retardedSusceptibility (freePropagatorGroup system) system.hbar expectation A B T s)
      MeasureTheory.volume 0 T := by
  rcases le_total 0 T with hT | hT
  · exact intervalIntegrable_finiteTimeRetardedIntegrand system expectation A B ω η T hT
  · exact intervalIntegrable_finiteTimeRetardedIntegrand_of_nonpos _ _ _ _ _ _ _ hT

/-- Under stationarity, integrability of the weighted lag kernel transfers by reflection
to the original causal integrand on the observation interval. -/
theorem intervalIntegrable_retarded_of_stationaryLag
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (hstationary : IsStationary U expectation)
    (A B : H →L[ℂ] H) (ω η : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hInt : IntervalIntegrable (fun t => adiabaticFrequencyPhase ω η t *
      commutatorSusceptibility U hbar expectation A B t 0) MeasureTheory.volume 0 T) :
    IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      retardedSusceptibility U hbar expectation A B T s) MeasureTheory.volume 0 T := by
  have hi := (hInt.comp_sub_left T).symm
  rw [sub_self, sub_zero] at hi
  refine hi.congr ?_
  intro s hs
  rw [Set.uIoc_of_le hT] at hs
  simp only [retardedSusceptibility_eq_commutatorSusceptibility_of_le U hbar expectation A B hs.2,
    commutatorSusceptibility_eq_timeDifference_of_stationary U hbar expectation hstationary A B T s]

namespace ResponseChannel

/-- Finite-observation-time adiabatic response of a neutral response channel.

The source value at the observation time has been factored out, so the retarded kernel carries the
lag phase `exp ((i ω - η) (T - s))` while the explicit observable variation contributes its
contact expectation at `T`. No stationarity or infinite-time limit is assumed. -/
noncomputable def finiteTimeAdiabaticResponse
    (channel : ResponseChannel H)
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (ω η T : ℝ)
    (_hInt : IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      channel.retardedKernel U hbar expectation T s)
      MeasureTheory.volume 0 T) : ℂ :=
  (∫ s in (0 : ℝ)..T,
      adiabaticFrequencyPhase ω η (T - s) *
        channel.retardedKernel U hbar expectation T s) +
    channel.contactExpectation U expectation T

/-- A fixed-observable channel has no contact contribution, so its finite-time adiabatic response is
exactly the retarded measured/source transform. -/
theorem finiteTimeAdiabaticResponse_fixed
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (measured source : H →L[ℂ] H) (ω η T : ℝ)
    (hInt : IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      retardedSusceptibility U hbar expectation measured source T s)
      MeasureTheory.volume 0 T) :
    (fixed measured source).finiteTimeAdiabaticResponse U hbar expectation ω η T hInt =
      ∫ s in (0 : ℝ)..T,
        adiabaticFrequencyPhase ω η (T - s) *
          retardedSusceptibility U hbar
            expectation measured source T s := by
  have hi : IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      (fixed measured source).retardedKernel U hbar expectation T s)
      MeasureTheory.volume 0 T := hInt
  unfold finiteTimeAdiabaticResponse
  rw [fixed_contactExpectation]
  simp [retardedKernel, fixed]

private theorem integral_comp_sub_window {g : ℝ → ℂ} {T : ℝ}
    (hg : IntervalIntegrable g MeasureTheory.volume 0 T)
    (_hcomp : IntervalIntegrable (fun s => g (T - s)) MeasureTheory.volume 0 T) :
    (∫ s in (0 : ℝ)..T, g (T - s)) = ∫ s in (0 : ℝ)..T, g s := by
  have hright : IntervalIntegrable g MeasureTheory.volume 0 (T - 0) := by
    rwa [sub_zero]
  have hreverse : IntervalIntegrable g MeasureTheory.volume (T - T) (T - 0) := by
    rwa [sub_self]
  rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

/-- In a stationary state, a nonnegative observation interval is a lag transform plus the
stationary observable-variation expectation. The source value at observation time is factored out. -/
theorem finiteTimeAdiabaticResponse_eq_stationaryLag
    (channel : ResponseChannel H)
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary U expectation)
    (ω η : ℝ) {T : ℝ} (hT : 0 ≤ T)
    (hInt : IntervalIntegrable (fun τ => adiabaticFrequencyPhase ω η τ *
      commutatorSusceptibility U hbar expectation channel.measured channel.source τ 0)
      MeasureTheory.volume 0 T) :
    channel.finiteTimeAdiabaticResponse U hbar expectation ω η T
      (intervalIntegrable_retarded_of_stationaryLag U hbar expectation hstationary
        channel.measured channel.source ω η hT hInt) =
      finiteTimeAdiabaticTransform
          (fun τ => commutatorSusceptibility U hbar expectation
            channel.measured channel.source τ 0) ω η T hInt +
        expectation channel.observableVariation := by
  have hi : IntervalIntegrable (fun s => adiabaticFrequencyPhase ω η (T - s) *
      channel.retardedKernel U hbar expectation T s) MeasureTheory.volume 0 T :=
    intervalIntegrable_retarded_of_stationaryLag U hbar expectation hstationary
      channel.measured channel.source ω η hT hInt
  have hcomp := (hInt.comp_sub_left T).symm
  rw [sub_self, sub_zero] at hcomp
  unfold finiteTimeAdiabaticResponse
  rw [contactExpectation,
    hstationary T channel.observableVariation]
  apply congrArg (fun z : ℂ => z + expectation channel.observableVariation)
  let g := fun τ => adiabaticFrequencyPhase ω η τ *
    commutatorSusceptibility U hbar expectation channel.measured channel.source τ 0
  have hg : IntervalIntegrable (fun s => g (T - s)) MeasureTheory.volume 0 T := hcomp
  refine Eq.trans (b := ∫ s in (0 : ℝ)..T, g (T - s)) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hT] at hs
    simp only [retardedKernel, retardedSusceptibility_eq_commutatorSusceptibility_of_le
      U hbar expectation channel.measured channel.source hs.2,
      commutatorSusceptibility_eq_timeDifference_of_stationary U hbar expectation
        hstationary channel.measured channel.source T s, g]
  · exact integral_comp_sub_window hInt hg

/-- For a fixed displacement D, the channel measuring its time derivative
has an explicit source variation (i/ℏ)[-B,D]. In a stationary state, its
source-normalized finite-time response is the upper boundary minus the
phase derivative times the displacement transform. The equal-time contact
cancels the lower integration-by-parts boundary exactly. -/
theorem finiteTimeAdiabaticResponse_of_displacement
    (system : BoundedFreeSystem H) (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hstationary : IsStationary (freePropagatorGroup system) expectation)
    (D B : H →L[ℂ] H) (ω η : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let K := fun τ => commutatorSusceptibility (freePropagatorGroup system)
      system.hbar expectation D B τ 0
    (ofDisplacement system.hbar system.hamiltonian.1 D B 1).finiteTimeAdiabaticResponse
      (freePropagatorGroup system) system.hbar expectation ω η T
        (intervalIntegrable_finiteTimeRetardedIntegrand system expectation _ _ ω η T hT) =
      adiabaticFrequencyPhase ω η T * K T -
        (Complex.I * (ω : ℂ) - (η : ℂ)) *
          finiteTimeAdiabaticTransform K ω η T
            (intervalIntegrable_finiteTimeCommutatorIntegrand system expectation D B ω η T) := by
  let U := freePropagatorGroup system
  let channel := ofDisplacement system.hbar system.hamiltonian.1 D B 1
  let K := fun τ => commutatorSusceptibility U system.hbar expectation D B τ 0
  let K' := fun τ => commutatorSusceptibility U system.hbar expectation channel.measured B τ 0
  have hK (t : ℝ) : HasDerivAt K (K' t) t :=
    hasDerivAt_commutatorSusceptibility_lag system expectation D B t
  have hK' : Continuous K' :=
    continuous_commutatorSusceptibility U system.hbar expectation channel.measured B
      (continuous_heisenbergEvolution system channel.measured) continuous_const
  have hcontact : expectation channel.observableVariation = K 0 := by
    have heq := retardedSusceptibility_sameTime_eq_commutatorVariation U system.hbar
      expectation D B 1 0
    simpa only [channel, ofDisplacement, Complex.ofReal_one, one_smul, one_mul,
      ConservationLaw.heisenbergDerivation_apply, ConservationLaw.heisenbergScale,
      heisenbergEvolution_zero, retardedSusceptibility_eq_commutatorSusceptibility_of_le U
        system.hbar expectation D B (le_refl (0 : ℝ))] using heq
  change channel.finiteTimeAdiabaticResponse U system.hbar expectation ω η T
    (intervalIntegrable_finiteTimeRetardedIntegrand system expectation _ _ ω η T hT) = _
  rw [channel.finiteTimeAdiabaticResponse_eq_stationaryLag U system.hbar
    expectation hstationary ω η hT
    (intervalIntegrable_finiteTimeCommutatorIntegrand system expectation _ _ ω η T), hcontact]
  exact finiteTimeAdiabaticTransform_derivative_add_initial K K' ω η T
    (fun t _ => (hK t).hasDerivWithinAt) (hK'.intervalIntegrable 0 T)

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))
variable (Φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))

/-- After explicitly assuming integrability of every weighted retarded
component, the full *finite-time* response (including the contact term)
has the same separate measured/source matrix transformation law as the
two-time Kubo kernel. Neither continuity nor integrability is inferred
from an arbitrary algebraic unitary time-evolution group. -/
theorem finiteTimeAdiabaticResponse_linearMixing
    {I J : Type*} [Fintype I] [Fintype J]
    (measured : I → (H →L[ℂ] H))
    (source : J → (H →L[ℂ] H))
    (variation : I → J → (H →L[ℂ] H))
    (R : I → I → ℂ) (S : J → J → ℂ)
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (hMeasured : ∀ i, Φ (measured i) = ∑ k, R i k • measured k)
    (hSource : ∀ j, Φ (source j) = ∑ l, S j l • source l)
    (hVariation : ∀ i j,
      Φ (variation i j) = ∑ k, ∑ l, (R i k * S j l) • variation k l)
    (ω η T : ℝ)
    (hIntegrable : ∀ k l,
      IntervalIntegrable
        (fun s : ℝ => adiabaticFrequencyPhase ω η (T - s) *
          retardedSusceptibility U hbar expectation (measured k) (source l) T s)
        MeasureTheory.volume 0 T)
    (i : I) (j : J) :
    (∑ k, ∑ l, (R i k * S j l) *
      (({ measured := measured k, source := source l,
          observableVariation := variation k l } : ResponseChannel H).finiteTimeAdiabaticResponse
        U hbar expectation ω η T (hIntegrable k l))) =
      (({ measured := measured i, source := source j,
          observableVariation := variation i j } : ResponseChannel H).finiteTimeAdiabaticResponse
        U hbar expectation ω η T (hIntegrable i j)) := by
  have hcomponent (k : I) (l : J) := (hIntegrable k l).const_mul (R i k * S j l)
  have htotal : IntervalIntegrable (fun s => ∑ p : I × J, R i p.1 * S j p.2 *
      (adiabaticFrequencyPhase ω η (T - s) *
        retardedSusceptibility U hbar expectation (measured p.1) (source p.2) T s))
      MeasureTheory.volume 0 T := by
    refine (IntervalIntegrable.sum Finset.univ (fun (p : I × J) _ => hcomponent p.1 p.2)).congr ?_
    intro s _
    simp only [Finset.sum_apply]
  have hdouble : IntervalIntegrable (fun s => ∑ k, ∑ l, R i k * S j l *
      (adiabaticFrequencyPhase ω η (T - s) *
        retardedSusceptibility U hbar expectation (measured k) (source l) T s))
      MeasureTheory.volume 0 T := by
    refine htotal.congr ?_
    intro s _
    simp only [Fintype.sum_prod_type]
  simp only [finiteTimeAdiabaticResponse, retardedKernel, contactExpectation, mul_add,
    Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ (expectation_heisenbergEvolution_linearMixing U Φ
    variation R S hU expectation hω hVariation i j T)
  have hsum := intervalIntegral.integral_finsetSum (s := Finset.univ)
    (fun (p : I × J) _ => (hIntegrable p.1 p.2).const_mul (R i p.1 * S j p.2))
  simp only [Fintype.sum_prod_type, intervalIntegral.integral_const_mul] at hsum
  rw [← hsum]
  apply intervalIntegral.integral_congr
  intro s _
  simpa only [Finset.mul_sum, mul_left_comm (adiabaticFrequencyPhase ω η (T - s))] using
    congrArg (adiabaticFrequencyPhase ω η (T - s) * ·)
      (retardedSusceptibility_linearMixing U Φ measured source R S hU hbar expectation hω
        hMeasured hSource i j T s)

/-- The complete finite-time Kubo response is an intertwiner between independent
input-field and output-coordinate representations, with no restriction to
orthogonal or identical representations.

For each group element the supplied microscopic symmetry must transform the
measured family with the rows of the output matrix and the source family with
the rows of the *inverse transpose* input matrix. The latter is the dual action
required by the source-field pairing, not an identification of the source
operator representation with the input-field representation. The explicit
contact operators transform with the corresponding two factors. The microscopic
symmetries are supplied pointwise (for instance by inverse conjugation of a
unitary group action); no claim of a group action on observables is inferred
from these pointwise hypotheses.

The existing integrated response covariance gives `R X S = X`, where
`S` is the matrix of the inverse input action. The representation law then
gives `R X = X P`. The resulting map is Mathlib's intertwining map, not a
new response or representation structure. -/
theorem finiteTimeAdiabaticResponse_exists_intertwiningMap
    {G I J : Type*} [Group G] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (ρin : Representation ℂ G (J → ℂ))
    (ρout : Representation ℂ G (I → ℂ))
    (symmetry : G → ((H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)))
    (measured : I → (H →L[ℂ] H))
    (source : J → (H →L[ℂ] H))
    (variation : I → J → (H →L[ℂ] H))
    (hU : ∀ g t, symmetry g (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (hbar : ℝ) [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ g A, expectation (symmetry g A) = expectation A)
    (hMeasured : ∀ g i, symmetry g (measured i) =
      ∑ k, LinearMap.toMatrix' (ρout g) i k • measured k)
    (hSource : ∀ g j, symmetry g (source j) =
      ∑ l, LinearMap.toMatrix' (ρin g⁻¹) l j • source l)
    (hVariation : ∀ g i j, symmetry g (variation i j) =
      ∑ k, ∑ l, (LinearMap.toMatrix' (ρout g) i k *
        LinearMap.toMatrix' (ρin g⁻¹) l j) • variation k l)
    (ω η T : ℝ)
    (hIntegrable : ∀ k l,
      IntervalIntegrable
        (fun s : ℝ => adiabaticFrequencyPhase ω η (T - s) *
          retardedSusceptibility U hbar expectation (measured k) (source l) T s)
        MeasureTheory.volume 0 T) :
    ∃ F : Representation.IntertwiningMap ρin ρout,
      F.toLinearMap = Matrix.toLin' (fun i j =>
        ({ measured := measured i, source := source j,
           observableVariation := variation i j } : ResponseChannel H).finiteTimeAdiabaticResponse
          U hbar expectation ω η T (hIntegrable i j)) := by
  let X : Matrix I J ℂ := fun i j =>
    ({ measured := measured i, source := source j,
       observableVariation := variation i j } : ResponseChannel H).finiteTimeAdiabaticResponse
      U hbar expectation ω η T (hIntegrable i j)
  change ∃ F : Representation.IntertwiningMap ρin ρout, F.toLinearMap = Matrix.toLin' X
  refine ⟨⟨Matrix.toLin' X, ?_⟩, rfl⟩
  intro g
  let R := LinearMap.toMatrix' (ρout g)
  let P := LinearMap.toMatrix' (ρin g)
  let S := LinearMap.toMatrix' (ρin g⁻¹)
  have hCov : R * X * S = X := by
    rw [Matrix.mul_assoc]
    ext i j
    have h := finiteTimeAdiabaticResponse_linearMixing U (symmetry g)
      measured source variation R (fun j l => S l j) (hU g) hbar expectation
      (hω g) (hMeasured g) (hSource g) (hVariation g) ω η T hIntegrable i j
    change (∑ k, ∑ l, (R i k * S l j) * X k l) = X i j at h
    simpa only [Matrix.mul_apply, Finset.mul_sum, mul_assoc, mul_comm (X _ _) (_ : ℂ)] using h
  have hInv : S * P = 1 := by
    dsimp only [S, P]
    rw [← LinearMap.toMatrix'_mul, ← ρin.map_mul, inv_mul_cancel, ρin.map_one,
      LinearMap.toMatrix'_one]
  apply LinearMap.toMatrix'.injective
  simp only [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin']
  calc
    X * P = R * X * S * P := congrArg (· * P) hCov.symm
    _ = R * X := by rw [Matrix.mul_assoc (R * X), hInv, Matrix.mul_one]

end ResponseChannel

end
end LinearResponse
end QuantumTheory
