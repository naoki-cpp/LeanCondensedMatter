import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.KuboFormula
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Scalar-source Kubo formula for bounded perturbations

This module specializes the general perturbation convention

`H_λ(t) = H₀ + λ V(t)`

to the standard source coupling

`V(t) = -f(t) B`,

where `f : ℝ → ℝ` is a real source and `B` is a bounded coupling observable. The interaction-picture
perturbation is proved to be

`V_I(t) = -f(t) B_I(t)`,

and the sign in the usual Kubo response follows by substitution into the already-proved general
formula, rather than by introducing a second response convention. The measured observable may
vary differentiably with the source amplitude. Its derivative is the channel's explicit contact
variation, including any source value supplied at the observation time.
-/

namespace QuantumTheory
namespace LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

open Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ) [NeZero hbar]

/-- The source-coupled perturbation `V(t) = -f(t) B` (Kubo, JPSJ 12, 570
(1957), Eq. (2.1), with `B` denoting the source operator here). -/
noncomputable def sourceCoupledPerturbation
    (f : ℝ → ℝ) (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (-(f t : ℂ)) • B

/-- In the interaction picture, `-f(t) B` becomes `-f(t) B_I(t)`. -/
@[simp]
theorem timeDependentInteractionPerturbation_sourceCoupledPerturbation
    (f : ℝ → ℝ) (B : H →L[ℂ] H) (t : ℝ) :
    timeDependentInteractionPerturbation U (sourceCoupledPerturbation f B) t =
      (-(f t : ℂ)) • heisenbergEvolution U t B := by
  exact (heisenbergEvolution U t).toAlgEquiv.toLinearEquiv.map_smul
    (-(f t : ℂ)) B

/-- Moving the source minus sign from the interaction family into the Dyson scalar coupling leaves
the interaction-picture propagator unchanged. -/
theorem sourceCoupledInteractionPropagator_eq_positiveSourceDyson
    (f : ℝ → ℝ) (B : H →L[ℂ] H) (lam s t : ℝ)
    (h : Dyson.Admissible
      (fun u => timeDependentInteractionPerturbation U (sourceCoupledPerturbation f B) (s + u))
      (t - s)) :
    timeDependentInteractionPropagatorFrom U hbar (sourceCoupledPerturbation f B) lam s t =
      Dyson.propagator
        (fun s => (f s : ℂ) • heisenbergEvolution U s B)
        (-(timeDependentPhysicalDysonCoupling hbar lam)) s t := by
  unfold timeDependentInteractionPropagatorFrom Dyson.propagator
  rw [← Dyson.evolution_neg_neg _ _ _ h]
  congr 1
  funext u
  rw [timeDependentInteractionPerturbation_sourceCoupledPerturbation, neg_smul, neg_neg]

private theorem intervalIntegrable_sourceCoupled_commutator
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (f : ℝ → ℝ) (B A : H →L[ℂ] H) {t : ℝ}
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U
      (sourceCoupledPerturbation f B)) MeasureTheory.volume 0 t) :
    IntervalIntegrable (fun s => expectation ⁅heisenbergEvolution U t A,
      timeDependentInteractionPerturbation U (sourceCoupledPerturbation f B) s⁆)
      MeasureTheory.volume 0 t := by
  let L := expectation.comp
    (ContinuousLinearMap.commutator ℂ (H →L[ℂ] H) (heisenbergEvolution U t A))
  exact ⟨L.integrableOn_comp hInt.1, L.integrableOn_comp hInt.2⟩

private theorem sourceCoupled_response_eqOn
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (f : ℝ → ℝ) (B A : H →L[ℂ] H) {t : ℝ}
    (ht : 0 ≤ t) :
    EqOn (fun s => (-(Complex.I / (hbar : ℂ))) •
      expectation ⁅heisenbergEvolution U t A,
        timeDependentInteractionPerturbation U (sourceCoupledPerturbation f B) s⁆)
      (fun s => (f s : ℂ) * retardedSusceptibility U hbar expectation A B t s) (uIcc 0 t) := by
    intro s hst
    rw [uIcc_of_le ht] at hst
    simp only [timeDependentInteractionPerturbation_sourceCoupledPerturbation,
      lie_smul, map_smul, smul_eq_mul, retardedSusceptibility, ite_eq_left hst.2, commutatorSusceptibility]
    ring

/-- The source substitution gives the causal susceptibility integral with the positive
`i/ℏ` convention, for a nonnegative observation time. -/
theorem sourceCoupled_responseIntegral_eq_retardedSusceptibility
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (f : ℝ → ℝ) (B A : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U
      (sourceCoupledPerturbation f B)) MeasureTheory.volume 0 t) :
    ((-(Complex.I / (hbar : ℂ))) •
      ∫ s in (0 : ℝ)..t,
        expectation
          ⁅heisenbergEvolution U t A,
            timeDependentInteractionPerturbation U
              (sourceCoupledPerturbation f B) s⁆) =
      ∫ s in (0 : ℝ)..t,
        (f s : ℂ) * retardedSusceptibility U hbar expectation A B t s := by
  have hc := intervalIntegrable_sourceCoupled_commutator U expectation f B A hInt
  have hs := hc.smul (-(Complex.I / (hbar : ℂ)))
  have heq := sourceCoupled_response_eqOn U hbar expectation f B A ht
  have hr := (intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).mp hs
  rw [← intervalIntegral.integral_smul]
  exact intervalIntegral.integral_congr heq

/-- The full causal response of a channel is the derivative of the actual source-dependent
expectation. The observable need only be differentiable at zero source amplitude; its value and
derivative must agree with the measured operator and explicit variation of the channel.
The profile is not multiplied into the observable derivative a second time:
for a probe `λ f(t)`, the explicit term already includes `f(t)`; compare
Shimizu–Yuge, arXiv:1101.1585, Eqs. (16)–(18). -/
theorem ResponseChannel.hasDerivAt_sourceCoupledExpectation_zero_of_bound_retarded
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
    [NeZero hbar]
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (f : ℝ → ℝ) (hB : IsSelfAdjoint channel.source)
    {A : ℝ → H →L[ℂ] H} (hA₀ : A 0 = channel.measured)
    (hA : HasDerivAt A channel.observableVariation 0)
    {β M t : ℝ}
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f channel.source) s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β)
    (hInt : IntervalIntegrable
      (timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f channel.source)) MeasureTheory.volume 0 t) :
    have hr : IntervalIntegrable (fun s => (f s : ℂ) *
        channel.retardedKernel U hbar expectation t s) MeasureTheory.volume 0 t := by
      have hc := intervalIntegrable_sourceCoupled_commutator U expectation f channel.source channel.measured hInt
      have heq := sourceCoupled_response_eqOn U hbar expectation f channel.source channel.measured ht.1
      exact (intervalIntegrable_congr (heq.mono uIoc_subset_uIcc)).mp
        (hc.smul (-(Complex.I / (hbar : ℂ))))
    HasDerivAt
      (fun lam : ℝ => timeDependentPerturbedExpectationFunctional U hbar expectation
        (sourceCoupledPerturbation f channel.source) lam t (A lam))
      (channel.causalResponse U hbar expectation f t hr) 0 := by
  intro hr
  have hret : IntervalIntegrable (fun s => (f s : ℂ) *
      retardedSusceptibility U hbar expectation channel.measured channel.source t s)
      MeasureTheory.volume 0 t := hr
  have hc₀ := intervalIntegrable_sourceCoupled_commutator U expectation f channel.source (A 0) hInt
  have h := hasDerivAt_timeDependentPerturbedExpectationFunctional_apply_zero_of_bound_kubo
    U hbar expectation (V := sourceCoupledPerturbation f channel.source)
    (Filter.Eventually.of_forall fun s _ => by
      simp [isSelfAdjoint_iff, sourceCoupledPerturbation, hB.star_eq])
    hA hV ht hInt
  rw [hA₀, sourceCoupled_responseIntegral_eq_retardedSusceptibility
    U hbar expectation f channel.source channel.measured ht.1 hInt] at h
  simpa only [ResponseChannel.causalResponse, ResponseChannel.retardedKernel,
    ResponseChannel.contactExpectation] using h

end
end LinearResponse
end QuantumTheory
