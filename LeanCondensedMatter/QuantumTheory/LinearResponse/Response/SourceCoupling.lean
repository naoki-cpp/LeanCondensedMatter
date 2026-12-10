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

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The source-coupled perturbation `V(t) = -f(t) B`. -/
noncomputable def sourceCoupledPerturbation
    (f : ℝ → ℝ) (B : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  (-(f t : ℂ)) • B

/-- A real scalar source preserves self-adjointness of the coupling observable pointwise. -/
theorem isSelfAdjoint_sourceCoupledPerturbation
    (f : ℝ → ℝ) {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (t : ℝ) :
    IsSelfAdjoint (sourceCoupledPerturbation f B t) := by
  rw [isSelfAdjoint_iff]
  simp [sourceCoupledPerturbation, hB.star_eq]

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
    (f : ℝ → ℝ) (B : H →L[ℂ] H) (lam t : ℝ) :
    timeDependentInteractionPropagator U hbar (sourceCoupledPerturbation f B) lam t =
      Dyson.evolution
        (fun s => (f s : ℂ) • heisenbergEvolution U s B)
        (-(timeDependentPhysicalDysonCoupling hbar lam)) t := by
  let W : ℝ → (H →L[ℂ] H) :=
    fun s => (f s : ℂ) • heisenbergEvolution U s B
  have hinteraction :
      timeDependentInteractionPerturbation U (sourceCoupledPerturbation f B) =
        fun s => -W s := by
    funext s
    rw [timeDependentInteractionPerturbation_sourceCoupledPerturbation]
    simp [W]
  unfold timeDependentInteractionPropagator
  rw [hinteraction]
  simpa [W] using
    (Dyson.evolution_neg_neg W (-(timeDependentPhysicalDysonCoupling hbar lam)) t)

/-- The source substitution gives the causal susceptibility integral with the positive
`i/ℏ` convention, for a nonnegative observation time. -/
theorem sourceCoupled_responseIntegral_eq_retardedSusceptibility
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (f : ℝ → ℝ) (B A : H →L[ℂ] H) {t : ℝ} (ht : 0 ≤ t) :
    ((-(Complex.I / (hbar : ℂ))) •
      ∫ s in (0 : ℝ)..t,
        expectation
          ⁅heisenbergEvolution U t A,
            timeDependentInteractionPerturbation U
              (sourceCoupledPerturbation f B) s⁆) =
      ∫ s in (0 : ℝ)..t,
        (f s : ℂ) * retardedSusceptibility U hbar expectation A B t s := by
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro s hs
  have hs' : s ∈ Icc (0 : ℝ) t := by
    simpa [uIcc_of_le ht] using hs
  dsimp only
  rw [timeDependentInteractionPerturbation_sourceCoupledPerturbation, lie_smul]
  change (-(Complex.I / (hbar : ℂ))) *
    expectation.toContinuousLinearMap
      ((-(f s : ℂ)) • ⁅heisenbergEvolution U t A, heisenbergEvolution U s B⁆) = _
  simp [retardedSusceptibility, hs'.2, commutatorSusceptibility, smul_eq_mul] <;> ring

/-- The full causal response of a channel is the derivative of the actual source-dependent
expectation. The observable need only be differentiable at zero source amplitude; its value and
derivative must agree with the measured operator and explicit variation of the channel.
The profile is not multiplied into the observable derivative a second time. -/
theorem ResponseChannel.hasDerivAt_sourceCoupledExpectation_zero_of_bound_retarded
    (channel : ResponseChannel H) (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (f : ℝ → ℝ) (hB : IsSelfAdjoint channel.source)
    {A : ℝ → H →L[ℂ] H} (hA₀ : A 0 = channel.measured)
    (hA : HasDerivAt A channel.observableVariation 0)
    {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f channel.source) s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β)
    (hInt : IntervalIntegrable
      (timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f channel.source)) MeasureTheory.volume 0 t) :
    HasDerivAt
      (fun lam : ℝ => timeDependentPerturbedExpectationFunctional U hbar expectation
        (sourceCoupledPerturbation f channel.source) lam t (A lam))
      (channel.causalResponse U hbar expectation f t) 0 := by
  have h := hasDerivAt_timeDependentPerturbedExpectationFunctional_apply_zero_of_bound_kubo
    U hbar expectation (fun s => isSelfAdjoint_sourceCoupledPerturbation f hB s)
    hA hM hV ht hInt
  rw [hA₀, sourceCoupled_responseIntegral_eq_retardedSusceptibility
    U hbar expectation f channel.source channel.measured ht.1] at h
  simpa only [ResponseChannel.causalResponse, ResponseChannel.retardedKernel,
    ResponseChannel.contactExpectation] using h

end
end LinearResponse
end QuantumTheory
