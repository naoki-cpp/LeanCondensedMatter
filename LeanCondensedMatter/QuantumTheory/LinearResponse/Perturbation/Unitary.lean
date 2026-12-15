import Mathlib.Algebra.Star.Unitary
import LeanCondensedMatter.Math.Analysis.Dyson.EvolutionProperties
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.KuboFormula

set_option linter.style.header false

/-!
# Unitarity of Hermitian time-dependent Dyson evolution

For real coupling and Hermitian perturbations on `[0,t]`, norm continuity of the interaction
picture on that interval suffices. Dyson evolution is unchanged by extending the interaction
outside the interval. The generic Volterra proof controls both products, since an isometry
need not be onto. Unitality then allows pullback of a normalized expectation.
-/

namespace QuantumTheory
namespace LinearResponse

open Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The physical Dyson scalar for a real coupling is skew-adjoint. -/
theorem star_timeDependentPhysicalDysonCoupling_eq_neg (lam : ℝ) :
    star (timeDependentPhysicalDysonCoupling hbar lam) =
      -timeDependentPhysicalDysonCoupling hbar lam := by
  unfold timeDependentPhysicalDysonCoupling
  rw [Complex.star_def]
  simp
  ring_nf

variable {V : ℝ → (H →L[ℂ] H)} {t : ℝ}

/-- The physical interaction-picture Dyson propagator is unitary. -/
theorem timeDependentInteractionPropagator_mem_unitary_of_isSelfAdjoint
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc 0 t))
    (ht : 0 ≤ t) :
    timeDependentInteractionPropagator U hbar V lam t ∈ unitary (H →L[ℂ] H) := by
  obtain ⟨W, M, hW, hM⟩ := Dyson.exists_continuousBoundedInteraction_extension ht hVcont
    ContinuousLinearMap.norm_id_le
  unfold timeDependentInteractionPropagator
  rw [Dyson.evolution_congr hW _ (right_mem_Icc.mpr ht)]
  refine Dyson.evolution_mem_unitary_of_isSelfAdjoint ?_ _
    (star_timeDependentPhysicalDysonCoupling_eq_neg hbar lam) hM (right_mem_Icc.mpr ht)
  intro s hs
  rw [← hW hs]
  exact (hVself s hs).map (heisenbergEvolution U s)

/-- For a perturbation Hermitian on `[0,t]`, the finite-coupling observable map preserves the
identity. This is the exact hypothesis needed to pull back a normalized expectation. -/
theorem timeDependentPerturbedObservableMap_one_of_isSelfAdjoint
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc 0 t))
    (ht : 0 ≤ t) :
    timeDependentPerturbedObservableMap U hbar V lam t 1 = 1 := by
  rw [timeDependentPerturbedObservableMap_apply]
  simp only [timeDependentPerturbedObservable, ContinuousLinearMap.adjointConjugate,
    map_one, mul_one, star_star]
  exact Unitary.star_mul_self_of_mem (timeDependentInteractionPropagator_mem_unitary_of_isSelfAdjoint
    U hbar hVself lam hVcont ht)

/-- The finite-coupling perturbed expectation is the pullback of the ordinary expectation along the
unital perturbed-observable map. -/
noncomputable def timeDependentPerturbedNormalizedFunctional
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc 0 t))
    (ht : 0 ≤ t) : NormalizedFunctional (H →L[ℂ] H) :=
  expectation.pullback (timeDependentPerturbedObservableMap U hbar V lam t)
    (timeDependentPerturbedObservableMap_one_of_isSelfAdjoint
      U hbar hVself lam hVcont ht)

@[simp]
theorem timeDependentPerturbedNormalizedFunctional_apply
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc 0 t))
    (ht : 0 ≤ t) (A : H →L[ℂ] H) :
    timeDependentPerturbedNormalizedFunctional U hbar expectation hVself lam
        hVcont ht A =
      expectation (timeDependentPerturbedObservable U hbar V A lam t) := by
  simp [timeDependentPerturbedNormalizedFunctional,
    timeDependentPerturbedObservableMap_apply]

end
end LinearResponse
end QuantumTheory
