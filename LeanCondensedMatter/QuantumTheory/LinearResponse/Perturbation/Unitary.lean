import Mathlib.Algebra.Star.Unitary
import LeanCondensedMatter.Math.Analysis.Dyson.EvolutionProperties
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.KuboFormula

set_option linter.style.header false

/-!
# Unitarity of Hermitian time-dependent Dyson evolution

For real coupling and Hermitian perturbations on `[0,t]`, norm continuity of the interaction
picture on that interval suffices. The generic Volterra proof controls both products, since an isometry
need not be onto. Unitality then allows pullback of a normalized expectation.
-/

namespace QuantumTheory
namespace LinearResponse

open Set

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

variable {V : ℝ → (H →L[ℂ] H)} {t : ℝ}

/-- The physical interaction-picture Dyson propagator is unitary. -/
theorem timeDependentInteractionPropagator_mem_unitary_of_isSelfAdjoint {s : ℝ}
    (hVself : ∀ u ∈ Icc s t, IsSelfAdjoint (V u)) (lam : ℝ)
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc s t))
    (ht : s ≤ t) :
    timeDependentInteractionPropagator U hbar V lam s t ∈ unitary (H →L[ℂ] H) := by
  have hshift : Continuous (fun u : ℝ => s + u) := continuous_const.add continuous_id
  have hm : MapsTo (fun u => s + u) (Icc 0 (t - s)) (Icc s t) :=
    fun u hu => ⟨le_add_of_nonneg_right hu.1, le_sub_iff_add_le'.mp hu.2⟩
  unfold timeDependentInteractionPropagator Dyson.propagator
  refine Dyson.evolution_mem_unitary_of_isSelfAdjoint ?_ _ ?_
    ContinuousLinearMap.norm_id_le
    (hVcont.comp hshift.continuousOn hm)
    (right_mem_Icc.mpr (sub_nonneg.mpr ht))
  · intro u hu
    exact (hVself (s + u) (hm hu)).map (heisenbergEvolution U (s + u))
  · unfold timeDependentPhysicalDysonCoupling
    rw [Complex.star_def]
    simp
    ring_nf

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

/-- Pullback by the perturbed observable map preserves normalization. -/
theorem timeDependentPerturbedExpectationFunctional_one
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ) (hω : expectation 1 = 1)
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc 0 t))
    (ht : 0 ≤ t) :
    timeDependentPerturbedExpectationFunctional U hbar expectation V lam t 1 = 1 := by
  change expectation (timeDependentPerturbedObservableMap U hbar V lam t 1) = 1
  rw [timeDependentPerturbedObservableMap_one_of_isSelfAdjoint U hbar hVself lam hVcont ht, hω]

end
end LinearResponse
end QuantumTheory
