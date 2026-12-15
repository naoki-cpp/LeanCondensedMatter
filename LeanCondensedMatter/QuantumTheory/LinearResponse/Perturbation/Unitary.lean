import Mathlib.Algebra.Star.Unitary
import LeanCondensedMatter.Math.Analysis.Dyson.EvolutionProperties
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.KuboFormula

set_option linter.style.header false

/-!
# Unitarity of Hermitian time-dependent Dyson evolution

For the physical coupling in

`H_λ(t) = H₀ + λ V(t)`, `λ ∈ ℝ`,

the Dyson scalar is `c = λ i / ℏ`, hence `c† = -c`. Hermiticity of `V` on `[0,t]` transfers to
the interaction picture on the same interval; no Hermiticity outside it is required. The Volterra equation gives

`U'(t) = -c V_I(t) U(t)`.

The left product has zero derivative,

`(U(t)† U(t))' = 0`,

while the right-product defect `Q(t) = U(t) U(t)† - 1` satisfies the homogeneous commutator
ordinary differential equation

`Q'(t) = c (Q(t) V_I(t) - V_I(t) Q(t))`.

Both defects vanish initially. The existing vector-valued Grönwall theorem therefore proves the
two unitary identities on every compact nonnegative interval where the continuity and boundedness
hypotheses hold. The left identity also proves that the finite-coupling observable map is unital, so
the ordinary expectation can be pulled back through the canonical `NormalizedFunctional` API.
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

/-- The physical interaction-picture Dyson propagator is unitary. -/
theorem timeDependentInteractionPropagator_mem_unitary_of_isSelfAdjoint
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : Continuous (timeDependentInteractionPerturbation U V))
    (hVbound : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) :
    timeDependentInteractionPropagator U hbar V lam t ∈ unitary (H →L[ℂ] H) := by
  apply Dyson.evolution_mem_unitary_of_isSelfAdjoint
    (V := timeDependentInteractionPerturbation U V)
    (lam := timeDependentPhysicalDysonCoupling hbar lam)
    (β := t) (M := M) (t := t)
  · exact fun s hs => (hVself s hs).map (heisenbergEvolution U s)
  · exact star_timeDependentPhysicalDysonCoupling_eq_neg hbar lam
  · exact
      { norm_one_le := by
          change ‖ContinuousLinearMap.id ℂ H‖ ≤ 1
          exact ContinuousLinearMap.norm_id_le
        bound_nonneg := (norm_nonneg _).trans (hVbound t ht)
        interaction_norm_le := fun s hs => hVbound s ⟨hs.1, hs.2.trans ht.2⟩
        interaction_continuous := hVcont }
  · exact ⟨ht.1, le_rfl⟩

/-- For a perturbation Hermitian on `[0,t]`, the finite-coupling observable map preserves the
identity. This is the exact hypothesis needed to pull back a normalized expectation. -/
theorem timeDependentPerturbedObservableMap_one_of_isSelfAdjoint
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : Continuous (timeDependentInteractionPerturbation U V))
    (hVbound : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) :
    timeDependentPerturbedObservableMap U hbar V lam t 1 = 1 := by
  rw [timeDependentPerturbedObservableMap_apply]
  simp only [timeDependentPerturbedObservable, ContinuousLinearMap.adjointConjugate,
    map_one, mul_one, star_star]
  exact Unitary.star_mul_self_of_mem (timeDependentInteractionPropagator_mem_unitary_of_isSelfAdjoint
    U hbar hVself lam hVcont hVbound ht)

/-- The finite-coupling perturbed expectation is the pullback of the ordinary expectation along the
unital perturbed-observable map. -/
noncomputable def timeDependentPerturbedNormalizedFunctional
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : Continuous (timeDependentInteractionPerturbation U V))
    (hVbound : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) : NormalizedFunctional (H →L[ℂ] H) :=
  expectation.pullback (timeDependentPerturbedObservableMap U hbar V lam t)
    (timeDependentPerturbedObservableMap_one_of_isSelfAdjoint
      U hbar hVself lam hVcont hVbound ht)

@[simp]
theorem timeDependentPerturbedNormalizedFunctional_apply
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hVself : ∀ s ∈ Icc (0 : ℝ) t, IsSelfAdjoint (V s)) (lam : ℝ)
    (hVcont : Continuous (timeDependentInteractionPerturbation U V))
    (hVbound : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) (A : H →L[ℂ] H) :
    timeDependentPerturbedNormalizedFunctional U hbar expectation hVself lam
        hVcont hVbound ht A =
      expectation (timeDependentPerturbedObservable U hbar V A lam t) := by
  simp [timeDependentPerturbedNormalizedFunctional,
    timeDependentPerturbedObservableMap_apply]

end
end LinearResponse
end QuantumTheory
