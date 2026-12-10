import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.KuboFormula
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility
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
formula, rather than by introducing a second response convention.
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

/-- Substituting `V(t) = -f(t) B` into the general response integral produces the conventional
positive `i/ℏ` prefactor. -/
theorem sourceCoupled_responseIntegral_eq
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (f : ℝ → ℝ) (B A : H →L[ℂ] H) (t : ℝ) :
    ((-(Complex.I / (hbar : ℂ))) •
      ∫ s in (0 : ℝ)..t,
        expectation
          ⁅heisenbergEvolution U t A,
            timeDependentInteractionPerturbation U
              (sourceCoupledPerturbation f B) s⁆) =
      ((Complex.I / (hbar : ℂ)) •
        ∫ s in (0 : ℝ)..t,
          (f s : ℂ) *
            expectation
              ⁅heisenbergEvolution U t A,
                heisenbergEvolution U s B⁆) := by
  let g : ℝ → ℂ := fun s =>
    (f s : ℂ) *
      expectation
        ⁅heisenbergEvolution U t A,
          heisenbergEvolution U s B⁆
  have hfun :
      (fun s : ℝ =>
        expectation
          ⁅heisenbergEvolution U t A,
            timeDependentInteractionPerturbation U
              (sourceCoupledPerturbation f B) s⁆) =
        fun s => -g s := by
    funext s
    rw [timeDependentInteractionPerturbation_sourceCoupledPerturbation]
    calc
      expectation
          ⁅heisenbergEvolution U t A,
            (-(f s : ℂ)) • heisenbergEvolution U s B⁆ =
        expectation
          ((-(f s : ℂ)) •
            ⁅heisenbergEvolution U t A,
              heisenbergEvolution U s B⁆) := by
        rw [lie_smul]
      _ = (-(f s : ℂ)) *
          expectation
            ⁅heisenbergEvolution U t A,
              heisenbergEvolution U s B⁆ := by
        exact map_smul expectation.toContinuousLinearMap _ _
      _ = -g s := by
        simp [g]
  rw [hfun, intervalIntegral.integral_neg]
  simp [g]

/-- The bounded Kubo formula for the standard source convention
`H_λ(t) = H₀ - λ f(t) B`. -/
theorem hasDerivAt_sourceCoupledPerturbedExpectation_zero_of_bound_kubo
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (f : ℝ → ℝ) {B : H →L[ℂ] H} (hB : IsSelfAdjoint B)
    (A : H →L[ℂ] H) {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f B) s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β)
    (hInt : IntervalIntegrable
      (timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f B)) MeasureTheory.volume 0 t) :
    HasDerivAt
      (fun lam : ℝ =>
        timeDependentPerturbedExpectationFunctional U hbar expectation
          (sourceCoupledPerturbation f B) lam t A)
      ((Complex.I / (hbar : ℂ)) •
        ∫ s in (0 : ℝ)..t,
          (f s : ℂ) *
            expectation
              ⁅heisenbergEvolution U t A,
                heisenbergEvolution U s B⁆)
      0 := by
  have hgeneral :=
    hasDerivAt_timeDependentPerturbedExpectationFunctional_apply_zero_of_bound_kubo
      U hbar expectation
        (fun s => isSelfAdjoint_sourceCoupledPerturbation f hB s)
        A hM hV ht hInt
  rw [sourceCoupled_responseIntegral_eq U hbar expectation f B A t] at hgeneral
  exact hgeneral

/-- The bounded scalar-source Kubo formula written as a causal convolution with the retarded
susceptibility. -/
theorem hasDerivAt_sourceCoupledPerturbedExpectation_zero_of_bound_retarded
    (expectation : NormalizedFunctional (H →L[ℂ] H))
    (f : ℝ → ℝ) {B : H →L[ℂ] H} (hB : IsSelfAdjoint B)
    (A : H →L[ℂ] H) {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f B) s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β)
    (hInt : IntervalIntegrable
      (timeDependentInteractionPerturbation U
        (sourceCoupledPerturbation f B)) MeasureTheory.volume 0 t) :
    HasDerivAt
      (fun lam : ℝ =>
        timeDependentPerturbedExpectationFunctional U hbar expectation
          (sourceCoupledPerturbation f B) lam t A)
      (∫ s in (0 : ℝ)..t,
        (f s : ℂ) * retardedSusceptibility U hbar expectation A B t s)
      0 := by
  have h := hasDerivAt_sourceCoupledPerturbedExpectation_zero_of_bound_kubo
    U hbar expectation f hB A hM hV ht hInt
  rw [sourceCoupled_responseIntegral_eq_retardedSusceptibility
    U hbar expectation f B A ht.1] at h
  exact h

end
end LinearResponse
end QuantumTheory
