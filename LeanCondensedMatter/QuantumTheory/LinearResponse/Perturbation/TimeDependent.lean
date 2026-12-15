import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Lie.OfAssociative
import LeanCondensedMatter.Math.Analysis.Dyson.Series
import LeanCondensedMatter.Math.Analysis.Dyson.Volterra
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.Unitary
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option linter.style.header false

/-!
# General bounded time-dependent perturbations

This module owns the bounded interaction-picture time evolution for a general time-dependent
perturbation

`H_λ(t) = H₀ + λ V(t)`

without assuming a separated source form such as `f(t) B`. Its interaction-picture representative is

`V_I(t) = U₀(-t) V(t) U₀(t)`.

The generic Dyson recursion uses `Dₙ₊₁(t) = -∫₀ᵗ V_I(s) Dₙ(s) ds`, so the physical scalar coupling
is `λ i / ℏ`. Consequently the propagator solves the corresponding Volterra equation and its first
variation is

`K_V(t) = -(i / ℏ) ∫₀ᵗ V_I(s) ds`.

Source-coupled perturbations are downstream specializations obtained by choosing, for example,
`V(t) = -f(t) B`.

The unperturbed dynamics are supplied as a one-parameter unitary group, without assuming a bounded
generator. The Volterra equation only needs norm continuity of `V_I` on `[0,t]`; quantitative
remainder estimates instead take an explicit uniform bound. Physical applications
supply positive `hbar` and consistently scaled propagators; the algebraic definitions also allow
other real parameters, and scalar norm estimates therefore use `|hbar|`.
The Dyson construction is in the interaction picture. Identifying the full propagator with an
unbounded Schrödinger generator `H₀ + λ V(t)` requires separate domain and evolution arguments.
-/

namespace QuantumTheory
namespace LinearResponse

open Filter Set
open scoped Topology

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (hbar : ℝ)

/-- The interaction-picture form `V_I(t) = U₀(-t) V(t) U₀(t)` of a general time-dependent
bounded perturbation. -/
noncomputable def timeDependentInteractionPerturbation
    (V : ℝ → (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  heisenbergEvolution U t (V t)

/-- The generic Dyson scalar corresponding to `H_λ(t) = H₀ + λ V(t)`. -/
noncomputable def timeDependentPhysicalDysonCoupling (lam : ℝ) : ℂ :=
  (lam : ℂ) * (Complex.I / (hbar : ℂ))

/-- The norm of the scalar coupling is `|λ| / |ℏ|`, agreeing with `|λ| / ℏ` for positive ℏ. -/
theorem norm_timeDependentPhysicalDysonCoupling (lam : ℝ) :
    ‖timeDependentPhysicalDysonCoupling hbar lam‖ = |lam| / |hbar| := by
  simp [timeDependentPhysicalDysonCoupling, div_eq_mul_inv]

/-- The interaction-picture propagator for the general perturbation `H₀ + λ V(t)`. -/
noncomputable def timeDependentInteractionPropagator
    (V : ℝ → (H →L[ℂ] H)) (lam t : ℝ) : H →L[ℂ] H :=
  Dyson.evolution (timeDependentInteractionPerturbation U V)
    (timeDependentPhysicalDysonCoupling hbar lam) t

/-- The first propagator variation
`K_V(t) = -(i / ℏ) ∫₀ᵗ V_I(s) ds`. -/
noncomputable def timeDependentPropagatorFirstVariation
    (V : ℝ → (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  (-(Complex.I / (hbar : ℂ))) •
    ∫ s in (0 : ℝ)..t, timeDependentInteractionPerturbation U V s

private theorem timeDependentDysonBoundedInteraction
    {V : ℝ → (H →L[ℂ] H)} {β M : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M) :
    Dyson.BoundedInteraction (timeDependentInteractionPerturbation U V) β M :=
  ⟨ContinuousLinearMap.norm_id_le, hM, hV⟩

@[simp]
theorem timeDependentInteractionPropagator_zero_coupling
    (V : ℝ → (H →L[ℂ] H)) (t : ℝ) :
    timeDependentInteractionPropagator U hbar V 0 t = 1 := by
  simp [timeDependentInteractionPropagator, timeDependentPhysicalDysonCoupling]

@[simp]
theorem timeDependentInteractionPropagator_zero_time
    (V : ℝ → (H →L[ℂ] H)) (lam : ℝ) :
    timeDependentInteractionPropagator U hbar V lam 0 = 1 := by
  simp [timeDependentInteractionPropagator]

/-- Norm continuity on the observation interval suffices for the interaction-picture Volterra
equation; later times multiply on the left. -/
theorem timeDependentInteractionPropagator_eq_one_sub_integral_of_continuousOn
    {V : ℝ → (H →L[ℂ] H)} {t : ℝ}
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc 0 t))
    (ht : 0 ≤ t) (lam : ℝ) :
    timeDependentInteractionPropagator U hbar V lam t =
      1 - ((lam : ℂ) * (Complex.I / (hbar : ℂ))) •
        ∫ s in (0 : ℝ)..t,
          timeDependentInteractionPerturbation U V s *
            timeDependentInteractionPropagator U hbar V lam s := by
  obtain ⟨W, M, hW, hM⟩ := Dyson.exists_continuousBoundedInteraction_extension ht hVcont
    ContinuousLinearMap.norm_id_le
  have hU := Dyson.evolution_congr hW (timeDependentPhysicalDysonCoupling hbar lam)
  unfold timeDependentInteractionPropagator
  rw [hU (right_mem_Icc.mpr ht), Dyson.evolution_eq_one_sub_integral_of_bound hM
    (right_mem_Icc.mpr ht)]
  congr 2
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le ht]
  intro s hs
  rw [hW hs, hU hs]

/-- The physical interaction-picture propagator has the generic Dyson remainder bound
after retaining degrees less than `p`. -/
theorem norm_timeDependentInteractionPropagator_sub_partialSum_le_of_bound
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) (lam : ℝ) (p : ℕ) :
    ‖timeDependentInteractionPropagator U hbar V lam t -
        ∑ n ∈ Finset.range p, Dyson.term (timeDependentInteractionPerturbation U V)
          (timeDependentPhysicalDysonCoupling hbar lam) t n‖ ≤
      ∑' n : ℕ, Dyson.majorant ((|lam| / |hbar|) * M) t (n + p) := by
  simpa only [timeDependentInteractionPropagator, norm_timeDependentPhysicalDysonCoupling] using
    Dyson.norm_evolution_sub_partialSum_le_of_bound
      (timeDependentDysonBoundedInteraction U hM hV)
      (timeDependentPhysicalDysonCoupling hbar lam) ht p

/-- On `|λ| / |ℏ| ≤ 1`, the physical remainder beyond degrees less than `p` is of order
`(|λ| / |ℏ|)^p`, with an explicit coupling-independent tail. -/
theorem norm_timeDependentInteractionPropagator_sub_partialSum_le_pow_mul_of_bound
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) (lam : ℝ)
    (hlam : |lam| / |hbar| ≤ 1) (p : ℕ) :
    ‖timeDependentInteractionPropagator U hbar V lam t -
        ∑ n ∈ Finset.range p, Dyson.term (timeDependentInteractionPerturbation U V)
          (timeDependentPhysicalDysonCoupling hbar lam) t n‖ ≤
      (|lam| / |hbar|) ^ p * ∑' n : ℕ, Dyson.majorant M t (n + p) := by
  simpa only [timeDependentInteractionPropagator, norm_timeDependentPhysicalDysonCoupling] using
    Dyson.norm_evolution_sub_partialSum_le_pow_mul_of_bound
      (timeDependentDysonBoundedInteraction U hM hV)
      (timeDependentPhysicalDysonCoupling hbar lam)
      (by simpa only [norm_timeDependentPhysicalDysonCoupling] using hlam) ht p

/-- The general interaction-picture propagator is differentiable at zero physical coupling. -/
theorem hasDerivAt_timeDependentInteractionPropagator_zero_of_bound
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ} (hM : 0 ≤ M)
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) :
    HasDerivAt
      (fun lam : ℝ => timeDependentInteractionPropagator U hbar V lam t)
      (timeDependentPropagatorFirstVariation U hbar V t)
      0 := by
  simpa [timeDependentInteractionPropagator, timeDependentPhysicalDysonCoupling,
    timeDependentPropagatorFirstVariation] using
    Dyson.hasDerivAt_evolution_linear_coupling_zero_of_bound
      (timeDependentDysonBoundedInteraction U hM hV) ht
      (Complex.I / (hbar : ℂ))


/-! ## Self-adjoint perturbations and skew-adjoint first variation -/

/-- Hermiticity is needed only almost everywhere on the integration interval. Values before
switch-on or after observation do not enter the first variation. -/
theorem star_timeDependentPropagatorFirstVariation_eq_neg_of_isSelfAdjoint
    (V : ℝ → (H →L[ℂ] H)) (t : ℝ) (hV : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 t → IsSelfAdjoint (V s)) :
    star (timeDependentPropagatorFirstVariation U hbar V t) =
      -timeDependentPropagatorFirstVariation U hbar V t := by
  have hInt : IsSelfAdjoint (∫ s in (0 : ℝ)..t, timeDependentInteractionPerturbation U V s) :=
    ((starₗᵢ ℝ).toLinearIsometry.intervalIntegral_comp_comm
      (timeDependentInteractionPerturbation U V)).symm.trans <|
      intervalIntegral.integral_congr_ae (hV.mono fun s hs hst =>
        ((hs hst).map (heisenbergEvolution U s)).star_eq)
  unfold timeDependentPropagatorFirstVariation
  rw [star_smul, hInt.star_eq, ← neg_smul]
  congr 1
  rw [Complex.star_def]
  simp
  ring_nf

end
end LinearResponse
end QuantumTheory
