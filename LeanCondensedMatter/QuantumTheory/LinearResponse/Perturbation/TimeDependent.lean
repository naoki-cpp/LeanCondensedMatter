import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Algebra.Lie.OfAssociative
import LeanCondensedMatter.Math.Analysis.Dyson.Series
import LeanCondensedMatter.Math.Analysis.Dyson.FirstVariation
import LeanCondensedMatter.Math.Analysis.Dyson.Volterra
import LeanCondensedMatter.QuantumTheory.Dynamics.Unitary
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

set_option linter.style.header false

/-!
# General bounded time-dependent perturbations

For `H_λ(t) = H₀ + λ V(t)`, set `V_I(t) = U₀(-t) V(t) U₀(t)`. The minus sign in the
Dyson recursion leaves physical scalar coupling `λ i / ℏ` and first variation
`K_V(t) = -(i / ℏ) ∫₀ᵗ V_I(s) ds`. The source form `V(t) = -f(t) B` is a specialization.

The unperturbed dynamics are supplied as a one-parameter unitary group, without assuming a bounded
generator. The Volterra equation only needs norm continuity of `V_I` on `[0,t]`; quantitative
remainder estimates take an explicit uniform bound. The first variation requires
interval integrability of the interaction on the observation window. Physical applications
supply positive `hbar` and consistently scaled propagators. The algebraic definitions require
`NeZero hbar` and allow either sign, so the scalar norm estimates use `|hbar|`.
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
noncomputable def timeDependentPhysicalDysonCoupling [_hbar_ne : NeZero hbar] (lam : ℝ) : ℂ :=
  (lam : ℂ) * (Complex.I / (hbar : ℂ))

/-- The first propagator variation
`K_V(t) = -(i / ℏ) ∫₀ᵗ V_I(s) ds`. -/
noncomputable def timeDependentPropagatorFirstVariation [_hbar_ne : NeZero hbar]
    (V : ℝ → (H →L[ℂ] H)) (t : ℝ)
    (_hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) : H →L[ℂ] H :=
  (-(Complex.I / (hbar : ℂ))) •
    ∫ s in (0 : ℝ)..t, timeDependentInteractionPerturbation U V s

variable [NeZero hbar]

/-- The norm of the scalar coupling is `|λ| / |ℏ|`, agreeing with `|λ| / ℏ` for positive ℏ. -/
theorem norm_timeDependentPhysicalDysonCoupling (lam : ℝ) :
    ‖timeDependentPhysicalDysonCoupling hbar lam‖ = |lam| / |hbar| := by
  simp [timeDependentPhysicalDysonCoupling, div_eq_mul_inv]

/-- The interaction-picture propagator for the general perturbation `H₀ + λ V(t)`. -/
noncomputable def timeDependentInteractionPropagatorFrom
    (V : ℝ → (H →L[ℂ] H)) (lam s t : ℝ) : H →L[ℂ] H :=
  Dyson.propagator (timeDependentInteractionPerturbation U V)
    (timeDependentPhysicalDysonCoupling hbar lam) s t

/-- The interaction-picture propagator for the general perturbation `H₀ + λ V(t)`. -/
noncomputable def timeDependentInteractionPropagator
    (V : ℝ → (H →L[ℂ] H)) (lam t : ℝ) : H →L[ℂ] H :=
  Dyson.evolution (timeDependentInteractionPerturbation U V)
    (timeDependentPhysicalDysonCoupling hbar lam) t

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

/-- At switch-on time zero the two-time solution is the series used for response coefficients. -/
@[simp] theorem timeDependentInteractionPropagatorFrom_zero
    (V : ℝ → (H →L[ℂ] H)) (lam t : ℝ) :
    timeDependentInteractionPropagatorFrom U hbar V lam 0 t =
      timeDependentInteractionPropagator U hbar V lam t := by
  simp only [timeDependentInteractionPropagatorFrom, timeDependentInteractionPropagator,
    Dyson.propagator_zero]

@[simp]
theorem timeDependentInteractionPropagatorFrom_self
    (V : ℝ → (H →L[ℂ] H)) (lam s : ℝ) :
    timeDependentInteractionPropagatorFrom U hbar V lam s s = 1 := by
  simp [timeDependentInteractionPropagatorFrom]

/-- The two-time interaction propagator composes without a time-order restriction. -/
theorem timeDependentInteractionPropagatorFrom_mul
    {V : ℝ → (H →L[ℂ] H)} (hV : Continuous (timeDependentInteractionPerturbation U V))
    (lam r s t : ℝ) :
    timeDependentInteractionPropagatorFrom U hbar V lam s t *
      timeDependentInteractionPropagatorFrom U hbar V lam r s =
        timeDependentInteractionPropagatorFrom U hbar V lam r t :=
  Dyson.propagator_mul ContinuousLinearMap.norm_id_le hV _ r s t

/-- The Volterra equation only needs continuity between switch-on and observation. -/
theorem timeDependentInteractionPropagatorFrom_eq_one_sub_integral_of_continuousOn
    {V : ℝ → (H →L[ℂ] H)} {s t : ℝ}
    (hVcont : ContinuousOn (timeDependentInteractionPerturbation U V) (Icc s t))
    (ht : s ≤ t) (lam : ℝ) :
    timeDependentInteractionPropagatorFrom U hbar V lam s t =
      1 - timeDependentPhysicalDysonCoupling hbar lam •
        ∫ u in s..t, timeDependentInteractionPerturbation U V u *
          timeDependentInteractionPropagatorFrom U hbar V lam s u := by
  have hshift : MapsTo (fun u => s + u) (Icc 0 (t - s)) (Icc s t) :=
    fun _ hu => ⟨le_add_of_nonneg_right hu.1, le_sub_iff_add_le'.mp hu.2⟩
  have hU : ContinuousOn (timeDependentInteractionPropagatorFrom U hbar V lam s) (Icc s t) :=
    (Dyson.continuousOn_evolution ContinuousLinearMap.norm_id_le
      (hVcont.comp (continuous_const.add continuous_id).continuousOn hshift)
      (timeDependentPhysicalDysonCoupling hbar lam)).comp
        (continuous_id.sub continuous_const).continuousOn
        (fun _ hu => ⟨sub_nonneg.mpr hu.1, sub_le_sub_right hu.2 s⟩)
  have _hInt := (hVcont.mul hU).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht
  exact Dyson.propagator_eq_one_sub_integral ContinuousLinearMap.norm_id_le hVcont ht
    (timeDependentPhysicalDysonCoupling hbar lam)

/-- The physical interaction-picture propagator has the generic Dyson remainder bound
after retaining degrees less than `p`. -/
theorem norm_timeDependentInteractionPropagator_sub_partialSum_le_of_bound
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) (lam : ℝ) (p : ℕ)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) :
    ‖timeDependentInteractionPropagator U hbar V lam t -
        ∑ n ∈ Finset.range p, timeDependentPhysicalDysonCoupling hbar lam ^ n •
          Dyson.coeff (timeDependentInteractionPerturbation U V) n t‖ ≤
      ∑' n : ℕ, (|lam| / |hbar| * M * t) ^ (n + p) / (n + p).factorial := by
  have _htail := (summable_nat_add_iff p).2
    (Real.summable_pow_div_factorial (‖timeDependentPhysicalDysonCoupling hbar lam‖ * M * t))
  have _htailPhysical := (summable_nat_add_iff p).2
    (Real.summable_pow_div_factorial (|lam| / |hbar| * M * t))
  simpa only [timeDependentInteractionPropagator, norm_timeDependentPhysicalDysonCoupling] using
    Dyson.norm_evolution_sub_partialSum_le_of_bound
      ContinuousLinearMap.norm_id_le hV
      (timeDependentPhysicalDysonCoupling hbar lam) ht p hInt

/-- On `|λ| / |ℏ| ≤ 1`, the physical remainder beyond degrees less than `p` is of order
`(|λ| / |ℏ|)^p`, with an explicit coupling-independent tail. -/
theorem norm_timeDependentInteractionPropagator_sub_partialSum_le_pow_mul_of_bound
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β) (lam : ℝ)
    (hlam : |lam| / |hbar| ≤ 1) (p : ℕ)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) :
    ‖timeDependentInteractionPropagator U hbar V lam t -
        ∑ n ∈ Finset.range p, timeDependentPhysicalDysonCoupling hbar lam ^ n •
          Dyson.coeff (timeDependentInteractionPerturbation U V) n t‖ ≤
      (|lam| / |hbar|) ^ p * ∑' n : ℕ, (M * t) ^ (n + p) / (n + p).factorial := by
  have _htail := (summable_nat_add_iff p).2 (Real.summable_pow_div_factorial (M * t))
  simpa only [timeDependentInteractionPropagator, norm_timeDependentPhysicalDysonCoupling] using
    Dyson.norm_evolution_sub_partialSum_le_pow_mul_of_bound
      ContinuousLinearMap.norm_id_le hV
      (timeDependentPhysicalDysonCoupling hbar lam)
      (by simpa only [norm_timeDependentPhysicalDysonCoupling] using hlam) ht p hInt

/-- For a bounded, interval-integrable interaction, the first variation is the derivative
of the propagator at zero physical coupling. -/
theorem hasDerivAt_timeDependentInteractionPropagator_zero_of_bound
    {V : ℝ → (H →L[ℂ] H)} {β M t : ℝ}
    (hV : ∀ s ∈ Icc (0 : ℝ) β,
      ‖timeDependentInteractionPerturbation U V s‖ ≤ M)
    (ht : t ∈ Icc (0 : ℝ) β)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t) :
    HasDerivAt
      (fun lam : ℝ => timeDependentInteractionPropagator U hbar V lam t)
      (timeDependentPropagatorFirstVariation U hbar V t hInt)
      0 := by
  simpa [timeDependentInteractionPropagator, timeDependentPhysicalDysonCoupling,
    timeDependentPropagatorFirstVariation] using
    Dyson.hasDerivAt_evolution_linear_coupling_zero_of_bound
      ContinuousLinearMap.norm_id_le hV ht
      (Complex.I / (hbar : ℂ)) hInt


/-! ## Self-adjoint perturbations and skew-adjoint first variation -/

/-- Hermiticity is needed only almost everywhere on the integration interval. Values before
switch-on or after observation do not enter the first variation. -/
theorem star_timeDependentPropagatorFirstVariation_eq_neg_of_isSelfAdjoint
    (V : ℝ → (H →L[ℂ] H)) (t : ℝ)
    (hInt : IntervalIntegrable (timeDependentInteractionPerturbation U V) MeasureTheory.volume 0 t)
    (hV : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 t → IsSelfAdjoint (V s)) :
    star (timeDependentPropagatorFirstVariation U hbar V t hInt) =
      -timeDependentPropagatorFirstVariation U hbar V t hInt := by
  have _hstar : IntervalIntegrable
      (fun s => (starₗᵢ ℝ).toLinearIsometry (timeDependentInteractionPerturbation U V s))
      MeasureTheory.volume 0 t :=
    ⟨(starₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap.integrableOn_comp hInt.1,
      (starₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap.integrableOn_comp hInt.2⟩
  have hself : IsSelfAdjoint (∫ s in (0 : ℝ)..t, timeDependentInteractionPerturbation U V s) :=
    ((starₗᵢ ℝ).toLinearIsometry.intervalIntegral_comp_comm
      (timeDependentInteractionPerturbation U V)).symm.trans <|
      intervalIntegral.integral_congr_ae (hV.mono fun s hs hst =>
        ((hs hst).map (heisenbergEvolution U s)).star_eq)
  unfold timeDependentPropagatorFirstVariation
  rw [star_smul, hself.star_eq, ← neg_smul]
  congr 1
  rw [Complex.star_def]
  simp
  ring_nf

end
end LinearResponse
end QuantumTheory
