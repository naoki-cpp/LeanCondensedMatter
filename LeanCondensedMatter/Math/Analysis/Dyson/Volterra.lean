import LeanCondensedMatter.Math.Analysis.Dyson.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Volterra equation and uniqueness for bounded Dyson evolutions

This module exchanges the generic Dyson series with its Bochner interval integral and proves the
interaction-picture Volterra equation. The quantitative and continuity obligations are supplied
through the canonical bounded-interaction hypotheses on a compact nonnegative time interval.
Continuous solutions satisfy the right-derivative initial-value problem; a homogeneous Grönwall
estimate proves uniqueness on that interval.
-/

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A solution of the interaction-picture differential equation with unit initial value
satisfies the Volterra integral equation. This uses only the Banach-algebra structure and
continuity of the interaction; the endpoint can have either sign. -/
theorem eq_one_sub_integral_of_hasDerivAt {V U : ℝ → A}
    (hV : Continuous V) (lam : ℂ) (hzero : U 0 = 1)
    (hderiv : ∀ t : ℝ, HasDerivAt U (-(lam • (V t * U t))) t)
    (τ : ℝ) :
    U τ = 1 - lam • ∫ σ in (0 : ℝ)..τ, V σ * U σ := by
  have hU : Continuous U :=
    continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hf : Continuous (fun σ : ℝ => -(lam • (V σ * U σ))) :=
    (continuous_const.smul (hV.mul hU)).neg
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun σ _ => hderiv σ) (hf.intervalIntegrable 0 τ)
  rw [hzero, intervalIntegral.integral_neg, intervalIntegral.integral_smul] at hFTC
  calc
    U τ = 1 + (U τ - 1) := by abel
    _ = 1 + (-(lam • ∫ σ in (0 : ℝ)..τ, V σ * U σ)) := by rw [← hFTC]
    _ = _ := by abel

/-- The `n`th term in the Volterra integrand, including the external coupling. -/
noncomputable def integrand (V : ℝ → A) (lam : ℂ) (n : ℕ) (σ : ℝ) : A :=
  lam • (V σ * term V lam σ n)

/-- A constant-in-time summable majorant for the Volterra integrand on `[0, β]`. -/
noncomputable def integrandMajorant (M β : ℝ) (lam : ℂ) (n : ℕ) : ℝ :=
  (‖lam‖ * M) * majorant (‖lam‖ * M) β n

omit [CompleteSpace A] in
/-- Uniform pointwise norm control of every generic Volterra-integrand term on `[0, β]`. -/
theorem norm_integrand_le_of_bound {V : ℝ → A} {β M σ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (hσ : σ ∈ Icc (0 : ℝ) β) (lam : ℂ) (n : ℕ) :
    ‖integrand V lam n σ‖ ≤ integrandMajorant M β lam n := by
  have hweighted : 0 ≤ ‖lam‖ * M := mul_nonneg (norm_nonneg lam) ((norm_nonneg _).trans (h σ hσ))
  have hterm : ‖term V lam σ n‖ ≤ majorant (‖lam‖ * M) β n :=
    (norm_term_le_of_bound hOne h lam n hσ).trans
      (majorant_mono_time hweighted hσ.1 hσ.2 n)
  calc
    ‖integrand V lam n σ‖ = ‖lam‖ * ‖V σ * term V lam σ n‖ := by
      rw [integrand, norm_smul]
    _ ≤ ‖lam‖ * (‖V σ‖ * ‖term V lam σ n‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg lam)
    _ ≤ ‖lam‖ * (M * majorant (‖lam‖ * M) β n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (h σ hσ) hterm
          (norm_nonneg _) ((norm_nonneg _).trans (h σ hσ)))
        (norm_nonneg lam)
    _ = integrandMajorant M β lam n := by
      rw [integrandMajorant]
      ring

/-- The generic Volterra integrand series may be exchanged with the Bochner interval integral. -/
theorem hasSum_intervalIntegral_integrand_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    HasSum
      (fun n => ∫ σ in (0 : ℝ)..τ, integrand V lam n σ)
      (∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hsub : uIoc (0 : ℝ) τ ⊆ Icc 0 β := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) τ := by
      simpa [uIcc_of_le hτ.1] using (uIoc_subset_uIcc hs)
    exact ⟨hs'.1, hs'.2.trans hτ.2⟩
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n _ => integrandMajorant M β lam n)
  · intro n
    have hc : ContinuousOn (integrand V lam n) (Icc 0 β) :=
      continuousOn_const.smul (hV.mul (continuousOn_term hV lam n))
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · intro n
    exact Filter.Eventually.of_forall fun σ hσ => by
      exact norm_integrand_le_of_bound hOne hM (hsub hσ) lam n
  · exact Filter.Eventually.of_forall fun _ _ =>
      (summable_majorant (‖lam‖ * M) β).mul_left (‖lam‖ * M)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun σ hσ => by
      have hsum := hasSum_evolution_of_bound hOne hM lam (hsub hσ)
      exact (hsum.mul_left (V σ)).const_smul lam

omit [CompleteSpace A] in
/-- Integrating the `n`th generic Volterra term gives the negative `(n+1)`st Dyson term. -/
theorem intervalIntegral_integrand (V : ℝ → A) (τ : ℝ) (lam : ℂ) (n : ℕ) :
    (∫ σ in (0 : ℝ)..τ, integrand V lam n σ) = - term V lam τ (n + 1) := by
  rw [term, coeff_succ, smul_neg, neg_neg]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro σ _
  simp [integrand, term, pow_succ', smul_smul]

/-- The positive-order generic Dyson tail sums to the negative Volterra integral. -/
theorem hasSum_tail_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    HasSum (fun n => term V lam τ (n + 1))
      (- ∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ)) := by
  simpa only [neg_neg] using
    (HasSum.congr_fun
      (hasSum_intervalIntegral_integrand_of_continuousOn hOne hV hτ lam)
      (fun n => (intervalIntegral_integrand V τ lam n).symm)).neg

/-- The generic Dyson evolution solves the interaction-picture Volterra equation. -/
theorem evolution_eq_one_sub_integral_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    evolution V lam τ = 1 - lam • ∫ σ in (0 : ℝ)..τ, V σ * evolution V lam σ := by
  have hfull := hasSum_evolution_of_continuousOn hOne hV lam hτ
  have hdecomp : HasSum (term V lam τ)
      (term V lam τ 0 +
        (- ∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ))) :=
    (hasSum_tail_of_continuousOn hOne hV hτ lam).zero_add
  have heq := hfull.unique hdecomp
  simpa [term, sub_eq_add_neg, intervalIntegral.integral_smul] using heq

end
end Dyson

namespace Dyson

open Set Filter
open scoped Topology

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- A continuous solution of the Volterra equation satisfies the corresponding right-derivative
initial-value problem on the half-open interval. The fundamental theorem only needs the integrand
on the closed interval; no continuation past the upper endpoint is used. The generator is on the
left, as in [Nachtergaele–Sims–Young, Eq. (2.13)](https://arxiv.org/pdf/1810.02428#page=7). -/
theorem hasDerivWithinAt_of_volterra {V U : ℝ → A} {β τ : ℝ}
    (hV : ContinuousOn V (Icc 0 β)) (hτ : τ ∈ Ico (0 : ℝ) β) (lam : ℂ)
    (hU : ContinuousOn U (Icc (0 : ℝ) β))
    (hEq : ∀ u ∈ Icc (0 : ℝ) β,
      U u = 1 - lam • ∫ σ in (0 : ℝ)..u, V σ * U σ) :
    HasDerivWithinAt U (-(lam • (V τ * U τ))) (Ici τ) τ := by
  let g : ℝ → A := fun σ => V σ * U σ
  have hg : ContinuousOn g (Icc 0 β) := hV.mul hU
  have ht : τ ∈ Icc 0 β := ⟨hτ.1, hτ.2.le⟩
  have : Fact (τ ∈ Icc 0 β) := ⟨ht⟩
  have hd : HasDerivWithinAt (fun u => ∫ σ in (0 : ℝ)..u, g σ) (g τ) (Icc 0 β) τ :=
    intervalIntegral.integral_hasDerivWithinAt_right
      ((hg.mono (uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht)).intervalIntegrable)
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hg τ ht)
  have hrhs : HasDerivWithinAt (fun u => 1 - lam • ∫ σ in (0 : ℝ)..u, g σ)
      (-(lam • g τ)) (Icc 0 β) τ := (hd.const_smul lam).const_sub 1
  apply (hrhs.congr_of_mem hEq ht).mono_of_mem_nhdsWithin
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  refine ⟨Iio β, Iio_mem_nhds hτ.2, ?_⟩
  rintro x ⟨hxβ, hτx⟩
  exact ⟨hτ.1.trans hτx, hxβ.le⟩

/-- The bounded Dyson series satisfies its interaction-picture differential equation
on the right of each time strictly below the interval endpoint. -/
theorem hasDerivWithinAt_evolution_of_continuousOn {V : ℝ → A} {β t : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (ht : t ∈ Ico (0 : ℝ) β) (lam : ℂ) :
    HasDerivWithinAt (evolution V lam) (-(lam • (V t * evolution V lam t))) (Ici t) t :=
  hasDerivWithinAt_of_volterra hV ht lam
    (continuousOn_evolution hOne hV lam)
    (fun _ hs => evolution_eq_one_sub_integral_of_continuousOn hOne hV hs lam)

/-- Two continuous solutions of the same bounded Dyson–Volterra equation agree on `[0, β]`. -/
theorem eqOn_of_volterra {V U W : ℝ → A} {β : ℝ}
    (hVcont : ContinuousOn V (Icc 0 β))
    (lam : ℂ)
    (hU : ContinuousOn U (Icc (0 : ℝ) β))
    (hW : ContinuousOn W (Icc (0 : ℝ) β))
    (hUEq : ∀ t ∈ Icc (0 : ℝ) β,
      U t = 1 - lam • ∫ σ in (0 : ℝ)..t, V σ * U σ)
    (hWEq : ∀ t ∈ Icc (0 : ℝ) β,
      W t = 1 - lam • ∫ σ in (0 : ℝ)..t, V σ * W σ) :
    EqOn U W (Icc (0 : ℝ) β) := by
  obtain ⟨M, hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hVcont
  intro t ht
  let v (t : ℝ) (x : A) := -(lam • (V t * x))
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) β := ⟨le_rfl, ht.1.trans ht.2⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hV 0 h0)
  have hLip (t : ℝ) (ht : t ∈ Ico (0 : ℝ) β) :
      LipschitzOnWith (‖lam‖₊ * ⟨M, hM⟩) (v t) univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (-(lam • (V t * x))) (-(lam • (V t * y))) ≤ (‖lam‖ * M) * dist x y
    rw [dist_neg_neg, dist_eq_norm, dist_eq_norm, ← smul_sub, ← mul_sub, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hV t (Ico_subset_Icc_self ht)) (norm_nonneg _))) (norm_nonneg _)
  have hinit : dist (U 0) (W 0) ≤ 0 := by rw [hUEq 0 h0, hWEq 0 h0]; simp
  have hdist := dist_le_of_trajectories_ODE_of_mem hLip hU
    (fun s hs => hasDerivWithinAt_of_volterra hVcont hs lam hU hUEq) (fun _ _ => mem_univ _)
    hW (fun s hs => hasDerivWithinAt_of_volterra hVcont hs lam hW hWEq)
    (fun _ _ => mem_univ _) hinit t ht
  simpa only [zero_mul, dist_le_zero] using hdist

/-- The generic Dyson evolution is the unique continuous solution of its bounded Volterra equation
on `[0, β]`. -/
theorem eqOn_evolution_of_volterra_of_continuousOn {V U : ℝ → A}
    {β : ℝ} (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β)) (lam : ℂ)
    (hU : ContinuousOn U (Icc (0 : ℝ) β))
    (hUEq : ∀ t ∈ Icc (0 : ℝ) β,
      U t = 1 - lam • ∫ σ in (0 : ℝ)..t, V σ * U σ) :
    EqOn U (fun t => evolution V lam t) (Icc (0 : ℝ) β) := by
  apply eqOn_of_volterra hV lam hU
    (continuousOn_evolution hOne hV lam) hUEq
  intro t ht
  exact evolution_eq_one_sub_integral_of_continuousOn hOne hV ht lam

end
end Dyson
