import LeanCondensedMatter.Math.Analysis.ODE.Linear
import Mathlib.Tactic.NoncommRing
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

omit [CompleteSpace A] in
/-- Uniform pointwise norm control of every generic Volterra-integrand term on `[0, β]`. -/
theorem norm_integrand_le_of_bound {V : ℝ → A} {β M σ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (hσ : σ ∈ Icc (0 : ℝ) β) (lam : ℂ) (n : ℕ) :
    ‖lam • (V σ * (lam ^ n • coeff V n σ))‖ ≤
      (‖lam‖ * M) * ((‖lam‖ * M * β) ^ n / n.factorial) := by
  have hterm := norm_term_le_uniform_of_bound hOne h lam n hσ
  rw [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((norm_mul_le _ _).trans
      (mul_le_mul (h σ hσ) hterm (norm_nonneg _) ((norm_nonneg _).trans (h σ hσ))))
    (norm_nonneg lam)

/-- The generic Volterra integrand series may be exchanged with the Bochner interval integral. -/
theorem hasSum_intervalIntegral_integrand_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    HasSum
      (fun n => ∫ σ in (0 : ℝ)..τ, lam • (V σ * (lam ^ n • coeff V n σ)))
      (∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  have hsub : uIoc (0 : ℝ) τ ⊆ Icc 0 β := by
    intro s hs
    have hs' : s ∈ Icc (0 : ℝ) τ := by
      simpa [uIcc_of_le hτ.1] using (uIoc_subset_uIcc hs)
    exact ⟨hs'.1, hs'.2.trans hτ.2⟩
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n _ => (‖lam‖ * M) * ((‖lam‖ * M * β) ^ n / n.factorial))
  · intro n
    have hc : ContinuousOn (fun σ => lam • (V σ * (lam ^ n • coeff V n σ))) (Icc 0 β) :=
      continuousOn_const.smul (hV.mul (continuousOn_const.smul
        (continuousOn_coeff hV (left_mem_Icc.mpr (hτ.1.trans hτ.2)) n)))
    exact (hc.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · intro n
    exact Filter.Eventually.of_forall fun σ hσ =>
      norm_integrand_le_of_bound hOne hM (hsub hσ) lam n
  · exact Filter.Eventually.of_forall fun _ _ =>
      (Real.summable_pow_div_factorial (‖lam‖ * M * β)).mul_left (‖lam‖ * M)
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun σ hσ => by
      have hsum := hasSum_evolution_of_bound hOne hM lam (hsub hσ)
      exact (hsum.mul_left (V σ)).const_smul lam

omit [CompleteSpace A] in
/-- Integrating the `n`th generic Volterra term gives the negative `(n+1)`st Dyson term. -/
theorem intervalIntegral_integrand (V : ℝ → A) (τ : ℝ) (lam : ℂ) (n : ℕ) :
    (∫ σ in (0 : ℝ)..τ, lam • (V σ * (lam ^ n • coeff V n σ))) =
      -(lam ^ (n + 1) • coeff V (n + 1) τ) := by
  conv_rhs => rw [coeff_succ, smul_neg, neg_neg]
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro σ _
  simp [pow_succ', smul_smul]

/-- The positive-order generic Dyson tail sums to the negative Volterra integral. -/
theorem hasSum_tail_of_continuousOn {V : ℝ → A} {β τ : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (hτ : τ ∈ Icc (0 : ℝ) β) (lam : ℂ) :
    HasSum (fun n => (lam ^ (n + 1) • coeff V (n + 1) τ))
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
  have hdecomp : HasSum (fun n : ℕ => lam ^ n • coeff V n τ)
      (lam ^ (0 : ℕ) • coeff V 0 τ +
        (- ∫ σ in (0 : ℝ)..τ, lam • (V σ * evolution V lam σ))) :=
    (hasSum_tail_of_continuousOn hOne hV hτ lam).zero_add
  have heq := hfull.unique hdecomp
  simpa [sub_eq_add_neg, intervalIntegral.integral_smul] using heq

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

/-- Reversing time reverses the generator sign and the integration limits. -/
theorem evolution_reflect (V : ℝ → A) (lam : ℂ) (t : ℝ) :
    evolution (fun r => -V (-r)) lam t = evolution V lam (-t) := by
  have hc (n : ℕ) (u : ℝ) : coeff (fun r => -V (-r)) n u = coeff V n (-u) := by
    induction n generalizing u with
    | zero => rfl
    | succ n ih =>
      rw [coeff_succ, coeff_succ]
      simp only [ih, neg_mul, intervalIntegral.integral_neg, neg_neg]
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := u)
        (fun r => V r * coeff V n r)
      rw [neg_zero] at h
      rw [h, intervalIntegral.integral_symm]
  simp only [evolution, hc]

/-- For continuous generators the series solves the ODE on the entire real line. -/
theorem hasDerivAt_evolution {V : ℝ → A} (hOne : ‖(1 : A)‖ ≤ 1)
    (hV : Continuous V) (lam : ℂ) (t : ℝ) :
    HasDerivAt (evolution V lam) (-(lam • (V t * evolution V lam t))) t := by
  let W (u : ℝ) := -V (-u)
  have hw : Continuous W := (hV.comp continuous_neg).neg
  have hc : Continuous (evolution V lam) := by
    apply continuous_iff_continuousAt.2
    intro x
    let b := |x| + 1
    have hp := continuousOn_evolution (β := b) hOne hV.continuousOn lam
    have hm : ContinuousOn (evolution V lam) (Icc (-b) 0) := by
      have h := (continuousOn_evolution (β := b) hOne hw.continuousOn lam).comp
        continuous_neg.continuousOn (show MapsTo (fun y : ℝ => -y) (Icc (-b) 0) (Icc 0 b) from
          fun y hy => ⟨neg_nonneg.mpr hy.2, by simpa using neg_le_neg hy.1⟩)
      simpa only [Function.comp_def, W, evolution_reflect, neg_neg] using h
    have h := hm.union_of_isClosed hp isClosed_Icc isClosed_Icc
    apply h.continuousAt
    have hx : -b < x ∧ x < b := abs_lt.mp (lt_add_one |x|)
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with u hu
    exact (le_total u 0).imp (fun h => ⟨hu.1.le, h⟩) (fun h => ⟨h, hu.2.le⟩)
  have he (u : ℝ) : evolution V lam u =
      1 - lam • ∫ r in (0 : ℝ)..u, V r * evolution V lam r := by
    rcases le_total 0 u with hu | hu
    · exact evolution_eq_one_sub_integral_of_continuousOn hOne hV.continuousOn ⟨hu, le_rfl⟩ lam
    have h := evolution_eq_one_sub_integral_of_continuousOn hOne hw.continuousOn
      (show -u ∈ Icc (0 : ℝ) (-u) from ⟨neg_nonneg.mpr hu, le_rfl⟩) lam
    have hi := intervalIntegral.integral_comp_neg (a := 0) (b := -u)
      (fun r => V r * evolution V lam r)
    rw [neg_zero, neg_neg] at hi
    rw [intervalIntegral.integral_symm]
    simpa only [W, evolution_reflect, neg_neg, neg_mul, intervalIntegral.integral_neg, hi] using h
  have hd := (((hV.mul hc).integral_hasStrictDerivAt 0 t).hasDerivAt.const_smul lam).const_sub (1 : A)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall he)

/-- Propagation from s to t. The generator is -λ V, with chronological multiplication. -/
def propagator (V : ℝ → A) (lam : ℂ) (s t : ℝ) : A :=
  evolution (fun r => V (s + r)) lam (t - s)

@[simp] theorem propagator_self (V : ℝ → A) (lam : ℂ) (s : ℝ) :
    propagator V lam s s = 1 := by simp [propagator]

@[simp] theorem propagator_zero (V : ℝ → A) (lam : ℂ) :
    propagator V lam 0 = evolution V lam := by funext t; simp [propagator]

variable {V : ℝ → A}

/-- The propagator solves the initial value problem in its final time. -/
theorem hasDerivAt_propagator (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (s t : ℝ) :
    HasDerivAt (propagator V lam s) (-(lam • (V t * propagator V lam s t))) t := by
  have hc : Continuous (fun r : ℝ => V (s + r)) := hV.comp ((continuous_const (y := s)).add continuous_id)
  have hd := hasDerivAt_evolution hOne hc lam (t - s)
  simpa only [propagator, Function.comp_def, show s + (t - s) = t by abel, one_smul] using
    HasDerivAt.scomp t hd ((hasDerivAt_id' t).sub_const s)

/-- Uniqueness for a general initial observable or state in the algebra. -/
theorem eq_propagator_mul (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) {X : ℝ → A} (hX : ∀ t, HasDerivAt X (-(lam • (V t * X t))) t)
    (s t : ℝ) : X t = propagator V lam s t * X s := by
  let G (u : ℝ) := ContinuousLinearMap.mul ℝ A (-(lam • V u))
  have hg : Continuous G :=
    (ContinuousLinearMap.mul ℝ A).continuous.comp ((continuous_const (y := lam)).smul hV).neg
  have hx (u : ℝ) : HasDerivAt X (G u (X u)) u := by
    change HasDerivAt X ((-(lam • V u)) * X u) u
    rw [neg_mul, smul_mul_assoc]
    exact hX u
  let Y (u : ℝ) := propagator V lam s u * X s
  have hy (u : ℝ) : HasDerivAt Y (G u (Y u)) u := by
    change HasDerivAt Y ((-(lam • V u)) * (propagator V lam s u * X s)) u
    apply ((hasDerivAt_propagator hOne hV lam s u).mul_const (X s)).congr_deriv
    simp only [mul_assoc, neg_mul, smul_mul_assoc]
  exact congrFun (NormedSpace.eq_of_hasDerivAt_linear hg hx hy (s := s) (by simp [Y])) t

/-- Composition holds for all three times, including reversed intervals. -/
theorem propagator_mul (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (r s t : ℝ) :
    propagator V lam s t * propagator V lam r s = propagator V lam r t :=
  (eq_propagator_mul hOne hV lam (hasDerivAt_propagator hOne hV lam r) s t).symm

/-- Inverse propagation is propagation with the two endpoints exchanged. -/
theorem inverse_propagator (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (s t : ℝ) :
    Ring.inverse (propagator V lam s t) = propagator V lam t s :=
  Ring.inverse_unit (⟨propagator V lam s t, propagator V lam t s,
    by rw [propagator_mul hOne hV, propagator_self],
    by rw [propagator_mul hOne hV, propagator_self]⟩ : Aˣ)

/-- Differentiation in the initial time acts on the right with opposite sign. -/
theorem hasDerivAt_propagator_start (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (s t : ℝ) :
    HasDerivAt (fun u => propagator V lam u s) (lam • (propagator V lam t s * V t)) t := by
  let a : Aˣ := ⟨propagator V lam s t, propagator V lam t s,
    by rw [propagator_mul hOne hV, propagator_self],
    by rw [propagator_mul hOne hV, propagator_self]⟩
  have hd := (hasFDerivAt_ringInverse (𝕜 := ℝ) a).comp_hasDerivAt t
    (hasDerivAt_propagator hOne hV lam s t)
  rw [show (fun u => propagator V lam u s) = Ring.inverse ∘ propagator V lam s from
    funext fun u => (inverse_propagator hOne hV lam s u).symm]
  apply hd.congr_deriv
  change -(propagator V lam t s * (-(lam • (V t * propagator V lam s t))) *
    propagator V lam t s) = _
  rw [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc]
  simp only [mul_assoc, propagator_mul hOne hV, propagator_self, mul_one]

/-- The Heisenberg equation transports the instantaneous commutator.
Choose λ = i for real time or λ = 1 for imaginary time. -/
theorem hasDerivAt_heisenberg (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    (lam : ℂ) (B : A) (s t : ℝ) :
    HasDerivAt (fun u => propagator V lam u s * B * propagator V lam s u)
      (lam • (propagator V lam t s * (V t * B - B * V t) * propagator V lam s t)) t := by
  apply (((hasDerivAt_propagator_start hOne hV lam s t).mul_const B).mul
    (hasDerivAt_propagator hOne hV lam s t)).congr_deriv
  simp only [mul_assoc, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
    smul_add, smul_neg, sub_eq_add_neg]

/-- For a constant generator the series gives the ordinary exponential. -/
theorem propagator_const (hOne : ‖(1 : A)‖ ≤ 1) (K : A) (lam : ℂ) (s t : ℝ) :
    propagator (fun _ => K) lam s t = NormedSpace.exp ((t - s) • (-(lam • K))) := by
  have hd (u : ℝ) : HasDerivAt (fun r : ℝ => NormedSpace.exp (r • (-(lam • K))))
      (-(lam • (K * NormedSpace.exp (u • (-(lam • K)))))) u := by
    simpa only [neg_mul, smul_mul_assoc] using hasDerivAt_exp_smul_const' (-(lam • K)) u
  simpa [propagator] using (eq_propagator_mul hOne (continuous_const (y := K))
    lam hd 0 (t - s)).symm

/-- Factor a time-dependent reference evolution out of the full propagator.
The perturbation is conjugated at each time, without commutativity assumptions. -/
theorem propagator_add (hOne : ‖(1 : A)‖ ≤ 1) (hV : Continuous V)
    {W : ℝ → A} (hW : Continuous W) (lam : ℂ) (s t : ℝ) :
    propagator (fun u => propagator V lam u s * W u * propagator V lam s u) lam s t =
      propagator V lam t s * propagator (V + W) lam s t := by
  let I (u : ℝ) := propagator V lam u s * W u * propagator V lam s u
  let X (u : ℝ) := propagator V lam u s * propagator (V + W) lam s u
  have hc : Continuous I :=
    ((continuous_iff_continuousAt.2 fun u =>
      (hasDerivAt_propagator_start hOne hV lam s u).continuousAt).mul hW).mul
      (continuous_iff_continuousAt.2 fun u => (hasDerivAt_propagator hOne hV lam s u).continuousAt)
  have hd (u : ℝ) : HasDerivAt X (-(lam • (I u * X u))) u := by
    apply ((hasDerivAt_propagator_start hOne hV lam s u).mul
      (hasDerivAt_propagator hOne (hV.add hW) lam s u)).congr_deriv
    have he : I u * X u = propagator V lam u s * W u * propagator (V + W) lam s u := by
      unfold I X
      rw [mul_assoc (propagator V lam u s * W u), ← mul_assoc (propagator V lam s u),
        propagator_mul hOne hV, propagator_self, one_mul]
    rw [he, Pi.add_apply, add_mul, mul_neg, mul_smul_comm, smul_mul_assoc, mul_add,
      smul_add, mul_assoc, mul_assoc]
    abel
  simpa only [X, propagator_self, mul_one] using
    (eq_propagator_mul hOne hc lam hd s t).symm

open NormedSpace in
/-- The interaction picture generated by any bounded free generator. No eigenbasis,
self-adjointness or commutation between the free and interacting parts is required. -/
theorem evolution_expConj (hOne : ‖(1 : A)‖ ≤ 1) (K V : A)
    (τ : ℝ) (lam : ℂ) :
    evolution (expConj K V) lam τ = exp (τ • K) * exp (τ • (-(K + lam • V))) := by
  let U (t : ℝ) := exp (t • K) * exp (t • (-(K + lam • V)))
  have hd (t : ℝ) : HasDerivAt U (-(lam • (expConj K V t * U t))) t := by
    have hcancel : exp (t • (-K)) * exp (t • K) = 1 := by
      let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
      rw [smul_neg, ← neg_smul, ← exp_add_of_commute
        (((Commute.refl K).smul_left (-t)).smul_right t), ← add_smul,
        neg_add_cancel, zero_smul, exp_zero]
    have h : expConj K V t * U t = exp (t • K) * V * exp (t • (-(K + lam • V))) := by
      unfold expConj U
      rw [mul_assoc (exp (t • K) * V), ← mul_assoc (exp (t • (-K))), hcancel, one_mul]
    rw [h, ← smul_mul_assoc, ← mul_smul_comm]
    exact ((hasDerivAt_exp_smul_const K t).mul
      (hasDerivAt_exp_smul_const' (-(K + lam • V)) t)).congr_deriv (by noncomm_ring)
  have hc : Continuous (expConj K V) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_expConj K V t).continuousAt
  simpa [U] using (eq_propagator_mul hOne hc lam hd 0 τ).symm

end
end Dyson
