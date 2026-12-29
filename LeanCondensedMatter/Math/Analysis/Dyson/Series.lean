import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Logic.Function.Iterate

set_option linter.style.header false

/-!
# Bounded Dyson series and convergence

The bounded Dyson expansion is
parameterized only by a complete complex normed algebra and therefore does not depend on a finite
basis, Fock space, Gibbs state, or KMS structure.

The recursive coefficients use the sign convention

`D₀(τ) = 1`, `Dₙ₊₁(τ) = -∫₀ᵗ V(σ) Dₙ(σ) dσ`.

The coupling-weighted terms, total series, and factorial scalar majorant are accompanied
by convergence estimates under explicit bounded-interaction hypotheses.
The identity bound `‖1‖ ≤ 1` includes trivial operator algebras and does not require
`NormOneClass`. The Volterra equation is treated separately.
-/

namespace Dyson

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The bounded Dyson coefficient is the iterated negative Volterra integral of the unit family. -/
noncomputable def coeff (V : ℝ → A) (n : ℕ) : ℝ → A :=
  (fun (f : ℝ → A) τ => - ∫ σ in (0 : ℝ)..τ, V σ * f σ)^[n] (fun _ => 1)

@[simp]
theorem coeff_zero (V : ℝ → A) (τ : ℝ) : coeff V 0 τ = 1 := rfl

/-- The defining successor recursion for generic Dyson coefficients. -/
theorem coeff_succ (V : ℝ → A) (n : ℕ) (τ : ℝ) :
    coeff V (n + 1) τ = - ∫ σ in (0 : ℝ)..τ, V σ * coeff V n σ := by
  simp only [coeff, Function.iterate_succ_apply']

/-- The first generic Dyson coefficient is the negative integral of the interaction. -/
theorem coeff_one (V : ℝ → A) (τ : ℝ) :
    coeff V 1 τ = -∫ σ in (0 : ℝ)..τ, V σ := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, coeff_succ]
  simp

/-- At the initial time, only the zeroth Dyson coefficient survives. -/
@[simp]
theorem coeff_at_zero (V : ℝ → A) (n : ℕ) :
    coeff V n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ]

private theorem coeff_neg (V : ℝ → A) (n : ℕ) (τ : ℝ) :
    coeff (fun σ => -V σ) n τ = (-1 : ℂ) ^ n • coeff V n τ := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
      rw [coeff_succ, coeff_succ, smul_neg, ← intervalIntegral.integral_smul]
      congr 1
      apply intervalIntegral.integral_congr
      intro σ _
      change -V σ * coeff (fun x => -V x) n σ =
        (-1 : ℂ) ^ (n + 1) • (V σ * coeff V n σ)
      rw [ih σ]
      simp [pow_succ']

/-- The formal norm-topological Dyson evolution, defined as the `tsum` of weighted coefficients. -/
noncomputable def evolution (V : ℝ → A) (lam : ℂ) (τ : ℝ) : A :=
  ∑' n : ℕ, lam ^ n • coeff V n τ

/-- Evolution on a nonnegative time interval depends only on the interaction there. -/
theorem evolution_congr {V W : ℝ → A} {t : ℝ}
    (h : Set.EqOn V W (Set.Icc 0 t)) (lam : ℂ) :
    Set.EqOn (evolution V lam) (evolution W lam) (Set.Icc 0 t) := by
  have hc (n : ℕ) : Set.EqOn (coeff V n) (coeff W n) (Set.Icc 0 t) := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro s hs
      rw [coeff_succ, coeff_succ]
      apply congrArg Neg.neg
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le hs.1]
      intro r hr
      have hr' : r ∈ Set.Icc 0 t := ⟨hr.1, hr.2.trans hs.2⟩
      exact congrArg₂ (· * ·) (h hr') (ih hr')
  exact fun s hs => tsum_congr fun n => congrArg ((lam ^ n) • ·) (hc n hs)

/-- The generic Dyson evolution starts at the algebra unit. -/
@[simp]
theorem evolution_zero (V : ℝ → A) (lam : ℂ) : evolution V lam 0 = 1 := by
  rw [evolution, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_at_zero, hn]

/-- The generic Dyson evolution is the algebra unit at zero scalar coupling. -/
@[simp]
theorem evolution_zero_coupling (V : ℝ → A) (τ : ℝ) : evolution V 0 τ = 1 := by
  rw [evolution, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Simultaneously reversing the interaction and scalar coupling leaves the Dyson evolution
unchanged. -/
theorem evolution_neg_neg (V : ℝ → A) (lam : ℂ) (τ : ℝ) :
    evolution (fun σ => -V σ) (-lam) τ = evolution V lam τ := by
  rw [evolution, evolution]
  apply tsum_congr
  intro n
  rw [coeff_neg, smul_smul]
  congr 1
  rw [← mul_pow]
  simp

end
end Dyson

/-- Integrating a scaled exponential-series term advances its degree by one. -/
theorem intervalIntegral.integral_mul_pow_div_factorial (M τ : ℝ) (n : ℕ) :
    ∫ σ in (0 : ℝ)..τ, M * ((M * σ) ^ n / n.factorial) =
      (M * τ) ^ (n + 1) / (n + 1).factorial := by
  have hfun : (fun σ : ℝ => M * ((M * σ) ^ n / n.factorial)) =
      fun σ : ℝ => ((n.factorial : ℝ)⁻¹ * M ^ (n + 1)) * σ ^ n := by
    funext σ
    simp only [div_eq_mul_inv, mul_pow]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, div_eq_mul_inv,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  field_simp [Nat.factorial_ne_zero]

/-! ## Bounds, convergence -/

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The canonical bounded-interaction hypotheses imply the standard factorial estimate for all
generic Dyson coefficients on `[0, β]`. -/
theorem norm_coeff_le_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖coeff V n τ‖ ≤ ((M * τ) ^ n / n.factorial) := by
  induction n generalizing τ with
  | zero => simpa using hOne
  | succ n ih =>
      rw [coeff_succ, norm_neg]
      calc
        ‖∫ σ in (0 : ℝ)..τ, V σ * coeff V n σ‖ ≤
            ∫ σ in (0 : ℝ)..τ, M * ((M * σ) ^ n / n.factorial) := by
          apply intervalIntegral.norm_integral_le_of_norm_le hτ.1
          · refine Filter.Eventually.of_forall fun σ hσ => ?_
            have hσβ : σ ∈ Icc (0 : ℝ) β := ⟨hσ.1.le, hσ.2.trans hτ.2⟩
            calc
              ‖V σ * coeff V n σ‖ ≤ ‖V σ‖ * ‖coeff V n σ‖ := norm_mul_le _ _
              _ ≤ M * ((M * σ) ^ n / n.factorial) :=
                mul_le_mul (h σ hσβ) (ih hσβ)
                  (norm_nonneg _) ((norm_nonneg _).trans (h σ hσβ))
          · have hcont : Continuous (fun σ : ℝ => M * ((M * σ) ^ n / n.factorial)) := by
              fun_prop
            exact hcont.intervalIntegrable 0 τ
        _ = (M * τ) ^ (n + 1) / (n + 1).factorial :=
          intervalIntegral.integral_mul_pow_div_factorial M τ n

/-- The weighted `n`th coefficient is controlled by the factorial majorant with interaction bound
`‖λ‖ M`. -/
theorem norm_term_le_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖lam ^ n • coeff V n τ‖ ≤ (‖lam‖ * M * τ) ^ n / n.factorial := by
  calc
    ‖lam ^ n • coeff V n τ‖ = ‖lam‖ ^ n * ‖coeff V n τ‖ := by
      rw [norm_smul, norm_pow]
    _ ≤ ‖lam‖ ^ n * ((M * τ) ^ n / n.factorial) :=
      mul_le_mul_of_nonneg_left (norm_coeff_le_of_bound hOne h n hτ)
        (pow_nonneg (norm_nonneg lam) n)
    _ = (‖lam‖ * M * τ) ^ n / n.factorial := by
      ring

/-- A uniform estimate for every time in the interval. -/
theorem norm_term_le_uniform_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖lam ^ n • coeff V n τ‖ ≤ (‖lam‖ * M * β) ^ n / n.factorial := by
  have hM := (norm_nonneg _).trans (h τ hτ)
  have ht := hτ.1
  refine (norm_term_le_of_bound hOne h lam n hτ).trans ?_
  exact div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hτ.2 (by positivity)) n)
    (Nat.cast_nonneg _)

/-- Each coefficient is continuous on any closed interval containing the initial time
on which the interaction is continuous. -/
theorem continuousOn_coeff {V : ℝ → A} {a b : ℝ} (hV : ContinuousOn V (Icc a b))
    (h0 : (0 : ℝ) ∈ Icc a b) (n : ℕ) : ContinuousOn (coeff V n) (Icc a b) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    rw [show coeff V (n + 1) =
      (fun τ => - ∫ σ in (0 : ℝ)..τ, V σ * coeff V n σ) from funext (coeff_succ V n)]
    have hab := h0.1.trans h0.2
    have hI : IntervalIntegrable (fun t => V t * coeff V n t) MeasureTheory.volume a b :=
      (hV.mul ih).intervalIntegrable_of_Icc hab
    have hp := intervalIntegral.continuousOn_primitive_interval' hI
      (show (0 : ℝ) ∈ uIcc a b by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at hp
    exact hp.neg

/-- Continuous interactions have continuous Dyson coefficients. -/
theorem continuous_coeff {V : ℝ → A} (hV : Continuous V) (n : ℕ) :
    Continuous (coeff V n) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have h0 : (0 : ℝ) ∈ Icc (min 0 t - 1) (max 0 t + 1) :=
    ⟨(sub_le_self _ zero_le_one).trans (min_le_left _ _),
      (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)⟩
  exact (continuousOn_coeff hV.continuousOn h0 n).continuousAt (Icc_mem_nhds
    ((sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _))
    ((le_max_right _ _).trans_lt (lt_add_one _)))

/-- A fixed similarity commutes with every Dyson coefficient. The inverse similarity
preserves integrability in both directions, so no regularity of the interaction is needed. -/
theorem coeff_conj (V : ℝ → A) (u : Aˣ) (n : ℕ) (τ : ℝ) :
    coeff (fun t => ↑u * V t * ↑(u⁻¹)) n τ = ↑u * coeff V n τ * ↑(u⁻¹) := by
  let Q : A ≃L[ℝ] A :=
    { (Units.mulLeftLinearEquiv ℝ A u).trans (Units.mulRightLinearEquiv ℝ u⁻¹) with
      continuous_toFun := by
        change Continuous (fun z : A => ↑u * z * ↑(u⁻¹))
        fun_prop
      continuous_invFun := by
        change Continuous (fun z : A => ↑(u⁻¹) * (z * ↑u))
        fun_prop }
  have hQ (z : A) : Q z = ↑u * z * ↑(u⁻¹) := rfl
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
      calc
        _ = -∫ t in (0 : ℝ)..τ, Q (V t * coeff V n t) := by
          rw [coeff_succ]
          apply congrArg Neg.neg
          apply intervalIntegral.integral_congr
          intro t _
          simp only [ih, hQ]
          simp [mul_assoc]
        _ = Q (coeff V (n + 1) τ) := by
          rw [coeff_succ, map_neg]
          simp only [intervalIntegral, Q.integral_comp_comm, map_sub]
        _ = _ := hQ _

/-- The factorial majorant gives absolute convergence even in infinite dimension. -/
theorem summable_norm_evolution_of_continuousOn {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    Summable (fun n : ℕ => ‖lam ^ n • coeff V n τ‖) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_term_le_uniform_of_bound hOne hM lam n hτ)
    (Real.summable_pow_div_factorial (‖lam‖ * M * β))

/-- Inserting a fixed operator on the right preserves absolute convergence. -/
theorem hasSum_mul_right {f : ℕ → A} {F : A} (lam : ℂ) (B : A)
    (hf : HasSum (fun n => lam ^ n • f n) F ∧ Summable (fun n => ‖lam ^ n • f n‖)) :
    HasSum (fun n => lam ^ n • (f n * B)) (F * B) ∧
      Summable (fun n => ‖lam ^ n • (f n * B)‖) := by
  simp only [← smul_mul_assoc]
  exact ⟨hf.1.mul_right B, Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun _ => norm_mul_le _ _) (hf.2.mul_right ‖B‖)⟩

variable [CompleteSpace A]

/-- Ordered convolution preserves absolute convergence, so it can be iterated
for any number of insertions without commuting the operators. -/
theorem hasSum_weightedCauchy {f g : ℕ → A} {F G : A} (lam : ℂ)
    (hf : HasSum (fun n => lam ^ n • f n) F ∧ Summable (fun n => ‖lam ^ n • f n‖))
    (hg : HasSum (fun n => lam ^ n • g n) G ∧ Summable (fun n => ‖lam ^ n • g n‖)) :
    HasSum (fun n => lam ^ n • ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) (F * G) ∧
      Summable (fun n => ‖lam ^ n • ∑ k ∈ Finset.range (n + 1), f k * g (n - k)‖) := by
  have heq (n : ℕ) :
      lam ^ n • (∑ k ∈ Finset.range (n + 1), f k * g (n - k)) =
        ∑ k ∈ Finset.range (n + 1), (lam ^ k • f k) * (lam ^ (n - k) • g (n - k)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_sub_of_le hkn]
  simp_rw [heq]
  constructor
  · have hs := hasSum_sum_range_mul_of_summable_norm hf.2 hg.2
    rw [hf.1.tsum_eq, hg.1.tsum_eq] at hs
    exact hs
  · have hs := hasSum_sum_range_mul_of_summable_norm hf.2.norm hg.2.norm
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs.summable
    let x := fun k : ℕ => lam ^ k • f k
    let y := fun k : ℕ => lam ^ k • g k
    have bound : ‖∑ p ∈ Finset.antidiagonal n, x p.1 * y p.2‖ ≤
        ∑ p ∈ Finset.antidiagonal n, ‖x p.1‖ * ‖y p.2‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_mul_le _ _)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at bound
    exact bound

/-- On a bounded nonnegative interval, the generic Dyson series converges uniformly in norm. -/
theorem hasSumUniformlyOn_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M) (lam : ℂ) :
    HasSumUniformlyOn
      (fun n τ => lam ^ n • coeff V n τ)
      (fun τ => evolution V lam τ)
      (Icc (0 : ℝ) β) := by
  simpa only [evolution] using
    (HasSumUniformlyOn.of_norm_le_summable
      (f := fun n τ => lam ^ n • coeff V n τ)
      (Real.summable_pow_div_factorial (‖lam‖ * M * β))
      (fun n τ hτ => norm_term_le_uniform_of_bound hOne h lam n hτ))

/-- The defining series has sum `evolution` whenever the interaction is uniformly bounded. -/
theorem hasSum_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    HasSum (fun n : ℕ => lam ^ n • coeff V n τ) (evolution V lam τ) := by
  exact (hasSumUniformlyOn_evolution_of_bound hOne h lam).hasSum hτ

/-- A continuous interaction is bounded on the compact time interval. -/
theorem hasSum_evolution_of_continuousOn {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    HasSum (fun n : ℕ => lam ^ n • coeff V n τ) (evolution V lam τ) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact hasSum_evolution_of_bound hOne hM lam hτ

/-- The Dyson evolution is continuous on the same interval as the interaction. -/
theorem continuousOn_evolution {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β)) (lam : ℂ) :
    ContinuousOn (fun τ => evolution V lam τ) (Icc (0 : ℝ) β) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  by_cases hβ : 0 ≤ β
  · apply (hasSumUniformlyOn_evolution_of_bound hOne hM lam).tendstoUniformlyOn.continuousOn
    exact (Filter.Eventually.of_forall fun s =>
      continuousOn_finsetSum s fun n _ =>
        continuousOn_const.smul (continuousOn_coeff hV (left_mem_Icc.mpr hβ) n)).frequently
  · exact fun _ hx => (hβ (hx.1.trans hx.2)).elim

end
end Dyson
