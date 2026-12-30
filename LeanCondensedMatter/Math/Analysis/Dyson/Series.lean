import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Group.FunctionSeries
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

An admissible observation segment requires an interval-integrable interaction and a
uniform bound. The bound alone cannot establish measurability. Positive-order coefficient
kernels are extended by zero outside this support to give functions of time suitable
for iteration and differentiation. Off support their sum is the unit and does not
represent physical propagation. On support `coeff_succ` proves the original recursion,
and `summable_norm_terms` gives absolute convergence in both time orientations.
The identity bound `‖1‖ ≤ 1` includes trivial operator algebras and does not require
`NormOneClass`. The Volterra equation is treated separately.
-/

namespace Dyson

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

open Set MeasureTheory

/-- A Dyson interaction on the segment from the initial time to the observation time.
The uniform bound controls the series. Integrability also requires measurability. -/
structure Admissible (V : ℝ → A) (τ : ℝ) : Prop where
  integrable : IntervalIntegrable V volume 0 τ
  bounded : ∃ M : ℝ, ∀ s ∈ uIcc 0 τ, ‖V s‖ ≤ M

section
omit [NormedAlgebra ℂ A]

theorem Admissible.of_continuousOn {V : ℝ → A} {τ : ℝ}
    (h : ContinuousOn V (uIcc 0 τ)) : Admissible V τ :=
  ⟨h.intervalIntegrable, isCompact_uIcc.exists_bound_of_continuousOn h⟩

theorem Admissible.of_bound {V : ℝ → A} {τ β M : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M) (hτ : τ ∈ Icc (0 : ℝ) β)
    (hi : IntervalIntegrable V volume 0 τ) : Admissible V τ :=
  ⟨hi, M, fun s hs => h s (uIcc_subset_Icc ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ hs)⟩

theorem Admissible.mono {V : ℝ → A} {τ s : ℝ} (h : Admissible V τ)
    (hs : s ∈ uIcc 0 τ) : Admissible V s := by
  have hsub := uIcc_subset_uIcc_left hs
  obtain ⟨M, hM⟩ := h.bounded
  exact ⟨h.integrable.mono_set hsub, M, fun r hr => hM r (hsub hr)⟩

theorem Admissible.neg {V : ℝ → A} {τ : ℝ} (h : Admissible V τ) :
    Admissible (fun s => -V s) τ := by
  obtain ⟨M, hM⟩ := h.bounded
  exact ⟨h.integrable.neg, M, fun s hs => by simpa only [norm_neg] using hM s hs⟩

end

omit [NormedAlgebra ℂ A] in
theorem Admissible.reflect {V : ℝ → A} {τ : ℝ} (h : Admissible V (-τ)) :
    Admissible (fun s => -V (-s)) τ := by
  apply Admissible.neg
  obtain ⟨M, hM⟩ := h.bounded
  constructor
  · simpa only [neg_zero, neg_neg] using (IntervalIntegrable.iff_comp_neg (by simp)).mp h.integrable
  · refine ⟨M, fun s hs => hM (-s) ?_⟩
    rw [Set.mem_uIcc] at hs ⊢
    rcases hs with hs | hs
    · exact Or.inr ⟨neg_le_neg hs.2, neg_nonpos.mpr hs.1⟩
    · exact Or.inl ⟨neg_nonneg.mpr hs.2, neg_le_neg hs.1⟩

/-- The Volterra step on its admissible time support. Coefficients occur under
integrals and in derivatives as functions on the entire time axis. Only the
restriction to admissible times represents the Dyson recursion. -/
private noncomputable def step [_complete : CompleteSpace A] (V f : ℝ → A) (τ : ℝ) : A := by
  classical
  exact if Admissible V τ then
    if IntervalIntegrable (fun σ => V σ * f σ) volume 0 τ then
      -∫ σ in (0 : ℝ)..τ, V σ * f σ
    else 0
  else 0

variable [CompleteSpace A]

/-- The zeroth term is the unit. Higher coefficients are extended by zero
off the admissible time support. See `coeff_succ` for the physical recursion. -/
noncomputable def coeff (V : ℝ → A) (n : ℕ) : ℝ → A :=
  (step V)^[n] (fun _ => 1)

@[simp]
theorem coeff_zero (V : ℝ → A) (τ : ℝ) : coeff V 0 τ = 1 := rfl

private theorem coeff_step (V : ℝ → A) (n : ℕ) :
    coeff V (n + 1) = step V (coeff V n) := by
  simp only [coeff, Function.iterate_succ_apply']

/-- Every integrable bounded interaction has continuous coefficients on its observation window. -/
theorem Admissible.continuousOn_coeff {V : ℝ → A} {τ : ℝ} (h : Admissible V τ)
    (n : ℕ) : ContinuousOn (coeff V n) (uIcc 0 τ) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    have hi := h.integrable.mul_continuousOn ih
    have his (s : ℝ) (hs : s ∈ uIcc 0 τ) :
        IntervalIntegrable (fun σ => V σ * coeff V n σ) volume 0 s :=
      hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hs)
    apply (intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc).neg.congr
    intro s hs
    rw [coeff_step, step, ite_eq_left (h.mono hs), ite_eq_left (his s hs)]
    rfl

theorem Admissible.integrable_coeff {V : ℝ → A} {τ : ℝ} (h : Admissible V τ) (n : ℕ) :
    IntervalIntegrable (fun σ => V σ * coeff V n σ) volume 0 τ :=
  h.integrable.mul_continuousOn (h.continuousOn_coeff n)

/-- On an admissible segment, every step of the supported kernel agrees with the Volterra integral. -/
theorem coeff_succ (V : ℝ → A) (n : ℕ) (τ : ℝ) (h : Admissible V τ) :
    coeff V (n + 1) τ = - ∫ σ in (0 : ℝ)..τ, V σ * coeff V n σ := by
  have hi := h.integrable_coeff n
  rw [coeff_step, step, ite_eq_left h, ite_eq_left hi]

/-- The first generic Dyson coefficient is the negative integral of the interaction. -/
theorem coeff_one (V : ℝ → A) (τ : ℝ) (h : Admissible V τ) :
    coeff V 1 τ = -∫ σ in (0 : ℝ)..τ, V σ := by
  have hi := h.integrable
  rw [show (1 : ℕ) = 0 + 1 by rfl, coeff_succ V 0 τ h]
  simp

/-- At the initial time, only the zeroth Dyson coefficient survives. -/
@[simp]
theorem coeff_at_zero (V : ℝ → A) (n : ℕ) :
    coeff V n 0 = if n = 0 then 1 else 0 := by
  have h : Admissible V 0 := by
    refine ⟨by simp, ‖V 0‖, ?_⟩
    simp
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ V n 0 h]

private theorem coeff_neg (V : ℝ → A) (n : ℕ) (τ : ℝ) (h : Admissible V τ) :
    coeff (fun σ => -V σ) n τ = (-1 : ℂ) ^ n • coeff V n τ := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
      have hi := h.integrable_coeff n
      have hn := h.neg.integrable_coeff n
      rw [coeff_succ _ _ _ h.neg, coeff_succ _ _ _ h, smul_neg, ← intervalIntegral.integral_smul]
      congr 1
      apply intervalIntegral.integral_congr
      intro σ hσ
      change -V σ * coeff (fun x => -V x) n σ =
        (-1 : ℂ) ^ (n + 1) • (V σ * coeff V n σ)
      rw [ih σ (h.mono hσ)]
      simp [pow_succ']

theorem coeff_reflect (V : ℝ → A) (n : ℕ) (u : ℝ) (h : Admissible V (-u)) :
    coeff (fun r => -V (-r)) n u = coeff V n (-u) := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hi := h.integrable_coeff n
    have hr := h.reflect.integrable_coeff n
    have _hreflect : IntervalIntegrable (fun x => V (-x) * coeff V n (-x)) volume 0 u := by
      simpa only [neg_zero, neg_neg] using (IntervalIntegrable.iff_comp_neg (by simp)).mp hi
    rw [coeff_succ _ _ _ h.reflect, coeff_succ _ _ _ h]
    have _hrev : IntervalIntegrable (fun x => V x * coeff V n x) volume (-u) (-0) := by
      rw [neg_zero]
      exact hi.symm
    have hneg := intervalIntegral.integral_comp_neg (a := 0) (b := u)
      (fun r => V r * coeff V n r)
    rw [neg_zero, intervalIntegral.integral_symm 0 (-u)] at hneg
    rw [← hneg, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro σ hσ
    have hs : -σ ∈ uIcc 0 (-u) := by
      rw [mem_uIcc] at hσ ⊢
      rcases hσ with hσ | hσ
      · exact Or.inr ⟨neg_le_neg hσ.2, neg_nonpos.mpr hσ.1⟩
      · exact Or.inl ⟨neg_nonneg.mpr hσ.2, neg_le_neg hσ.1⟩
    simp [neg_mul, ih σ (h.mono hs)]

end
end Dyson

/-- Integrating a scaled exponential-series term advances its degree by one. -/
theorem intervalIntegral.integral_mul_pow_div_factorial (M τ : ℝ) (n : ℕ) :
    ∫ σ in (0 : ℝ)..τ, M * ((M * σ) ^ n / n.factorial) =
      (M * τ) ^ (n + 1) / (n + 1).factorial := by
  have hi : IntervalIntegrable (fun σ : ℝ => M * ((M * σ) ^ n / n.factorial))
      MeasureTheory.volume 0 τ := by apply Continuous.intervalIntegrable; fun_prop
  have hp := (continuous_id' (X := ℝ)).pow n
  have hpow := hp.intervalIntegrable 0 τ (μ := MeasureTheory.volume)
  have hscaled := hpow.const_mul ((n.factorial : ℝ)⁻¹ * M ^ (n + 1))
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

open Set MeasureTheory

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem norm_coeff_le_scaled {V : ℝ → A} {β M : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β)
    (hi : IntervalIntegrable V volume 0 τ) :
    ‖coeff V n τ‖ ≤ ‖(1 : A)‖ * ((M * τ) ^ n / n.factorial) := by
  induction n generalizing τ with
  | zero => simp
  | succ n ih =>
      have hv := Admissible.of_bound h hτ hi
      have hint := hv.integrable_coeff n
      have hm : Continuous (fun σ : ℝ => M * ((M * σ) ^ n / n.factorial)) := by fun_prop
      have hmajor := (hm.const_mul ‖(1 : A)‖).intervalIntegrable 0 τ (μ := volume)
      rw [coeff_succ _ _ _ hv, norm_neg]
      calc
        _ ≤ ∫ σ in (0 : ℝ)..τ, ‖(1 : A)‖ * (M * ((M * σ) ^ n / n.factorial)) := by
          apply intervalIntegral.norm_integral_le_of_norm_le hτ.1 _ hmajor
          refine Filter.Eventually.of_forall fun σ hσ => ?_
          have hσβ : σ ∈ Icc (0 : ℝ) β := ⟨hσ.1.le, hσ.2.trans hτ.2⟩
          have hs := (hv.mono (mem_uIcc_of_le hσ.1.le hσ.2)).integrable
          calc
            ‖V σ * coeff V n σ‖ ≤ ‖V σ‖ * ‖coeff V n σ‖ := norm_mul_le _ _
            _ ≤ M * (‖(1 : A)‖ * ((M * σ) ^ n / n.factorial)) :=
              mul_le_mul (h σ hσβ) (ih hσβ hs) (norm_nonneg _) ((norm_nonneg _).trans (h σ hσβ))
            _ = _ := mul_left_comm _ _ _
        _ = _ := by rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_pow_div_factorial]

/-- The canonical bounded-interaction hypotheses imply the standard factorial estimate. -/
theorem norm_coeff_le_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β)
    (hi : IntervalIntegrable V volume 0 τ) :
    ‖coeff V n τ‖ ≤ ((M * τ) ^ n / n.factorial) := by
  have hm := (norm_nonneg _).trans (h τ hτ)
  have ht := hτ.1
  exact (norm_coeff_le_scaled h n hτ hi).trans (mul_le_of_le_one_left (by positivity) hOne)

private theorem summable_norm_terms_nonneg {V : ℝ → A} {τ : ℝ} (hv : Admissible V τ)
    (ht : 0 ≤ τ) (lam : ℂ) : Summable fun n : ℕ => ‖lam ^ n • coeff V n τ‖ := by
  obtain ⟨M, hM⟩ := hv.bounded
  rw [uIcc_of_le ht] at hM
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => ?_) ((Real.summable_pow_div_factorial (‖lam‖ * M * τ)).mul_left ‖(1 : A)‖)
  rw [norm_smul, norm_pow]
  refine (mul_le_mul_of_nonneg_left
    (norm_coeff_le_scaled hM n (right_mem_Icc.mpr ht) hv.integrable) (by positivity : 0 ≤ ‖lam‖ ^ n)).trans ?_
  exact le_of_eq (by ring)

/-- On both time orientations the factorial estimate yields absolute convergence.
Off the admissible support only the zeroth term remains. -/
theorem summable_norm_terms (V : ℝ → A) (lam : ℂ) (τ : ℝ) :
    Summable fun n : ℕ => ‖lam ^ n • coeff V n τ‖ := by
  by_cases hv : Admissible V τ
  · rcases le_total 0 τ with ht | ht
    · exact summable_norm_terms_nonneg hv ht lam
    have hr : Admissible V (-(-τ)) := by simpa using hv
    simpa only [fun n => coeff_reflect V n (-τ) hr, neg_neg] using
      summable_norm_terms_nonneg hr.reflect (neg_nonneg.mpr ht) lam
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n => simp [coeff_step, step, hv]

/-- Every supported kernel has a norm-convergent series in a complete algebra. -/
theorem summable_terms (V : ℝ → A) (lam : ℂ) (τ : ℝ) :
    Summable (fun n : ℕ => lam ^ n • coeff V n τ) :=
  (summable_norm_terms V lam τ).of_norm

/-- The Dyson evolution is the convergent sum of the supported kernels. Its
physical interpretation is restricted to admissible observation segments. -/
noncomputable def evolution (V : ℝ → A) (lam : ℂ) (τ : ℝ) : A :=
  have _hs := summable_terms V lam τ
  ∑' n : ℕ, lam ^ n • coeff V n τ

/-- Evolution on a nonnegative time interval depends only on the interaction there. -/
theorem evolution_congr {V W : ℝ → A} {t : ℝ}
    (h : Set.EqOn V W (Set.Icc 0 t)) (lam : ℂ)
    (hv : Admissible V t) (hw : Admissible W t) :
    Set.EqOn (evolution V lam) (evolution W lam) (Set.Icc 0 t) := by
  have hc (n : ℕ) : Set.EqOn (coeff V n) (coeff W n) (Set.Icc 0 t) := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro s hs
      have hv' := hv.mono (Icc_subset_uIcc hs)
      have hw' := hw.mono (Icc_subset_uIcc hs)
      have hi := hv'.integrable_coeff n
      have hj := hw'.integrable_coeff n
      rw [coeff_succ _ _ _ hv', coeff_succ _ _ _ hw']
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
  have hs := summable_terms V lam 0
  rw [evolution, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [coeff_at_zero, hn]

/-- The generic Dyson evolution is the algebra unit at zero scalar coupling. -/
@[simp]
theorem evolution_zero_coupling (V : ℝ → A) (τ : ℝ) : evolution V 0 τ = 1 := by
  have hs := summable_terms V 0 τ
  rw [evolution, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-- Simultaneously reversing the interaction and scalar coupling leaves the Dyson evolution
unchanged. -/
theorem evolution_neg_neg (V : ℝ → A) (lam : ℂ) (τ : ℝ) (h : Admissible V τ) :
    evolution (fun σ => -V σ) (-lam) τ = evolution V lam τ := by
  have hs := summable_terms V lam τ
  have hn := summable_terms (fun σ => -V σ) (-lam) τ
  rw [evolution, evolution]
  apply tsum_congr
  intro n
  rw [coeff_neg _ _ _ h, smul_smul]
  congr 1
  rw [← mul_pow]
  simp

/-- The weighted `n`th coefficient is controlled by the factorial majorant with interaction bound
`‖λ‖ M`. -/
theorem norm_term_le_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β)
    (hi : IntervalIntegrable V volume 0 τ) :
    ‖lam ^ n • coeff V n τ‖ ≤ (‖lam‖ * M * τ) ^ n / n.factorial := by
  calc
    ‖lam ^ n • coeff V n τ‖ = ‖lam‖ ^ n * ‖coeff V n τ‖ := by
      rw [norm_smul, norm_pow]
    _ ≤ ‖lam‖ ^ n * ((M * τ) ^ n / n.factorial) :=
      mul_le_mul_of_nonneg_left (norm_coeff_le_of_bound hOne h n hτ hi)
        (pow_nonneg (norm_nonneg lam) n)
    _ = (‖lam‖ * M * τ) ^ n / n.factorial := by
      ring

/-- A uniform estimate for every time in the interval. -/
theorem norm_term_le_uniform_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β)
    (hi : IntervalIntegrable V volume 0 τ) :
    ‖lam ^ n • coeff V n τ‖ ≤ (‖lam‖ * M * β) ^ n / n.factorial := by
  have hM := (norm_nonneg _).trans (h τ hτ)
  have ht := hτ.1
  refine (norm_term_le_of_bound hOne h lam n hτ hi).trans ?_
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
    have hab := h0.1.trans h0.2
    have hi : IntervalIntegrable (fun t => V t * coeff V n t) volume a b :=
      (hV.mul ih).intervalIntegrable_of_Icc hab
    have _hs (s : ℝ) (hs : s ∈ Icc a b) :
        IntervalIntegrable (fun x => V x * coeff V n x) volume 0 s :=
      ((hV.mul ih).mono (uIcc_subset_Icc h0 hs)).intervalIntegrable
    have _hs' (s : ℝ) (hs : s ∈ uIcc a b) := _hs s (by rwa [uIcc_of_le hab] at hs)
    have hp := intervalIntegral.continuousOn_primitive_interval' hi
      (show (0 : ℝ) ∈ uIcc a b by rwa [uIcc_of_le hab])
    rw [uIcc_of_le hab] at hp
    apply hp.neg.congr
    intro s hs
    exact coeff_succ _ _ _ (Admissible.of_continuousOn (hV.mono (uIcc_subset_Icc h0 hs)))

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

/-- A fixed similarity commutes with every coefficient of a continuous interaction. -/
theorem coeff_conj (V : ℝ → A) (u : Aˣ) (n : ℕ) (τ : ℝ) (hv : Continuous V) :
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
      have h := Admissible.of_continuousOn (τ := τ) hv.continuousOn
      have hc := Admissible.of_continuousOn (τ := τ)
        ((continuous_const.mul hv).mul continuous_const).continuousOn
        (V := fun t => ↑u * V t * ↑(u⁻¹))
      have hi := h.integrable_coeff n
      have hq : IntervalIntegrable (fun t => Q (V t * coeff V n t)) volume 0 τ :=
        (Q.continuous.comp (hv.mul (continuous_coeff hv n))).intervalIntegrable 0 τ
      calc
        _ = -∫ t in (0 : ℝ)..τ, Q (V t * coeff V n t) := by
          rw [coeff_succ _ _ _ hc]
          apply congrArg Neg.neg
          apply intervalIntegral.integral_congr
          intro t _
          simp only [ih, hQ]
          simp [mul_assoc]
        _ = Q (coeff V (n + 1) τ) := by
          rw [coeff_succ _ _ _ h, map_neg]
          exact congrArg Neg.neg (Q.toContinuousLinearMap.intervalIntegral_comp_comm hi)
        _ = _ := hQ _

/-- Across an insertion at s, the free evolution cancels the change of
interaction picture. The remaining ordered product X is arbitrary. -/
theorem coeff_shift_mul (U V : ℝ → A) (hv : Continuous V) (h0 : U 0 = 1)
    (hadd : ∀ a b, U a * U b = U (a + b))
    (hV : ∀ s t, V (s + t) = U s * V t * U (-s))
    (b s t : ℝ) (n : ℕ) (X : A) :
    U (-b) * (coeff (fun u => V (s + u)) n t * (U s * X)) =
      U (-(b - s)) * (coeff V n t * X) := by
  have hc : coeff (fun u => V (s + u)) n t = U s * coeff V n t * U (-s) := by
    simp only [hV]
    exact coeff_conj V ⟨U s, U (-s), by rw [hadd, add_neg_cancel, h0],
      by rw [hadd, neg_add_cancel, h0]⟩ n t hv
  rw [hc]
  simp only [mul_assoc]
  rw [← mul_assoc (U (-s)), hadd, neg_add_cancel, h0, one_mul,
    ← mul_assoc (U (-b)), hadd, show -b + s = -(b - s) by abel]

private theorem exists_summable_majorant {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β)) (lam : ℂ) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n τ, τ ∈ Icc 0 β → ‖lam ^ n • coeff V n τ‖ ≤ u n := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  exact ⟨_, Real.summable_pow_div_factorial (‖lam‖ * M * β),
    fun n _ hτ => norm_term_le_uniform_of_bound hOne hM lam n hτ
      (hV.mono (uIcc_subset_Icc ⟨le_rfl, hτ.1.trans hτ.2⟩ hτ)).intervalIntegrable⟩

/-- The factorial majorant gives absolute convergence even in infinite dimension. -/
theorem summable_norm_evolution_of_continuousOn {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    Summable (fun n : ℕ => ‖lam ^ n • coeff V n τ‖) := by
  obtain ⟨u, hu, h⟩ := exists_summable_majorant hOne hV lam
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => h n τ hτ) hu

/-- On a bounded nonnegative interval, the generic Dyson series converges uniformly in norm. -/
theorem hasSumUniformlyOn_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M) (lam : ℂ)
    (hi : IntervalIntegrable V volume 0 β) :
    HasSumUniformlyOn
      (fun n τ => lam ^ n • coeff V n τ)
      (fun τ => evolution V lam τ)
      (Icc (0 : ℝ) β) := by
  exact HasSumUniformlyOn.of_norm_le_summable (f := fun n τ => lam ^ n • coeff V n τ)
    (Real.summable_pow_div_factorial (‖lam‖ * M * β))
    (fun n _ hτ => norm_term_le_uniform_of_bound hOne h lam n hτ
      (hi.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hτ))))

/-- The defining series has sum `evolution` whenever the interaction is uniformly bounded. -/
theorem hasSum_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1)
    (h : ∀ s ∈ Icc (0 : ℝ) β, ‖V s‖ ≤ M)
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β)
    (hi : IntervalIntegrable V volume 0 τ) :
    HasSum (fun n : ℕ => lam ^ n • coeff V n τ) (evolution V lam τ) := by
  exact (hasSumUniformlyOn_evolution_of_bound hOne
    (fun s hs => h s ⟨hs.1, hs.2.trans hτ.2⟩) lam hi).hasSum (right_mem_Icc.mpr hτ.1)

/-- Absolute convergence gives the Dyson sum at each time in the interval. -/
theorem hasSum_evolution_of_continuousOn {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β))
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    HasSum (fun n : ℕ => lam ^ n • coeff V n τ) (evolution V lam τ) := by
  exact (summable_norm_evolution_of_continuousOn hOne hV lam hτ).of_norm.hasSum

/-- The Dyson evolution is continuous on the same interval as the interaction. -/
theorem continuousOn_evolution {V : ℝ → A} {β : ℝ}
    (hOne : ‖(1 : A)‖ ≤ 1) (hV : ContinuousOn V (Icc 0 β)) (lam : ℂ) :
    ContinuousOn (fun τ => evolution V lam τ) (Icc (0 : ℝ) β) := by
  obtain ⟨u, hu, h⟩ := exists_summable_majorant hOne hV lam
  refine continuousOn_tsum (f := fun n τ => lam ^ n • coeff V n τ) (fun n τ hτ => ?_) hu h
  exact continuousWithinAt_const.smul
    (continuousOn_coeff hV (left_mem_Icc.mpr (hτ.1.trans hτ.2)) n τ hτ)

end
end Dyson
