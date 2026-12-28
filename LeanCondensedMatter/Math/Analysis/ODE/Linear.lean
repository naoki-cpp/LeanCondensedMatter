import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Normed.MulAction
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-! # Linear evolution and variation of constants -/

namespace NormedSpace

/-- Uniqueness for a time-dependent linear equation, with arbitrary initial time.
Reparametrizing the segment by [0,1] treats both directions of time at once. -/
theorem eq_of_hasDerivAt_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E →L[ℝ] E} (hG : Continuous G) {X Y : ℝ → E}
    (hX : ∀ t, HasDerivAt X (G t (X t)) t)
    (hY : ∀ t, HasDerivAt Y (G t (Y t)) t)
    {s : ℝ} (hs : X s = Y s) : X = Y := by
  funext t
  let p (u : ℝ) := s + u * (t - s)
  let F (u : ℝ) := (t - s) • G (p u)
  have hp (u : ℝ) : HasDerivAt p (t - s) u := by
    simpa [p] using ((hasDerivAt_id' u).mul_const (t - s)).const_add s
  have hF : Continuous F :=
    (continuous_const (y := t - s)).smul (hG.comp (continuous_iff_continuousAt.2 fun u => (hp u).continuousAt))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hF.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hM0 := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hl (u : ℝ) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
      LipschitzOnWith ⟨M, hM0⟩ (fun x => F u x) Set.univ := by
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact ((F u).le_opNorm (x - y)).trans
      (mul_le_mul_of_nonneg_right (hM u (Set.Ico_subset_Icc_self hu)) (norm_nonneg _))
  have hd (Z : ℝ → E) (hZ : ∀ r, HasDerivAt Z (G r (Z r)) r) (u : ℝ) :
      HasDerivAt (Z ∘ p) (F u ((Z ∘ p) u)) u := HasDerivAt.scomp u (hZ (p u)) (hp u)
  have hc (Z : ℝ → E) (hZ : ∀ r, HasDerivAt Z (G r (Z r)) r) :
      Continuous (Z ∘ p) := continuous_iff_continuousAt.2 fun u => (hd Z hZ u).continuousAt
  have h0 : dist ((X ∘ p) 0) ((Y ∘ p) 0) ≤ 0 := by simp [p, hs]
  have h := dist_le_of_trajectories_ODE_of_mem hl
    (hc X hX).continuousOn (fun u _ => (hd X hX u).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    (hc Y hY).continuousOn (fun u _ => (hd Y hY u).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    h0 1 ⟨zero_le_one, le_rfl⟩
  simpa [p, dist_le_zero] using h


/-- Solutions of a constant scalar linear ODE in a real or complex normed vector space
are obtained by multiplying the initial value by the scalar exponential. -/
theorem eq_exp_smul_initial_of_hasDerivAt {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
    [IsScalarTower ℝ 𝕜 E] (c : 𝕜) (f : ℝ → E)
    (hf : ∀ t, HasDerivAt f (c • f t) t) (t : ℝ) :
    f t = NormedSpace.exp (t • c) • f 0 := by
  have heq : f = fun s : ℝ => exp (s • c) • f 0 := by
    refine ODE_solution_unique_univ (v := fun _ x => c • x) (s := fun _ => Set.univ)
      (t₀ := 0) (fun _ => (lipschitzWith_smul c).lipschitzOnWith)
      (fun s => ⟨hf s, Set.mem_univ _⟩) (fun s => ⟨?_, Set.mem_univ _⟩) ?_
    · simpa only [smul_smul] using (hasDerivAt_exp_smul_const' c s).smul_const (f 0)
    · simp
  exact congrFun heq t

/-- The integrated interaction-picture equation for a bounded linear generator.
Only the transformed source must be integrable on the selected interval. -/
theorem exp_neg_apply_eq_initial_add_integral_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (X F : ℝ → E) (t₀ t : ℝ)
    (hX : ∀ s, HasDerivAt X (A (X s) + F s) s)
    (hF : IntervalIntegrable (fun s : ℝ => exp ((-s) • A) (F s))
      MeasureTheory.volume t₀ t) :
    exp ((-t) • A) (X t) = exp ((-t₀) • A) (X t₀) +
      ∫ s in t₀..t, exp ((-s) • A) (F s) := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ => exp ((-u) • A) (X u))
      (exp ((-s) • A) (F s)) s := by
    have h : HasDerivAt (fun u : ℝ => exp ((-u) • A) (X u))
        ((exp ((-s) • A) * (-A)) (X s) +
          exp ((-s) • A) (A (X s) + F s)) s := by
      simpa only [smul_neg, neg_smul] using
        (hasDerivAt_exp_smul_const (-A) s).clm_apply (hX s)
    apply h.congr_deriv
    change exp ((-s) • A) ((-A) (X s)) +
      exp ((-s) • A) (A (X s) + F s) = exp ((-s) • A) (F s)
    simp only [neg_apply, map_neg, map_add]
    abel
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hF
  rw [h]
  abel

/-- Variation of constants is equivalent to the forced initial-value problem for a bounded
linear generator on a real Banach space, including the underlying real space of a complex
Banach space. The exponential kernel reproduces every continuous forcing; uniqueness is
part of the equivalence. -/
theorem hasDerivAt_apply_add_iff_exp_add_integral {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (x₀ : E) (X F : ℝ → E) (t₀ : ℝ) (hF : Continuous F) :
    (X t₀ = x₀ ∧ ∀ t : ℝ, HasDerivAt X (A (X t) + F t) t) ↔
      ∀ t : ℝ, X t = exp ((t - t₀) • A) x₀ +
        ∫ s in t₀..t, exp ((t - s) • A) (F s) := by
  let +nondep : NormedAlgebra ℚ (E →L[ℝ] E) := .restrictScalars ℚ ℝ _
  have hgroup (t s : ℝ) (x : E) :
      exp (t • A) (exp (s • A) x) = exp ((t + s) • A) x := by
    change (exp (t • A) * exp (s • A)) x = _
    rw [add_smul, exp_add_of_commute (((Commute.refl A).smul_left t).smul_right s)]
  have hunit (t : ℝ) (x : E) : exp (t • A) (exp ((-t) • A) x) = x := by
    rw [hgroup, add_neg_cancel, zero_smul, exp_zero]
    rfl
  have hcont : Continuous (fun s : ℝ => exp ((-s) • A) (F s)) :=
    (exp_continuous.comp (continuous_neg.smul continuous_const)).clm_apply hF
  let J (t : ℝ) := ∫ s in t₀..t, exp ((-s) • A) (F s)
  let Y (t : ℝ) := exp (t • A) (exp ((-t₀) • A) x₀ + J t)
  have hformula (t : ℝ) : Y t = exp ((t - t₀) • A) x₀ +
      ∫ s in t₀..t, exp ((t - s) • A) (F s) := by
    dsimp only [Y, J]
    rw [map_add, hgroup, show t + -t₀ = t - t₀ by rw [sub_eq_add_neg],
      ← (exp (t • A)).intervalIntegral_comp_comm (hcont.intervalIntegrable t₀ t)]
    congr 1
    apply intervalIntegral.integral_congr
    intro s _
    change exp (t • A) (exp ((-s) • A) (F s)) = exp ((t - s) • A) (F s)
    rw [hgroup, sub_eq_add_neg]
  constructor
  · rintro ⟨hzero, hX⟩ t
    have h := exp_neg_apply_eq_initial_add_integral_of_hasDerivAt A X F t₀ t hX
      (hcont.intervalIntegrable t₀ t)
    rw [hzero] at h
    have heq := congrArg (fun x : E => exp (t • A) x) h
    change exp (t • A) (exp ((-t) • A) (X t)) = Y t at heq
    rw [hunit] at heq
    exact heq.trans (hformula t)
  · intro h
    have heq : X = Y := funext fun t => (h t).trans (hformula t).symm
    rw [heq]
    refine ⟨?_, ?_⟩
    · simp only [Y, J, intervalIntegral.integral_same, add_zero, hunit]
    · intro t
      have hJ : HasDerivAt J (exp ((-t) • A) (F t)) t :=
        (hcont.integral_hasStrictDerivAt t₀ t).hasDerivAt
      have hd := (hasDerivAt_exp_smul_const' A t).clm_apply
        (hJ.const_add (exp ((-t₀) • A) x₀))
      apply hd.congr_deriv
      change A (exp (t • A) (exp ((-t₀) • A) x₀ + J t)) +
        exp (t • A) (exp ((-t) • A) (F t)) =
        A (exp (t • A) (exp ((-t₀) • A) x₀ + J t)) + F t
      rw [hunit]

section Conjugation

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- Exponential conjugation by a bounded generator, in particular imaginary-time
evolution with generator `K = H - μN` in the grand canonical ensemble. -/
noncomputable def expConj (K A : B) (t : ℝ) : B :=
  exp (t • K) * A * exp (t • (-K))

/-- Differentiating exponential conjugation transports the commutator. -/
theorem hasDerivAt_expConj (K A : B) (t : ℝ) :
    HasDerivAt (expConj K A) (expConj K (K * A - A * K) t) t := by
  unfold expConj
  apply (((hasDerivAt_exp_smul_const K t).mul_const A).mul
    (hasDerivAt_exp_smul_const' (-K) t)).congr_deriv
  simp only [mul_assoc, neg_mul, mul_neg, mul_add, add_mul, sub_eq_add_neg]

/-- The Heisenberg equation for a bounded generator. -/
theorem hasDerivAt_expConj_commutator (K A : B) (t : ℝ) :
    HasDerivAt (expConj K A) (K * expConj K A t - expConj K A t * K) t := by
  unfold expConj
  apply (((hasDerivAt_exp_smul_const' K t).mul_const A).mul
    (hasDerivAt_exp_smul_const (-K) t)).congr_deriv
  simp only [mul_assoc, mul_neg, sub_eq_add_neg]

/-- An eigenoperator of the commutator evolves by a scalar exponential. -/
theorem expConj_eq_smul_of_commutator (K A : B) (q t : ℝ)
    (h : K * A - A * K = q • A) :
    expConj K A t = exp (t • q) • A := by
  have hd (s : ℝ) : HasDerivAt (expConj K A) (q • expConj K A s) s := by
    simpa only [h, expConj, mul_smul_comm, smul_mul_assoc] using hasDerivAt_expConj K A s
  simpa [expConj] using eq_exp_smul_initial_of_hasDerivAt q (expConj K A) hd t

end Conjugation

end NormedSpace

namespace Real

/-- A stable scalar mode with forcing bounded by `C` has a decaying initial
layer and an error bounded by `C / d`. Only forward-time bounds and a
positive damping rate are needed. -/
theorem abs_le_exp_decay_add_of_hasDerivAt
    (y f : ℝ → ℝ) {d C t : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (hy : ∀ s, 0 ≤ s → HasDerivAt y (-d * y s + f s) s)
    (hf : ∀ s, 0 ≤ s → |f s| ≤ C) :
    |y t| ≤ exp (-(d * t)) * |y 0| + (C / d) * (1 - exp (-(d * t))) := by
  have upper (u g : ℝ → ℝ)
      (hu : ∀ s, 0 ≤ s → HasDerivAt u (-d * u s + g s) s)
      (hg : ∀ s, 0 ≤ s → g s ≤ C) :
      u t ≤ exp (-(d * t)) * u 0 + (C / d) * (1 - exp (-(d * t))) := by
    let G (s : ℝ) := exp (d * s) * (u s - C / d)
    have hG (s : ℝ) (hs : 0 ≤ s) :
        HasDerivAt G (exp (d * s) * (g s - C)) s := by
      have h := (((hasDerivAt_id s).const_mul d).exp).mul ((hu s hs).sub_const (C / d))
      apply h.congr_deriv
      simp only [id_eq, mul_one]
      field_simp
      ring
    have hanti : AntitoneOn G (Set.Ici 0) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
        (f' := fun s => exp (d * s) * (g s - C))
      · intro s hs
        exact (hG s hs).continuousAt.continuousWithinAt
      · intro s hs
        exact (hG s (interior_subset hs)).hasDerivWithinAt
      · intro s hs
        exact mul_nonpos_of_nonneg_of_nonpos (exp_nonneg _) (sub_nonpos.mpr (hg s (interior_subset hs)))
    have h : exp (d * t) * (u t - C / d) ≤ u 0 - C / d := by
      simpa only [G, mul_zero, exp_zero, one_mul] using
        hanti (Set.self_mem_Ici (a := (0 : ℝ))) (show t ∈ Set.Ici 0 from ht) ht
    have hh := mul_le_mul_of_nonneg_left h (exp_nonneg (-(d * t)))
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hh
    nlinarith only [hh]
  have hpos := upper y f hy (fun s hs => (le_abs_self _).trans (hf s hs))
  have hneg := upper (fun s => -y s) (fun s => -f s)
    (fun s hs => ((hy s hs).neg).congr_deriv (by ring))
    (fun s hs => (neg_le_abs _).trans (hf s hs))
  rw [abs_le]
  constructor
  · have h := mul_le_mul_of_nonneg_left (neg_le_abs (y 0)) (exp_nonneg (-(d * t)))
    linarith only [hneg, h]
  · have h := mul_le_mul_of_nonneg_left (le_abs_self (y 0)) (exp_nonneg (-(d * t)))
    linarith only [hpos, h]

end Real
