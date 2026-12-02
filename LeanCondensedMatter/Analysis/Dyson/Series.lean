import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Topology.ContinuousMap.Algebra

set_option linter.style.header false

/-!
# Bounded Dyson series and convergence

The bounded Dyson expansion is
parameterized only by a complete complex normed algebra and therefore does not depend on a finite
basis, Fock space, Gibbs state, or KMS structure.

The recursive coefficients use the sign convention

`D₀(τ) = 1`, `Dₙ₊₁(τ) = -∫₀ᵗ V(σ) Dₙ(σ) dσ`.

The coupling-weighted terms, total series, and factorial scalar majorant are accompanied
by convergence estimates and first variation under explicit bounded-interaction hypotheses.
The identity bound `‖1‖ ≤ 1` includes trivial operator algebras and does not require
`NormOneClass`. The Volterra equation is treated separately.
-/

namespace Dyson

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The signed ordered Dyson coefficient for an arbitrary finite sequence of
time-dependent operator families. Coordinate zero is the latest time. -/
noncomputable def mixedCoeff : (n : ℕ) → (Fin n → ℝ → A) → ℝ → A
  | 0, _, _ => 1
  | n + 1, F, τ => - ∫ σ in (0 : ℝ)..τ, F 0 σ *
      mixedCoeff n (fun i => F i.succ) σ

/-- The ordinary Dyson coefficient is the diagonal specialization of the
mixed ordered coefficient. -/
noncomputable def coeff (V : ℝ → A) (n : ℕ) (τ : ℝ) : A :=
  mixedCoeff n (fun _ => V) τ

omit [CompleteSpace A] in
@[simp]
theorem coeff_zero (V : ℝ → A) (τ : ℝ) : coeff V 0 τ = 1 := rfl

omit [CompleteSpace A] in
/-- The defining successor recursion for generic Dyson coefficients. -/
theorem coeff_succ (V : ℝ → A) (n : ℕ) (τ : ℝ) :
    coeff V (n + 1) τ = - ∫ σ in (0 : ℝ)..τ, V σ * coeff V n σ := rfl

omit [CompleteSpace A] in
/-- The first generic Dyson coefficient is the negative integral of the interaction. -/
theorem coeff_one (V : ℝ → A) (τ : ℝ) :
    coeff V 1 τ = -∫ σ in (0 : ℝ)..τ, V σ := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, coeff_succ]
  simp

omit [CompleteSpace A] in
/-- At the initial time, only the zeroth Dyson coefficient survives. -/
@[simp]
theorem coeff_at_zero (V : ℝ → A) (n : ℕ) :
    coeff V n 0 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ]

omit [CompleteSpace A] in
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

/-- The `n`th perturbatively weighted Dyson coefficient. -/
noncomputable def term (V : ℝ → A) (lam : ℂ) (τ : ℝ) (n : ℕ) : A :=
  lam ^ n • coeff V n τ

omit [CompleteSpace A] in
@[simp]
theorem term_zero (V : ℝ → A) (lam : ℂ) (τ : ℝ) : term V lam τ 0 = 1 := by
  simp [term]

omit [CompleteSpace A] in
/-- The first weighted Dyson term. -/
theorem term_one (V : ℝ → A) (lam : ℂ) (τ : ℝ) :
    term V lam τ 1 = (-lam) • ∫ σ in (0 : ℝ)..τ, V σ := by
  simp [term, coeff_one]

omit [CompleteSpace A] in
/-- At the initial time, all positive-order weighted coefficients vanish. -/
@[simp]
theorem term_at_zero (V : ℝ → A) (lam : ℂ) (n : ℕ) :
    term V lam 0 n = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst n
    simp [term]
  · simp [term, coeff_at_zero, hn]

/-- The formal norm-topological Dyson evolution, defined as the `tsum` of weighted coefficients. -/
noncomputable def evolution (V : ℝ → A) (lam : ℂ) (τ : ℝ) : A :=
  ∑' n : ℕ, term V lam τ n

omit [CompleteSpace A] in
/-- The generic Dyson evolution starts at the algebra unit. -/
@[simp]
theorem evolution_zero (V : ℝ → A) (lam : ℂ) : evolution V lam 0 = 1 := by
  rw [evolution, tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term, coeff_at_zero, hn]

omit [CompleteSpace A] in
/-- The generic Dyson evolution is the algebra unit at zero scalar coupling. -/
@[simp]
theorem evolution_zero_coupling (V : ℝ → A) (τ : ℝ) : evolution V 0 τ = 1 := by
  rw [evolution, tsum_eq_single 0]
  · simp [term]
  · intro n hn
    simp [term, hn]

omit [CompleteSpace A] in
/-- Simultaneously reversing the interaction and scalar coupling leaves the Dyson evolution
unchanged. -/
theorem evolution_neg_neg (V : ℝ → A) (lam : ℂ) (τ : ℝ) :
    evolution (fun σ => -V σ) (-lam) τ = evolution V lam τ := by
  rw [evolution, evolution]
  apply tsum_congr
  intro n
  rw [term, term, coeff_neg, smul_smul]
  congr 1
  rw [← mul_pow]
  simp

/-- The scalar exponential-series majorant `(M τ)ⁿ / n!`. -/
noncomputable def majorant (M τ : ℝ) (n : ℕ) : ℝ :=
  (n.factorial : ℝ)⁻¹ * (M * τ) ^ n

@[simp]
theorem majorant_zero (M τ : ℝ) : majorant M τ 0 = 1 := by
  simp [majorant]

/-- The Dyson majorant is nonnegative for nonnegative `M` and `τ`. -/
theorem majorant_nonneg {M τ : ℝ} (hM : 0 ≤ M) (hτ : 0 ≤ τ) (n : ℕ) :
    0 ≤ majorant M τ n := by
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
    (pow_nonneg (mul_nonneg hM hτ) n)

/-- Integrating one more bounded interaction factor advances the factorial majorant by one order. -/
theorem integral_mul_majorant (M τ : ℝ) (n : ℕ) :
    ∫ σ in (0 : ℝ)..τ, M * majorant M σ n = majorant M τ (n + 1) := by
  have hfun : (fun σ : ℝ => M * majorant M σ n) =
      fun σ : ℝ => ((n.factorial : ℝ)⁻¹ * M ^ (n + 1)) * σ ^ n := by
    funext σ
    simp only [majorant, mul_pow]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, majorant,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  field_simp [Nat.factorial_ne_zero]

/-- The scalar factorial majorant is summable for every real `M` and `τ`. -/
theorem summable_majorant (M τ : ℝ) : Summable (majorant M τ) := by
  refine (Real.summable_pow_div_factorial (M * τ)).congr ?_
  intro n
  simp [majorant, div_eq_mul_inv, mul_comm]

/-- The factorial majorant is monotone in nonnegative time. -/
theorem majorant_mono_time {M τ β : ℝ} (hM : 0 ≤ M)
    (hτ : 0 ≤ τ) (hτβ : τ ≤ β) (n : ℕ) :
    majorant M τ n ≤ majorant M β n := by
  unfold majorant
  gcongr

end
end Dyson

/-! ## Bounds, convergence and first variation -/

namespace Dyson

open Set

variable {A : Type*} [NormedRing A]

/-- Quantitative hypotheses for a bounded Dyson interaction on `[0, β]`.

The weak identity estimate `‖1‖ ≤ 1` is stored explicitly rather than requiring `NormOneClass`. -/
structure BoundedInteraction (V : ℝ → A) (β M : ℝ) : Prop where
  norm_one_le : ‖(1 : A)‖ ≤ 1
  bound_nonneg : 0 ≤ M
  interaction_norm_le : ∀ t ∈ Icc (0 : ℝ) β, ‖V t‖ ≤ M

/-- A bounded Dyson interaction together with the global continuity used by the Volterra theory. -/
structure ContinuousBoundedInteraction (V : ℝ → A) (β M : ℝ) : Prop
    extends BoundedInteraction V β M where
  interaction_continuous : Continuous V

/-- A continuous interaction on a nonnegative compact interval admits a uniform nonnegative bound.

The weak identity estimate is supplied explicitly so this does not require a stronger norm
typeclass. -/
theorem exists_continuousBoundedInteraction (V : ℝ → A) {β : ℝ}
    (hβ : 0 ≤ β) (hV : Continuous V) (hOne : ‖(1 : A)‖ ≤ 1) :
    ∃ M : ℝ, ContinuousBoundedInteraction V β M := by
  have hcont : Continuous (fun t : ℝ => ‖V t‖) := continuous_norm.comp hV
  obtain ⟨tmax, htmax, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hβ) hcont.continuousOn
  exact ⟨‖V tmax‖,
    { toBoundedInteraction :=
        { norm_one_le := hOne
          bound_nonneg := norm_nonneg _
          interaction_norm_le := fun t ht => hmax ht }
      interaction_continuous := hV }⟩

end Dyson

namespace Dyson

open Set

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The signed primitive is linear on continuous operator-valued functions. -/
private def negativePrimitive : C(ℝ, A) →ₗ[ℂ] C(ℝ, A) where
  toFun f := ⟨fun t => -∫ s in (0 : ℝ)..t, f s,
    (intervalIntegral.differentiable_integral_of_continuous (a := 0)
      f.continuous).continuous.neg⟩
  map_add' f g := by
    ext t
    change -(∫ s in (0 : ℝ)..t, f s + g s) =
      -(∫ s in (0 : ℝ)..t, f s) + -(∫ s in (0 : ℝ)..t, g s)
    rw [intervalIntegral.integral_add (f.continuous.intervalIntegrable 0 t)
      (g.continuous.intervalIntegrable 0 t), neg_add]
  map_smul' c f := by
    ext t
    change -(∫ s in (0 : ℝ)..t, c • f s) =
      c • -(∫ s in (0 : ℝ)..t, f s)
    rw [intervalIntegral.integral_smul, smul_neg]

/-- The ordered Dyson coefficient is multilinear on the continuous
operator families, with values in continuous time-dependent operators.
Recursion is composition of a linear primitive with left multiplication
and the lower-order multilinear map. -/
def mixedCoeffMultilinear : (n : ℕ) →
    MultilinearMap ℂ (fun _ : Fin n => C(ℝ, A)) C(ℝ, A)
  | 0 => MultilinearMap.constOfIsEmpty ℂ _ 1
  | n + 1 =>
      ({ toFun := fun x => negativePrimitive.compMultilinearMap
          (((LinearMap.mul ℂ C(ℝ, A)) x).compMultilinearMap
            (mixedCoeffMultilinear n))
         map_add' := fun x y => by
           simp only [map_add, LinearMap.add_compMultilinearMap,
             LinearMap.compMultilinearMap_add]
         map_smul' := fun c x => by
           simp only [map_smul, LinearMap.smul_compMultilinearMap,
             LinearMap.compMultilinearMap_smul, RingHom.id_apply] } :
        C(ℝ, A) →ₗ[ℂ] MultilinearMap ℂ (fun _ : Fin n => C(ℝ, A)) C(ℝ, A)).uncurryLeft

/-- The bundled multilinear coefficient agrees with the original recursive
coefficient on continuous operator families. -/
theorem mixedCoeffMultilinear_apply (n : ℕ) (F : Fin n → C(ℝ, A)) (τ : ℝ) :
    mixedCoeffMultilinear n F τ = mixedCoeff n (fun i t => F i t) τ := by
  induction n generalizing τ with
  | zero => rfl
  | succ n ih =>
      change -(∫ s in (0 : ℝ)..τ, F 0 s *
        mixedCoeffMultilinear n (fun i => F i.succ) s) =
        -(∫ s in (0 : ℝ)..τ, F 0 s *
          mixedCoeff n (fun i t => F i.succ t) s)
      simp_rw [ih (fun i => F i.succ)]

/-- Continuous operator families have continuous mixed ordered coefficients. -/
theorem continuous_mixedCoeff (n : ℕ) (F : Fin n → ℝ → A)
    (hF : ∀ i, Continuous (F i)) : Continuous (mixedCoeff n F) := by
  let G : Fin n → C(ℝ, A) := fun i => ⟨F i, hF i⟩
  have heq : (fun t => mixedCoeffMultilinear n G t) = mixedCoeff n F := by
    funext t
    exact mixedCoeffMultilinear_apply n G t
  rw [← heq]
  exact (mixedCoeffMultilinear n G).continuous

/-- Continuous interaction families have continuous generic Dyson coefficients. -/
theorem continuous_coeff {V : ℝ → A} (hV : Continuous V) (n : ℕ) :
    Continuous (coeff V n) :=
  continuous_mixedCoeff n (fun _ => V) (fun _ => hV)

/-- The homogeneous Dyson coefficient of a finite linear combination of
continuous operator families is the sum of its ordered source words.
The expansion is the ordinary finite-sum and scalar-product law for
multilinear maps; no commutation of source operators is required. -/
theorem coeff_sum_smul {ι : Type*} [Fintype ι]
    (V : ι → ℝ → A) (hV : ∀ i, Continuous (V i))
    (z : ι → ℂ) (n : ℕ) (τ : ℝ) :
    coeff (fun t => ∑ i, z i • V i t) n τ =
      ∑ w : Fin n → ι, (∏ j, z (w j)) • mixedCoeff n (fun j => V (w j)) τ := by
  classical
  let W : ι → C(ℝ, A) := fun i => ⟨V i, hV i⟩
  let D : MultilinearMap ℂ (fun _ : Fin n => C(ℝ, A)) A :=
    (ContinuousMap.evalCLM ℂ τ).toLinearMap.compMultilinearMap (mixedCoeffMultilinear n)
  have hD (F : Fin n → C(ℝ, A)) :
      D F = mixedCoeff n (fun i t => F i t) τ :=
    mixedCoeffMultilinear_apply n F τ
  calc
    _ = D (fun _ => ∑ i, z i • W i) := by
      rw [hD]
      have heq : (fun (_ : Fin n) (t : ℝ) => (∑ i, z i • W i) t) =
          (fun _ t => ∑ i, z i • V i t) := by
        funext j t
        change ContinuousMap.evalCLM ℂ t (∑ i, z i • W i) = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rfl
      rw [heq] <;> rfl
    _ = ∑ w : Fin n → ι, D (fun j => z (w j) • W (w j)) :=
      D.map_sum (fun _ i => z i • W i)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [D.map_smul_univ, hD] <;> rfl

/-- Perturbatively weighted Dyson coefficients are continuous in time. -/
theorem continuous_term {V : ℝ → A} (hV : Continuous V) (lam : ℂ) (n : ℕ) :
    Continuous (fun τ => term V lam τ n) := by
  exact continuous_const.smul (continuous_coeff hV n)

omit [CompleteSpace A] in
/-- The canonical bounded-interaction hypotheses imply the standard factorial estimate for all
generic Dyson coefficients on `[0, β]`. -/
theorem norm_coeff_le_of_bound {V : ℝ → A} {β M : ℝ}
    (h : BoundedInteraction V β M) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖coeff V n τ‖ ≤ majorant M τ n := by
  induction n generalizing τ with
  | zero => simpa using h.norm_one_le
  | succ n ih =>
      rw [coeff_succ, norm_neg]
      calc
        ‖∫ σ in (0 : ℝ)..τ, V σ * coeff V n σ‖ ≤
            ∫ σ in (0 : ℝ)..τ, M * majorant M σ n := by
          apply intervalIntegral.norm_integral_le_of_norm_le hτ.1
          · refine Filter.Eventually.of_forall fun σ hσ => ?_
            have hσβ : σ ∈ Icc (0 : ℝ) β := ⟨hσ.1.le, hσ.2.trans hτ.2⟩
            calc
              ‖V σ * coeff V n σ‖ ≤ ‖V σ‖ * ‖coeff V n σ‖ := norm_mul_le _ _
              _ ≤ M * majorant M σ n :=
                mul_le_mul (h.interaction_norm_le σ hσβ) (ih hσβ)
                  (norm_nonneg _) h.bound_nonneg
          · have hcont : Continuous (fun σ : ℝ => M * majorant M σ n) := by
              unfold majorant
              fun_prop
            exact hcont.intervalIntegrable 0 τ
        _ = majorant M τ (n + 1) := integral_mul_majorant M τ n

omit [CompleteSpace A] in
/-- The weighted `n`th coefficient is controlled by the factorial majorant with interaction bound
`‖λ‖ M`. -/
theorem norm_term_le_of_bound {V : ℝ → A} {β M : ℝ}
    (h : BoundedInteraction V β M)
    (lam : ℂ) (n : ℕ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖term V lam τ n‖ ≤ majorant (‖lam‖ * M) τ n := by
  calc
    ‖term V lam τ n‖ = ‖lam‖ ^ n * ‖coeff V n τ‖ := by
      rw [term, norm_smul, norm_pow]
    _ ≤ ‖lam‖ ^ n * majorant M τ n :=
      mul_le_mul_of_nonneg_left (norm_coeff_le_of_bound h n hτ)
        (pow_nonneg (norm_nonneg lam) n)
    _ = majorant (‖lam‖ * M) τ n := by
      simp only [majorant]
      ring_nf

/-- The weighted generic Dyson coefficients are summable at each time in a bounded interval. -/
theorem summable_term_of_bound {V : ℝ → A} {β M : ℝ}
    (h : BoundedInteraction V β M)
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    Summable (term V lam τ) := by
  have hnorm : Summable (fun n : ℕ => ‖term V lam τ n‖) :=
    (summable_majorant (‖lam‖ * M) τ).of_nonneg_of_le
      (fun n => norm_nonneg _)
      (fun n => norm_term_le_of_bound h lam n hτ)
  exact hnorm.of_norm

/-- The defining series has sum `evolution` whenever the interaction is uniformly bounded. -/
theorem hasSum_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (h : BoundedInteraction V β M)
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    HasSum (term V lam τ) (evolution V lam τ) := by
  exact (summable_term_of_bound h lam hτ).hasSum

/-- The finite-source ordered-word expansion sums to the ordinary Dyson
evolution of the combined interaction. Convergence is by total degree,
using the existing bounded Dyson estimate for the combined family. -/
theorem hasSum_mixedCoeff {ι : Type*} [Fintype ι]
    (V : ι → ℝ → A) (hV : ∀ i, Continuous (V i)) (z : ι → ℂ)
    {τ : ℝ} (hτ : 0 ≤ τ) (hOne : ‖(1 : A)‖ ≤ 1) :
    HasSum (fun n : ℕ => ∑ w : Fin n → ι,
      (∏ j, z (w j)) • mixedCoeff n (fun j => V (w j)) τ)
      (evolution (fun t => ∑ i, z i • V i t) 1 τ) := by
  have hcontinuous : Continuous (fun t => ∑ i, z i • V i t) :=
    continuous_finsetSum _ fun i _ => continuous_const.smul (hV i)
  obtain ⟨M, hBound⟩ := exists_continuousBoundedInteraction _ hτ hcontinuous hOne
  have hs := hasSum_evolution_of_bound hBound.toBoundedInteraction 1 ⟨hτ, le_rfl⟩
  have heq : term (fun t => ∑ i, z i • V i t) 1 τ =
      fun n => ∑ w : Fin n → ι, (∏ j, z (w j)) • mixedCoeff n (fun j => V (w j)) τ := by
    funext n
    rw [term, one_pow, one_smul, coeff_sum_smul V hV z]
  rw [heq] at hs
  exact hs

/-- On a bounded nonnegative interval, the generic Dyson series converges uniformly in norm. -/
theorem hasSumUniformlyOn_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (h : BoundedInteraction V β M) (lam : ℂ) :
    HasSumUniformlyOn
      (fun n τ => term V lam τ n)
      (fun τ => evolution V lam τ)
      (Icc (0 : ℝ) β) := by
  have hWeighted : 0 ≤ ‖lam‖ * M := mul_nonneg (norm_nonneg lam) h.bound_nonneg
  simpa only [evolution] using
    (HasSumUniformlyOn.of_norm_le_summable
      (f := fun n τ => term V lam τ n)
      (u := majorant (‖lam‖ * M) β)
      (summable_majorant (‖lam‖ * M) β)
      (fun n τ hτ =>
        (norm_term_le_of_bound h lam n hτ).trans
          (majorant_mono_time hWeighted hτ.1 hτ.2 n)))

/-- A continuous bounded interaction family has a continuous Dyson evolution on the compact
nonnegative interval where the uniform bound is available. -/
theorem continuousOn_evolution_of_bound {V : ℝ → A} {β M : ℝ}
    (h : ContinuousBoundedInteraction V β M) (lam : ℂ) :
    ContinuousOn (fun τ => evolution V lam τ) (Icc (0 : ℝ) β) := by
  apply (hasSumUniformlyOn_evolution_of_bound h.toBoundedInteraction lam).tendstoUniformlyOn.continuousOn
  exact (Filter.Eventually.of_forall fun s =>
    (continuous_finsetSum s fun n _ =>
      continuous_term h.interaction_continuous lam n).continuousOn).frequently

end
end Dyson

/-!
## First-variation bounds for generic Dyson evolution

This module isolates the quantitative estimate needed to differentiate the bounded Dyson evolution
with respect to its scalar coupling. After removing the zeroth and first weighted coefficients, the
remaining series starts at order two and is controlled termwise by the shifted factorial majorant.

The theorem remains in the state-independent `Analysis.Dyson` layer. Physical coupling conventions,
Planck's constant, and interaction-picture observables belong to downstream `QuantumTheory`
specializations.
-/

namespace Dyson

open Filter Set
open scoped Topology

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- The part of the bounded Dyson evolution beyond first order is controlled by the corresponding
shifted factorial-majorant series. -/
theorem norm_evolution_sub_one_add_term_one_le_of_bound
    {V : ℝ → A} {β M : ℝ} (h : BoundedInteraction V β M)
    (lam : ℂ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖evolution V lam τ - (1 + term V lam τ 1)‖ ≤
      ∑' n : ℕ, majorant (‖lam‖ * M) τ (n + 2) := by
  have htail :
      HasSum (fun n : ℕ => term V lam τ (n + 2))
        (evolution V lam τ - ∑ n ∈ Finset.range 2, term V lam τ n) :=
    (hasSum_nat_add_iff' 2).2
      (hasSum_evolution_of_bound h lam hτ)
  have hmajorant :
      Summable (fun n : ℕ => majorant (‖lam‖ * M) τ (n + 2)) :=
    (summable_nat_add_iff 2).2 (summable_majorant (‖lam‖ * M) τ)
  have hbound := htail.norm_le_of_bounded hmajorant.hasSum fun n =>
    norm_term_le_of_bound h lam (n + 2) hτ
  simpa [Finset.sum_range_succ] using hbound

/-- On the unit coupling ball, each shifted majorant term factors out two powers of the coupling
norm. -/
theorem majorant_norm_mul_le_sq_mul_majorant
    {r M τ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hM : 0 ≤ M) (hτ : 0 ≤ τ) (n : ℕ) :
    majorant (r * M) τ (n + 2) ≤ r ^ 2 * majorant M τ (n + 2) := by
  have hrn : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
  have hscale :
      0 ≤ (Nat.factorial (n + 2) : ℝ)⁻¹ * (M * τ) ^ (n + 2) := by
    positivity
  unfold majorant
  calc
    (Nat.factorial (n + 2) : ℝ)⁻¹ * ((r * M) * τ) ^ (n + 2) =
        (r ^ n * r ^ 2) *
          ((Nat.factorial (n + 2) : ℝ)⁻¹ * (M * τ) ^ (n + 2)) := by
      rw [show (r * M) * τ = r * (M * τ) by ring, mul_pow, pow_add]
      ring
    _ ≤ (1 * r ^ 2) *
          ((Nat.factorial (n + 2) : ℝ)⁻¹ * (M * τ) ^ (n + 2)) := by
      gcongr
    _ = r ^ 2 *
          ((Nat.factorial (n + 2) : ℝ)⁻¹ * (M * τ) ^ (n + 2)) := by ring

/-- On the unit coupling ball, the complete Dyson remainder beyond first order is quadratic in the
coupling norm, with an explicit coupling-independent factorial tail. -/
theorem norm_evolution_sub_one_add_term_one_le_sq_mul_of_bound
    {V : ℝ → A} {β M : ℝ} (h : BoundedInteraction V β M)
    (lam : ℂ) (hlam : ‖lam‖ ≤ 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) β) :
    ‖evolution V lam τ - (1 + term V lam τ 1)‖ ≤
      ‖lam‖ ^ 2 * ∑' n : ℕ, majorant M τ (n + 2) := by
  refine (norm_evolution_sub_one_add_term_one_le_of_bound h lam hτ).trans ?_
  have hleft : Summable (fun n : ℕ => majorant (‖lam‖ * M) τ (n + 2)) :=
    (summable_nat_add_iff 2).2 (summable_majorant (‖lam‖ * M) τ)
  have hbase : Summable (fun n : ℕ => majorant M τ (n + 2)) :=
    (summable_nat_add_iff 2).2 (summable_majorant M τ)
  have hright : Summable (fun n : ℕ => ‖lam‖ ^ 2 * majorant M τ (n + 2)) :=
    hbase.mul_left _
  calc
    (∑' n : ℕ, majorant (‖lam‖ * M) τ (n + 2)) ≤
        ∑' n : ℕ, ‖lam‖ ^ 2 * majorant M τ (n + 2) :=
      hleft.tsum_le_tsum
        (fun n => majorant_norm_mul_le_sq_mul_majorant
          (norm_nonneg lam) hlam h.bound_nonneg hτ.1 n)
        hright
    _ = ‖lam‖ ^ 2 * ∑' n : ℕ, majorant M τ (n + 2) := by
      rw [tsum_mul_left]

/-- A Dyson evolution whose complex scalar coupling depends linearly on a real parameter is
differentiable at zero. The derivative is the exact first Dyson coefficient multiplied by the
linear coupling constant. -/
theorem hasDerivAt_evolution_linear_coupling_zero_of_bound
    {V : ℝ → A} {β M τ : ℝ} (h : BoundedInteraction V β M)
    (hτ : τ ∈ Icc (0 : ℝ) β) (κ : ℂ) :
    HasDerivAt
      (fun lam : ℝ => evolution V ((lam : ℂ) * κ) τ)
      ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ)
      0 := by
  rw [hasDerivAt_iff_tendsto]
  let C : ℝ := ∑' n : ℕ, majorant M τ (n + 2)
  have habs : Tendsto (fun lam : ℝ => |lam|) (𝓝 0) (𝓝 0) := by
    simpa [Real.norm_eq_abs] using (continuous_norm.tendsto (0 : ℝ))
  have hscaled : Tendsto (fun lam : ℝ => |lam| * ‖κ‖) (𝓝 0) (𝓝 0) := by
    simpa using habs.mul_const ‖κ‖
  have hsmall : ∀ᶠ lam : ℝ in 𝓝 0, |lam| * ‖κ‖ ≤ 1 := by
    have hevent : ∀ᶠ lam : ℝ in 𝓝 0, |lam| * ‖κ‖ < 1 :=
      hscaled (Iio_mem_nhds zero_lt_one)
    filter_upwards [hevent] with lam hlam
    exact hlam.le
  refine squeeze_zero'
    (g := fun lam : ℝ => |lam| * (‖κ‖ ^ 2 * C)) ?_ ?_ ?_
  · exact Filter.Eventually.of_forall fun lam =>
      mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
  · filter_upwards [hsmall] with lam hlam
    have hlam' : ‖((lam : ℂ) * κ)‖ ≤ 1 := by
      simpa using hlam
    have hrem := norm_evolution_sub_one_add_term_one_le_sq_mul_of_bound
      h ((lam : ℂ) * κ) hlam' hτ
    have hscalar : lam • (-κ) = -((lam : ℂ) * κ) := by
      simpa [Algebra.smul_def] using (mul_neg (lam : ℂ) κ)
    have hlin :
        lam • ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ) =
          term V ((lam : ℂ) * κ) τ 1 := by
      rw [term_one]
      calc
        lam • ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ) =
            (lam • (-κ)) • ∫ σ in (0 : ℝ)..τ, V σ :=
          (IsScalarTower.smul_assoc lam (-κ)
            (∫ σ in (0 : ℝ)..τ, V σ)).symm
        _ = (-((lam : ℂ) * κ)) • ∫ σ in (0 : ℝ)..τ, V σ :=
          congrArg (fun z : ℂ => z • ∫ σ in (0 : ℝ)..τ, V σ) hscalar
    have hrem' :
        ‖evolution V ((lam : ℂ) * κ) τ -
            evolution V (((0 : ℝ) : ℂ) * κ) τ -
            lam • ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ)‖ ≤
          (|lam| * ‖κ‖) ^ 2 * C := by
      rw [hlin]
      simpa [C, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hrem
    by_cases hlam0 : lam = 0
    · subst lam
      simp
    · have habs0 : |lam| ≠ 0 := abs_ne_zero.mpr hlam0
      calc
        ‖lam - 0‖⁻¹ *
            ‖evolution V ((lam : ℂ) * κ) τ -
              evolution V (((0 : ℝ) : ℂ) * κ) τ -
              (lam - 0) • ((-κ) • ∫ σ in (0 : ℝ)..τ, V σ)‖ ≤
            |lam|⁻¹ * ((|lam| * ‖κ‖) ^ 2 * C) := by
          simpa [Real.norm_eq_abs] using
            mul_le_mul_of_nonneg_left hrem' (inv_nonneg.mpr (abs_nonneg lam))
        _ = |lam| * (‖κ‖ ^ 2 * C) := by
          field_simp [habs0]
  · simpa using habs.mul_const (‖κ‖ ^ 2 * C)

end
end Dyson
