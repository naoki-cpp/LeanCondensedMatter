import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Analysis.Calculus.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import LeanCondensedMatter.Math.Combinatorics.Order.Finite
import LeanCondensedMatter.Math.Combinatorics.Shuffle.Binary
import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Measurable ordered-simplex product split and binary shuffle

For measurable locally bounded ordered-simplex integrands, exposed boundary terms are interval
integrable on finite intervals. Their indefinite Bochner integrals are
therefore absolutely continuous, and Banach-valued Lebesgue differentiation supplies the a.e.
derivatives needed for the fundamental theorem of calculus. These facts yield the
positive-dimensional product split without imposing a false global-continuity hypothesis.
The binary shuffle sum follows by splitting on the block that supplies the outermost time.
-/

namespace intervalIntegral

open Filter MeasureTheory

/-- The product rule only requires integrability of the two outer boundary functions. -/
theorem orderedSimplexIntegral_succ_mul_succ_of_intervalIntegrable
    (m n : ℕ) (β : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (g : (Fin (n + 1) → ℝ) → ℂ)
    (huInt : IntervalIntegrable (fun t => orderedSimplexIntegral m t
      (fun rest => f (Fin.cons t rest))) volume 0 β)
    (hvInt : IntervalIntegrable (fun t => orderedSimplexIntegral n t
      (fun rest => g (Fin.cons t rest))) volume 0 β) :
    orderedSimplexIntegral (m + 1) β f * orderedSimplexIntegral (n + 1) β g =
      ∫ t in (0 : ℝ)..β,
        orderedSimplexIntegral m t (fun rest => f (Fin.cons t rest)) *
            orderedSimplexIntegral (n + 1) t g +
          orderedSimplexIntegral (m + 1) t f *
            orderedSimplexIntegral n t (fun rest => g (Fin.cons t rest)) := by
  let u : ℝ → ℂ := fun t => orderedSimplexIntegral (m + 1) t f
  let v : ℝ → ℂ := fun t => orderedSimplexIntegral (n + 1) t g
  let u' : ℝ → ℂ := fun t =>
    orderedSimplexIntegral m t (fun rest => f (Fin.cons t rest))
  let v' : ℝ → ℂ := fun t =>
    orderedSimplexIntegral n t (fun rest => g (Fin.cons t rest))
  have huAC : AbsolutelyContinuousOnInterval u 0 β :=
    huInt.absolutelyContinuousOnInterval_primitive (c := 0) (by simp)
  have hvAC : AbsolutelyContinuousOnInterval v 0 β :=
    hvInt.absolutelyContinuousOnInterval_primitive (c := 0) (by simp)
  let w : ℝ → ℂ := fun t => u t * v t
  let w' : ℝ → ℂ := fun t => u' t * v t + u t * v' t
  have hwAC : AbsolutelyContinuousOnInterval w 0 β := huAC.smul hvAC
  have huD := huInt.ae_hasDerivAt_of_eq_primitive (F := u) (c := 0) (by simp) (fun _ _ => rfl)
  have hvD := hvInt.ae_hasDerivAt_of_eq_primitive (F := v) (c := 0) (by simp) (fun _ _ => rfl)
  have hwDeriv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) β → HasDerivAt w (w' t) t := by
    filter_upwards [huD, hvD] with t ht hs hmem
    exact (ht hmem).mul (hs hmem)
  have hwInt : IntervalIntegrable w' volume 0 β :=
    (huInt.mul_continuousOn hvAC.continuousOn).add (hvInt.continuousOn_mul huAC.continuousOn)
  have hw0 : w 0 = 0 := by
    have _hzero : IntervalIntegrable u' volume 0 0 := IntervalIntegrable.refl
    change (∫ t in (0 : ℝ)..0, u' t) * v 0 = 0
    rw [intervalIntegral.integral_same, zero_mul]
  change w β = ∫ t in (0 : ℝ)..β, w' t
  rw [hwAC.integral_eq_sub_of_ae_hasDerivAt hwInt hwDeriv, hw0, sub_zero]

end intervalIntegral

namespace Combinatorics

/-- Product of two local integrands after their coordinates are embedded by an ambient slot
shuffle. -/
noncomputable def BinaryShuffle.integrand {m n : ℕ} (shuffle : Set.powersetCard (Fin (m + n)) m)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ)
    (τ : Fin (m + n) → ℝ) : ℂ :=
  f (fun i => τ (BinaryShuffle.sumEquiv shuffle (Sum.inl i))) *
    g (fun j => τ (BinaryShuffle.sumEquiv shuffle (Sum.inr j)))

namespace BinaryShuffle

open intervalIntegral MeasureTheory

/-- Measurable local boundedness is preserved by an ambient binary slot shuffle. -/
private theorem measurableLocallyBounded_binaryShuffleIntegrand {m n : ℕ}
    (shuffle : Set.powersetCard (Fin (m + n)) m)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f) (hg : MeasurableLocallyBounded g) :
    MeasurableLocallyBounded (BinaryShuffle.integrand shuffle f g) :=
  (hf.comp_finCoordinateSelection (fun i => BinaryShuffle.sumEquiv shuffle (Sum.inl i))).mul
    (hg.comp_finCoordinateSelection (fun j => BinaryShuffle.sumEquiv shuffle (Sum.inr j)))

/-- The inner integrand exposed by a left outer shuffle step is the ordered-simplex boundary of the
fixed ambient shuffled product. -/
private theorem orderedSimplexIntegral_consLeft_boundary {m n : ℕ}
    (σ : Set.powersetCard (Fin (m + n)) m) (t : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ) :
    orderedSimplexIntegral (m + n) t
          (integrand σ (fun rest => f (Fin.cons t rest)) g) =
      orderedSimplexIntegral (m + n) t (fun rest =>
        integrand (consLeft σ) f g
          (fun i : Fin (m + 1 + n) =>
            (Fin.cons t rest : Fin ((m + n) + 1) → ℝ)
              (Fin.cast (show m + 1 + n = (m + n) + 1 by lia) i))) := by
  apply orderedSimplexIntegral_congr
  intro rest
  unfold BinaryShuffle.integrand
  apply congrArg₂ (· * ·)
  · apply congrArg f
    funext i
    cases i using Fin.cases <;> simp
  · apply congrArg g
    funext j
    simp

/-- The inner integrand exposed by a right outer shuffle step is the ordered-simplex boundary of the
fixed ambient shuffled product. -/
private theorem orderedSimplexIntegral_consRight_boundary {m n : ℕ}
    (σ : Set.powersetCard (Fin (m + n)) m) (t : ℝ)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin (n + 1) → ℝ) → ℂ) :
    orderedSimplexIntegral (m + n) t
          (integrand σ f (fun rest => g (Fin.cons t rest))) =
      orderedSimplexIntegral (m + n) t (fun rest =>
        integrand (consRight σ) f g
          (fun i : Fin (m + (n + 1)) =>
            (Fin.cons t rest : Fin ((m + n) + 1) → ℝ)
              (Fin.cast (show m + (n + 1) = (m + n) + 1 by lia) i))) := by
  apply orderedSimplexIntegral_congr
  intro rest
  unfold BinaryShuffle.integrand
  apply congrArg₂ (· * ·)
  · apply congrArg f
    funext i
    simp
  · apply congrArg g
    funext j
    cases j using Fin.cases <;> simp

/-- Use a boundary computed in any definitionally or propositionally equal successor arity. -/
private theorem integral_of_boundary {N k : ℕ} (h : N = k + 1)
    {F : (Fin N → ℝ) → ℂ} {v : ℝ → ℂ} (β : ℝ)
    (hv : ∀ t, v t = orderedSimplexIntegral k t (fun rest =>
      F (fun i => (Fin.cons t rest : Fin (k + 1) → ℝ) (Fin.cast h i))))
    (hi : IntervalIntegrable v volume 0 β) :
    orderedSimplexIntegral N β F = ∫ t in (0 : ℝ)..β, v t := by
  have _hboundary : IntervalIntegrable (fun t => orderedSimplexIntegral k t (fun rest =>
      F (fun i => (Fin.cons t rest : Fin (k + 1) → ℝ) (Fin.cast h i)))) volume 0 β :=
    hi.congr (fun t _ => hv t)
  rw [orderedSimplexIntegral_cast h, orderedSimplexIntegral_succ k β
    (fun τ => F (fun i => τ (Fin.cast h i))) _hboundary]
  exact intervalIntegral.integral_congr fun t _ => (hv t).symm

private theorem orderedSimplexIntegral_zero_left {n : ℕ} (σ : Set.powersetCard (Fin (0 + n)) 0)
    (β : ℝ) (f : (Fin 0 → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ) (hg : MeasurableLocallyBounded g) :
    orderedSimplexIntegral (0 + n) β (integrand σ f g) =
      f Fin.elim0 * orderedSimplexIntegral n β g := by
  rw [orderedSimplexIntegral_cast (Nat.zero_add n) β (integrand σ f g)]
  calc
    _ = orderedSimplexIntegral n β (fun τ => f Fin.elim0 * g τ) := by
      apply orderedSimplexIntegral_congr
      intro τ
      unfold BinaryShuffle.integrand
      apply congrArg₂ (· * ·)
      · apply congrArg f
        exact Subsingleton.elim _ _
      · apply congrArg g
        funext j
        exact congrArg τ ((strictMono_inr σ).fin_cast_apply (Nat.zero_add n) j)
    _ = _ := orderedSimplexIntegral_smul n β _ g hg

private theorem orderedSimplexIntegral_zero_right {m : ℕ} (σ : Set.powersetCard (Fin (m + 0)) m)
    (β : ℝ) (f : (Fin m → ℝ) → ℂ) (g : (Fin 0 → ℝ) → ℂ) (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral (m + 0) β (integrand σ f g) =
      orderedSimplexIntegral m β f * g Fin.elim0 := by
  rw [orderedSimplexIntegral_cast (Nat.add_zero m) β (integrand σ f g)]
  calc
    _ = orderedSimplexIntegral m β (fun τ => g Fin.elim0 * f τ) := by
      apply orderedSimplexIntegral_congr
      intro τ
      rw [mul_comm (g Fin.elim0)]
      unfold BinaryShuffle.integrand
      apply congrArg₂ (· * ·)
      · apply congrArg f
        funext i
        exact congrArg τ ((strictMono_inl σ).fin_cast_apply (Nat.add_zero m) i)
      · apply congrArg g
        exact Subsingleton.elim _ _
    _ = _ := (orderedSimplexIntegral_smul m β _ f hf).trans (mul_comm _ _)

/-- The finite sum of explicit binary-shuffle contributions equals the product of the two local
ordered-simplex integrals under measurable local boundedness. -/
theorem sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded :
    ∀ (m n : ℕ) (β : ℝ) (f : (Fin m → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ),
      MeasurableLocallyBounded f → MeasurableLocallyBounded g →
      (∑ σ : Set.powersetCard (Fin (m + n)) m, orderedSimplexIntegral (m + n) β (integrand σ f g)) =
        orderedSimplexIntegral m β f * orderedSimplexIntegral n β g
  | 0, n, β, f, g, _hf, hg => by
      simp only [fun σ => orderedSimplexIntegral_zero_left σ β f g hg,
        Finset.sum_const, Finset.card_univ, card_eq_choose]
      simp
  | m + 1, 0, β, f, g, hf, _hg => by
      simp only [fun σ => orderedSimplexIntegral_zero_right σ β f g hf,
        Finset.sum_const, Finset.card_univ, card_eq_choose]
      simp
  | m + 1, n + 1, β, f, g, hf, hg => by
      rw [← Equiv.sum_comp (outerEquiv m n), Fintype.sum_sum_type]
      dsimp [outerEquiv]
      have hleft := fun t : ℝ =>
        sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          m (n + 1) t (fun rest => f (Fin.cons t rest)) g (hf.finCons t) hg
      have hright := fun t : ℝ =>
        sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          (m + 1) n t f (fun rest => g (Fin.cons t rest)) hf (hg.finCons t)
      have hIntLeft : ∀ σ : Set.powersetCard (Fin (m + (n + 1))) m, IntervalIntegrable (fun t : ℝ =>
          orderedSimplexIntegral (m + (n + 1)) t
          (integrand σ (fun rest => f (Fin.cons t rest)) g)) volume 0 β := by
        intro σ
        simp_rw [orderedSimplexIntegral_consLeft_boundary]
        exact ((measurableLocallyBounded_binaryShuffleIntegrand (consLeft σ) f g hf hg).comp_finCoordinateSelection
          (Fin.cast (by lia))).intervalIntegrable_orderedSimplexIntegral_boundary β
      have hIntRight : ∀ σ : Set.powersetCard (Fin (m + 1 + n)) (m + 1), IntervalIntegrable (fun t : ℝ =>
          orderedSimplexIntegral (m + 1 + n) t
          (integrand σ f (fun rest => g (Fin.cons t rest)))) volume 0 β := by
        intro σ
        simp_rw [orderedSimplexIntegral_consRight_boundary]
        exact ((measurableLocallyBounded_binaryShuffleIntegrand (consRight σ) f g hf hg).comp_finCoordinateSelection
          (Fin.cast (by lia))).intervalIntegrable_orderedSimplexIntegral_boundary β
      have left (σ : Set.powersetCard (Fin (m + (n + 1))) m) := integral_of_boundary (by lia) β
        (fun t => orderedSimplexIntegral_consLeft_boundary σ t f g) (hIntLeft σ)
      have right (σ : Set.powersetCard (Fin (m + 1 + n)) (m + 1)) := integral_of_boundary (by lia) β
        (fun t => orderedSimplexIntegral_consRight_boundary σ t f g) (hIntRight σ)
      simp_rw [left, right]
      rw [orderedSimplexIntegral_succ_mul_succ_of_intervalIntegrable m n β f g
        (hf.intervalIntegrable_orderedSimplexIntegral_boundary β)
        (hg.intervalIntegrable_orderedSimplexIntegral_boundary β)]
      simp_rw [← hleft, ← hright]
      rw [intervalIntegral.integral_add]
      · rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
        · exact fun σ _ => hIntRight σ
        · exact fun σ _ => hIntLeft σ
      · simpa only [Finset.sum_fn] using
          (IntervalIntegrable.sum Finset.univ (fun σ _ => hIntLeft σ))
      · simpa only [Finset.sum_fn] using
          (IntervalIntegrable.sum Finset.univ (fun σ _ => hIntRight σ))

end BinaryShuffle
end Combinatorics
