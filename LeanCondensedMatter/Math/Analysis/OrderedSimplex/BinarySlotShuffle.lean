import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Integral
import LeanCondensedMatter.Math.Analysis.Calculus.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import LeanCondensedMatter.Math.Combinatorics.Shuffle.SlotShuffle
import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Measurable ordered-simplex product split and binary shuffle

For measurable locally bounded ordered-simplex integrands, exposed boundary terms are interval
integrable on finite intervals. Their indefinite Bochner integrals are
therefore absolutely continuous, and Banach-valued Lebesgue differentiation supplies the a.e.
derivatives needed for the fundamental theorem of calculus. These facts yield the
positive-dimensional product split without imposing a false global-continuity hypothesis.
-/

namespace intervalIntegral

open Filter MeasureTheory

/-- Split a product of two positive-dimensional ordered-simplex integrals under measurable local
boundedness, with no global continuity assumption on either raw integrand. -/
theorem orderedSimplexIntegral_succ_mul_succ_of_measurableLocallyBounded
    (m n : ℕ) (β : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (g : (Fin (n + 1) → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f) (hg : MeasurableLocallyBounded g) :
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
  have huInt : IntervalIntegrable u' volume 0 β := by
    simpa [u'] using hf.intervalIntegrable_orderedSimplexIntegral_boundary β
  have hvInt : IntervalIntegrable v' volume 0 β := by
    simpa [v'] using hg.intervalIntegrable_orderedSimplexIntegral_boundary β
  have huAC : AbsolutelyContinuousOnInterval u 0 β := by
    simpa only [u, u', orderedSimplexIntegral_succ] using
      huInt.absolutelyContinuousOnInterval_primitive (c := 0) (by simp)
  have hvAC : AbsolutelyContinuousOnInterval v 0 β := by
    simpa only [v, v', orderedSimplexIntegral_succ] using
      hvInt.absolutelyContinuousOnInterval_primitive (c := 0) (by simp)
  have huDeriv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) β → HasDerivAt u (u' t) t := by
    filter_upwards [huInt.ae_hasDerivAt_integral] with t ht hmem
    have h := ht hmem 0 (by simp)
    simpa [u, u', orderedSimplexIntegral_succ] using h
  have hvDeriv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) β → HasDerivAt v (v' t) t := by
    filter_upwards [hvInt.ae_hasDerivAt_integral] with t ht hmem
    have h := ht hmem 0 (by simp)
    simpa [v, v', orderedSimplexIntegral_succ] using h
  let w : ℝ → ℂ := fun t => u t * v t
  let w' : ℝ → ℂ := fun t => u' t * v t + u t * v' t
  have hwAC : AbsolutelyContinuousOnInterval w 0 β := by
    change AbsolutelyContinuousOnInterval (u • v) 0 β
    exact huAC.smul hvAC
  have hwDeriv : ∀ᵐ t, t ∈ Set.uIcc (0 : ℝ) β → HasDerivAt w (w' t) t := by
    filter_upwards [huDeriv, hvDeriv] with t hut hvt ht
    exact (hut ht).mul (hvt ht)
  have hwInt : IntervalIntegrable w' volume 0 β := by
    have hleft : IntervalIntegrable (fun t => u' t * v t) volume 0 β :=
      huInt.mul_continuousOn hvAC.continuousOn
    have hright : IntervalIntegrable (fun t => u t * v' t) volume 0 β :=
      hvInt.continuousOn_mul huAC.continuousOn
    exact hleft.add hright
  have hFTC := hwAC.integral_eq_sub_of_ae_hasDerivAt hwInt hwDeriv
  have hu0 : u 0 = 0 := by simp [u, orderedSimplexIntegral_succ]
  have hv0 : v 0 = 0 := by simp [v, orderedSimplexIntegral_succ]
  change u β * v β = ∫ t in (0 : ℝ)..β, w' t
  rw [hFTC]
  simp [w, hu0, hv0]

end intervalIntegral

/-!
## Ambient-slot binary-shuffle ordered-simplex integrals

This module defines the shuffled product integrand associated with an order-preserving ambient
`SlotShuffle`, proves the measurable-local-boundedness needed for integration, and
proves directly that the finite ambient shuffle sum equals the product of the two local
ordered-simplex integrals. The proof splits the ordinary ordered-simplex integral directly by the outermost slot of
an ambient shuffle.
-/

namespace Combinatorics

/-- Product of two local integrands after their coordinates are embedded by an ambient slot
shuffle. -/
noncomputable def SlotShuffle.integrand {m n : ℕ} (shuffle : SlotShuffle m n)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ)
    (τ : Fin (m + n) → ℝ) : ℂ :=
  f (fun i => τ (shuffle.slotEquiv (Sum.inl i))) *
    g (fun j => τ (shuffle.slotEquiv (Sum.inr j)))

namespace SlotShuffle

open intervalIntegral MeasureTheory

/-- Measurable local boundedness is preserved by an ambient binary slot shuffle. -/
private theorem measurableLocallyBounded_slotShuffleIntegrand {m n : ℕ}
    (shuffle : SlotShuffle m n)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ)
    (hf : intervalIntegral.MeasurableLocallyBounded f)
    (hg : intervalIntegral.MeasurableLocallyBounded g) :
    intervalIntegral.MeasurableLocallyBounded (shuffle.integrand f g) := by
  exact
    (hf.comp_finCoordinateSelection
      (fun i => shuffle.slotEquiv (Sum.inl i))).mul
      (hg.comp_finCoordinateSelection
        (fun j => shuffle.slotEquiv (Sum.inr j)))

/-- The inner integrand exposed by a left outer shuffle step is the ordered-simplex boundary of the
fixed ambient shuffled product. -/
private theorem orderedSimplexIntegral_consLeft_boundary {m n : ℕ}
    (σ : SlotShuffle m n) (t : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ) :
    orderedSimplexIntegral (m + n) t
          (σ.integrand (fun rest => f (Fin.cons t rest)) g) =
      orderedSimplexIntegral (m + n) t (fun rest =>
        (consLeft σ).integrand f g
          (fun i : Fin (m + 1 + n) =>
            (Fin.cons t rest : Fin ((m + n) + 1) → ℝ)
              (Fin.cast (show m + 1 + n = (m + n) + 1 by lia) i))) := by
  apply orderedSimplexIntegral_congr
  intro rest
  unfold SlotShuffle.integrand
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
    (σ : SlotShuffle m n) (t : ℝ)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin (n + 1) → ℝ) → ℂ) :
    orderedSimplexIntegral (m + n) t
          (σ.integrand f (fun rest => g (Fin.cons t rest))) =
      orderedSimplexIntegral (m + n) t (fun rest =>
        (consRight σ).integrand f g
          (fun i : Fin (m + (n + 1)) =>
            (Fin.cons t rest : Fin ((m + n) + 1) → ℝ)
              (Fin.cast (show m + (n + 1) = (m + n) + 1 by lia) i))) := by
  apply orderedSimplexIntegral_congr
  intro rest
  unfold SlotShuffle.integrand
  apply congrArg₂ (· * ·)
  · apply congrArg f
    funext i
    simp
  · apply congrArg g
    funext j
    cases j using Fin.cases <;> simp

/-- The outer left slot gives the ordinary ordered-simplex boundary integral. -/
private theorem orderedSimplexIntegral_consLeft {m n : ℕ}
    (σ : SlotShuffle m n) (β : ℝ)
    (f : (Fin (m + 1) → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ) :
    orderedSimplexIntegral (m + 1 + n) β ((consLeft σ).integrand f g) =
      ∫ t in (0 : ℝ)..β,
        orderedSimplexIntegral (m + n) t
          (σ.integrand (fun rest => f (Fin.cons t rest)) g) := by
  rw [intervalIntegral.orderedSimplexIntegral_cast
    (show m + 1 + n = (m + n) + 1 by lia), orderedSimplexIntegral_succ]
  exact intervalIntegral.integral_congr fun t _ =>
    (orderedSimplexIntegral_consLeft_boundary σ t f g).symm

/-- The outer right slot gives the ordinary ordered-simplex boundary integral. -/
private theorem orderedSimplexIntegral_consRight {m n : ℕ}
    (σ : SlotShuffle m n) (β : ℝ)
    (f : (Fin m → ℝ) → ℂ) (g : (Fin (n + 1) → ℝ) → ℂ) :
    orderedSimplexIntegral (m + (n + 1)) β ((consRight σ).integrand f g) =
      ∫ t in (0 : ℝ)..β,
        orderedSimplexIntegral (m + n) t
          (σ.integrand f (fun rest => g (Fin.cons t rest))) := by
  rw [intervalIntegral.orderedSimplexIntegral_cast
    (show m + (n + 1) = (m + n) + 1 by lia), orderedSimplexIntegral_succ]
  exact intervalIntegral.integral_congr fun t _ =>
    (orderedSimplexIntegral_consRight_boundary σ t f g).symm

private theorem orderedSimplexIntegral_zero_left {n : ℕ} (σ : SlotShuffle 0 n)
    (β : ℝ) (f : (Fin 0 → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ) :
    orderedSimplexIntegral (0 + n) β (σ.integrand f g) =
      f Fin.elim0 * orderedSimplexIntegral n β g := by
  have hc : (Fin.cast (Nat.zero_add n).symm : Fin n → Fin (0 + n)) =
      fun j => σ.slotEquiv (.inr j) :=
    (Fin.cast_strictMono (Nat.zero_add n).symm).eq_of_fin_range_subset σ.strictMonoRight
      (fun j => ⟨Fin.cast (Nat.zero_add n) (σ.slotEquiv (.inr j)), by simp⟩)
  rw [orderedSimplexIntegral_cast (Nat.zero_add n) β (σ.integrand f g)]
  calc
    _ = orderedSimplexIntegral n β (fun τ => f Fin.elim0 * g τ) := by
      apply orderedSimplexIntegral_congr
      intro τ
      unfold SlotShuffle.integrand
      apply congrArg₂ (· * ·)
      · apply congrArg f
        funext i
        exact Fin.elim0 i
      · apply congrArg g
        funext j
        rw [← congrFun hc j]
        simp
    _ = _ := orderedSimplexIntegral_smul n β _ g

private theorem orderedSimplexIntegral_zero_right {m : ℕ} (σ : SlotShuffle m 0)
    (β : ℝ) (f : (Fin m → ℝ) → ℂ) (g : (Fin 0 → ℝ) → ℂ) :
    orderedSimplexIntegral (m + 0) β (σ.integrand f g) =
      orderedSimplexIntegral m β f * g Fin.elim0 := by
  have hc : (Fin.cast (Nat.add_zero m).symm : Fin m → Fin (m + 0)) =
      fun i => σ.slotEquiv (.inl i) :=
    (Fin.cast_strictMono (Nat.add_zero m).symm).eq_of_fin_range_subset σ.strictMonoLeft
      (fun i => ⟨Fin.cast (Nat.add_zero m) (σ.slotEquiv (.inl i)), by simp⟩)
  rw [orderedSimplexIntegral_cast (Nat.add_zero m) β (σ.integrand f g)]
  calc
    _ = orderedSimplexIntegral m β (fun τ => g Fin.elim0 * f τ) := by
      apply orderedSimplexIntegral_congr
      intro τ
      rw [mul_comm (g Fin.elim0)]
      unfold SlotShuffle.integrand
      apply congrArg₂ (· * ·)
      · apply congrArg f
        funext i
        rw [← congrFun hc i]
        simp
      · apply congrArg g
        funext j
        exact Fin.elim0 j
    _ = _ := (orderedSimplexIntegral_smul m β _ f).trans (mul_comm _ _)

/-- The finite sum of explicit binary-shuffle contributions equals the product of the two local
ordered-simplex integrals under measurable local boundedness. -/
theorem sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded :
    ∀ (m n : ℕ) (β : ℝ) (f : (Fin m → ℝ) → ℂ) (g : (Fin n → ℝ) → ℂ),
      MeasurableLocallyBounded f → MeasurableLocallyBounded g →
      (∑ σ : SlotShuffle m n, orderedSimplexIntegral (m + n) β (σ.integrand f g)) =
        orderedSimplexIntegral m β f * orderedSimplexIntegral n β g
  | 0, n, β, f, g, _hf, _hg => by
      simp [orderedSimplexIntegral_zero_left, card_eq_choose]
  | m + 1, 0, β, f, g, _hf, _hg => by
      simp [orderedSimplexIntegral_zero_right, card_eq_choose]
  | m + 1, n + 1, β, f, g, hf, hg => by
      rw [sum_succ_succ]
      simp_rw [orderedSimplexIntegral_consLeft, orderedSimplexIntegral_consRight]
      have hleft := fun t : ℝ =>
        sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          m (n + 1) t (fun rest => f (Fin.cons t rest)) g (hf.finCons t) hg
      have hright := fun t : ℝ =>
        sum_orderedSimplexIntegral_integrand_eq_mul_of_measurableLocallyBounded
          (m + 1) n t f (fun rest => g (Fin.cons t rest)) hf (hg.finCons t)
      have hIntLeft : ∀ σ : SlotShuffle m (n + 1), IntervalIntegrable (fun t : ℝ =>
          orderedSimplexIntegral (m + (n + 1)) t
          (σ.integrand (fun rest => f (Fin.cons t rest)) g)) volume 0 β := by
        intro σ
        simp_rw [orderedSimplexIntegral_consLeft_boundary]
        exact ((measurableLocallyBounded_slotShuffleIntegrand (consLeft σ) f g hf hg).comp_finCoordinateSelection
          (Fin.cast (by lia))).intervalIntegrable_orderedSimplexIntegral_boundary β
      have hIntRight : ∀ σ : SlotShuffle (m + 1) n, IntervalIntegrable (fun t : ℝ =>
          orderedSimplexIntegral (m + 1 + n) t
          (σ.integrand f (fun rest => g (Fin.cons t rest)))) volume 0 β := by
        intro σ
        simp_rw [orderedSimplexIntegral_consRight_boundary]
        exact ((measurableLocallyBounded_slotShuffleIntegrand (consRight σ) f g hf hg).comp_finCoordinateSelection
          (Fin.cast (by lia))).intervalIntegrable_orderedSimplexIntegral_boundary β
      rw [orderedSimplexIntegral_succ_mul_succ_of_measurableLocallyBounded m n β f g hf hg]
      simp_rw [← hleft, ← hright]
      rw [intervalIntegral.integral_add]
      · rw [intervalIntegral.integral_finsetSum, intervalIntegral.integral_finsetSum]
        · intro σ _
          exact hIntRight σ
        · intro σ _
          exact hIntLeft σ
      · simpa only [Finset.sum_fn] using
          (IntervalIntegrable.sum Finset.univ (fun σ _ => hIntLeft σ))
      · simpa only [Finset.sum_fn] using
          (IntervalIntegrable.sum Finset.univ (fun σ _ => hIntRight σ))

end SlotShuffle
end Combinatorics
