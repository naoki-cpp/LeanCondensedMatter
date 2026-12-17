import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

set_option linter.style.header false

/-!
# Ordered-simplex integrals and integrand regularity

This module defines a `ℂ`-valued iterated integral recursively through `intervalIntegral`. For
`0 ≤ β`, it is the iterated integral over the ordered simplex
`0 ≤ τₙ₋₁ ≤ ⋯ ≤ τ₁ ≤ τ₀ ≤ β`. For arbitrary real `β`, including negative values,
`intervalIntegral` supplies the corresponding recursively oriented extension rather than an integral
over that simplex as a subset of `ℝⁿ`. In particular, `orderedSimplexIntegral_const` gives `βⁿ/n!`
for every real `β`, which is a simplex volume only when `0 ≤ β`.

Coordinate `0` is the latest and outermost time: the recursion integrates it over `[0, β]` and then
recurses on the remaining coordinates with the current outer time as their bound. The module also
provides joint continuity and joint measurability when the bound and integrand vary with a
parameter, endpoint differentiation for continuous integrands, and finite-sum linearity under an
explicit continuity hypothesis on each summand.

For finite chamber selections, global measurability and boundedness on centered cubes
suffice instead of continuity. This regularity is stable under coordinate selections and
finite products, and ensures interval integrability of recursively exposed boundaries.
-/

namespace intervalIntegral

open MeasureTheory

/-- The iterated integral over the ordered simplex `0 ≤ τₙ₋₁ ≤ ⋯ ≤ τ₁ ≤ τ₀ ≤ β` for `0 ≤ β`
(vacuously `f Fin.elim0` at `n = 0`, the empty simplex); for arbitrary `β : ℝ`, the corresponding
recursively oriented interval-integral extension. Coordinate `0` is the latest/outermost time: the
recursion integrates the outermost coordinate `τ` over `[0, β]`, then recurses into the remaining
`n` coordinates over `[0, τ]`. -/
noncomputable def orderedSimplexIntegral :
    (n : ℕ) → ℝ → ((Fin n → ℝ) → ℂ) → ℂ
  | 0, _β, f => f Fin.elim0
  | n + 1, β, f =>
      ∫ τ in (0 : ℝ)..β, orderedSimplexIntegral n τ (fun rest => f (Fin.cons τ rest))

@[simp]
theorem orderedSimplexIntegral_zero (β : ℝ) (f : (Fin 0 → ℝ) → ℂ) :
    orderedSimplexIntegral 0 β f = f Fin.elim0 := rfl

theorem orderedSimplexIntegral_succ (n : ℕ) (β : ℝ) (f : (Fin (n + 1) → ℝ) → ℂ) :
    orderedSimplexIntegral (n + 1) β f =
      ∫ τ in (0 : ℝ)..β, orderedSimplexIntegral n τ (fun rest => f (Fin.cons τ rest)) := rfl

theorem orderedSimplexIntegral_congr {n : ℕ} {β : ℝ} {f g : (Fin n → ℝ) → ℂ}
    (h : ∀ τ, f τ = g τ) : orderedSimplexIntegral n β f = orderedSimplexIntegral n β g := by
  induction n generalizing β with
  | zero => simp [h]
  | succ n ih =>
    rw [orderedSimplexIntegral_succ, orderedSimplexIntegral_succ]
    exact intervalIntegral.integral_congr fun τ _ => ih fun rest => h (Fin.cons τ rest)

/-- Changing the presentation of the finite coordinate count only precomposes the integrand with the
corresponding `Fin.cast`. -/
theorem orderedSimplexIntegral_cast {a b : ℕ} (h : a = b) (β : ℝ)
    (F : (Fin a → ℝ) → ℂ) :
    orderedSimplexIntegral a β F =
      orderedSimplexIntegral b β (fun τ => F (fun i => τ (Fin.cast h i))) := by
  subst b
  rfl

@[simp]
theorem orderedSimplexIntegral_zero_fun (n : ℕ) (β : ℝ) :
    orderedSimplexIntegral n β (fun _ => (0 : ℂ)) = 0 := by
  induction n generalizing β with
  | zero => rfl
  | succ n ih => simp [orderedSimplexIntegral_succ, ih]

theorem orderedSimplexIntegral_smul (n : ℕ) (β : ℝ) (c : ℂ) (f : (Fin n → ℝ) → ℂ) :
    orderedSimplexIntegral n β (fun τ => c * f τ) = c * orderedSimplexIntegral n β f := by
  induction n generalizing β with
  | zero => rfl
  | succ n ih =>
    rw [orderedSimplexIntegral_succ, orderedSimplexIntegral_succ]
    simp_rw [ih]
    rw [intervalIntegral.integral_const_mul]

/-- On a constant function, the ordered-simplex integral is `βⁿ/n!` times the constant. -/
theorem orderedSimplexIntegral_const (n : ℕ) (β : ℝ) (c : ℂ) :
    orderedSimplexIntegral n β (fun _ => c) = (β ^ n / n.factorial : ℝ) * c := by
  induction n generalizing β with
  | zero => simp
  | succ n ih =>
    rw [orderedSimplexIntegral_succ]
    simp_rw [ih]
    rw [show (fun τ : ℝ => (τ ^ n / n.factorial : ℝ) * c) =
        fun τ : ℝ => ((τ ^ n / n.factorial : ℝ) : ℂ) * c from rfl,
      intervalIntegral.integral_mul_const]
    rw [show (∫ τ in (0:ℝ)..β, ((τ ^ n / n.factorial : ℝ) : ℂ)) =
        ((∫ τ in (0:ℝ)..β, τ ^ n / n.factorial : ℝ) : ℂ) from by
      rw [← intervalIntegral.integral_ofReal]]
    rw [intervalIntegral.integral_div, integral_pow]
    have hfac : ((n + 1).factorial : ℂ) = (n + 1) * n.factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    have hne1 : ((n : ℂ) + 1) ≠ 0 := by
      simp [Nat.cast_add_one_ne_zero]
    push_cast
    rw [hfac]
    field_simp
    ring

/-- If the upper bound and integrand vary continuously with a parameter `x`, then
`x ↦ orderedSimplexIntegral n (bound x) (f x)` is continuous. -/
theorem continuous_orderedSimplexIntegral_of_continuous {X : Type*} [TopologicalSpace X] :
    ∀ (n : ℕ) (bound : X → ℝ) (f : X → (Fin n → ℝ) → ℂ), Continuous bound →
      Continuous (Function.uncurry f) →
      Continuous (fun x => orderedSimplexIntegral n (bound x) (f x))
  | 0, bound, f, _, hf => by
    simp only [orderedSimplexIntegral_zero]
    exact hf.comp (continuous_id.prodMk continuous_const)
  | n + 1, bound, f, hbound, hf => by
    simp_rw [orderedSimplexIntegral_succ]
    have hf' : Continuous (Function.uncurry
        (fun (y : X × ℝ) (rest : Fin n → ℝ) => f y.1 (Fin.cons y.2 rest))) := by
      have hcons : Continuous
          (fun z : (X × ℝ) × (Fin n → ℝ) => Fin.cons z.1.2 z.2 : (X × ℝ) × (Fin n → ℝ) →
            Fin (n + 1) → ℝ) :=
        Continuous.finCons (continuous_snd.comp continuous_fst) continuous_snd
      exact hf.comp ((continuous_fst.comp continuous_fst).prodMk hcons)
    have hF := continuous_orderedSimplexIntegral_of_continuous n Prod.snd
      (fun (y : X × ℝ) (rest : Fin n → ℝ) => f y.1 (Fin.cons y.2 rest)) continuous_snd hf'
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hF hbound

/-- Fundamental theorem of calculus for an ordered-simplex integral: differentiating in the upper
bound fixes the outermost time coordinate at that bound. -/
theorem hasDerivAt_orderedSimplexIntegral_succ (n : ℕ)
    (f : (Fin (n + 1) → ℝ) → ℂ) (hf : Continuous f) (β : ℝ) :
    HasDerivAt (fun t : ℝ => orderedSimplexIntegral (n + 1) t f)
      (orderedSimplexIntegral n β (fun rest => f (Fin.cons β rest))) β := by
  have hboundary : Continuous (fun t : ℝ =>
      orderedSimplexIntegral n t (fun rest => f (Fin.cons t rest))) :=
    continuous_orderedSimplexIntegral_of_continuous n id
      (fun t rest => f (Fin.cons t rest)) continuous_id
      (hf.comp (Continuous.finCons continuous_fst continuous_snd))
  simpa only [orderedSimplexIntegral_succ] using
    (hboundary.integral_hasStrictDerivAt 0 β).hasDerivAt

/-- A jointly measurable integrand remains measurable after integration from `0` to a measurable
parameter-dependent upper bound. -/
private theorem measurable_parametric_intervalIntegral_zero
    {X : Type*} [MeasurableSpace X]
    (bound : X → ℝ) (F : X → ℝ → ℂ)
    (hbound : Measurable bound) (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x => ∫ t in (0 : ℝ)..bound x, F x t) := by
  let left : X → ℝ → ℂ := fun x t =>
    if t ∈ Set.Ioc (0 : ℝ) (bound x) then F x t else 0
  let right : X → ℝ → ℂ := fun x t =>
    if t ∈ Set.Ioc (bound x) (0 : ℝ) then F x t else 0
  have hleftSet : MeasurableSet
      {p : X × ℝ | p.2 ∈ Set.Ioc (0 : ℝ) (bound p.1)} := by
    simp only [Set.mem_Ioc]
    measurability
  have hrightSet : MeasurableSet
      {p : X × ℝ | p.2 ∈ Set.Ioc (bound p.1) (0 : ℝ)} := by
    simp only [Set.mem_Ioc]
    measurability
  have hleft : StronglyMeasurable (Function.uncurry left) := by
    exact (hF.ite hleftSet measurable_const).stronglyMeasurable
  have hright : StronglyMeasurable (Function.uncurry right) := by
    exact (hF.ite hrightSet measurable_const).stronglyMeasurable
  have hleftInt := hleft.integral_prod_right (ν := volume)
  have hrightInt := hright.integral_prod_right (ν := volume)
  have hsub := hleftInt.sub hrightInt
  have heq : (fun x => ∫ t in (0 : ℝ)..bound x, F x t) =
      fun x => (∫ t, left x t) - ∫ t, right x t := by
    funext x
    rw [intervalIntegral]
    apply congrArg₂ (· - ·)
    · rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by simp [left, Set.indicator]
    · rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      apply MeasureTheory.integral_congr_ae
      exact Filter.Eventually.of_forall fun t => by simp [right, Set.indicator]
  rw [heq]
  exact hsub.measurable

/-- Measurable analogue of `continuous_orderedSimplexIntegral_of_continuous`. -/
theorem measurable_orderedSimplexIntegral_of_measurable {X : Type*} [MeasurableSpace X] :
    ∀ (n : ℕ) (bound : X → ℝ) (f : X → (Fin n → ℝ) → ℂ),
      Measurable bound → Measurable (Function.uncurry f) →
      Measurable (fun x => orderedSimplexIntegral n (bound x) (f x))
  | 0, _bound, f, _hbound, hf => by
      have hpair : Measurable
          (fun x : X => (x, (Fin.elim0 : Fin 0 → ℝ))) := by
        measurability
      change Measurable
        (fun x : X => Function.uncurry f (x, (Fin.elim0 : Fin 0 → ℝ)))
      exact hf.comp hpair
  | n + 1, bound, f, hbound, hf => by
      simp_rw [orderedSimplexIntegral_succ]
      have hf' : Measurable (Function.uncurry
          (fun y : X × ℝ => fun rest : Fin n → ℝ => f y.1 (Fin.cons y.2 rest))) := by
        have hmap : Measurable
            (fun z : (X × ℝ) × (Fin n → ℝ) =>
              (z.1.1, (Fin.cons z.1.2 z.2 : Fin (n + 1) → ℝ))) := by
          measurability
        exact hf.comp hmap
      have hinner := measurable_orderedSimplexIntegral_of_measurable n Prod.snd
        (fun y : X × ℝ => fun rest => f y.1 (Fin.cons y.2 rest)) measurable_snd hf'
      exact measurable_parametric_intervalIntegral_zero bound
        (fun x t => orderedSimplexIntegral n t (fun rest => f x (Fin.cons t rest)))
        hbound hinner

end intervalIntegral

/-!
# Ordered-simplex integrals only see strictly decreasing time assignments

`orderedSimplexIntegral` is an iterated interval integral, each level ranging over `(0, τ i)`. Its
integrand is therefore only ever evaluated at strictly decreasing assignments, apart from one
endpoint per level, which a one-dimensional interval integral does not see.

So two integrands agreeing on strictly decreasing assignments have equal ordered-simplex integrals.
No measure theory on `Fin n → ℝ` is involved: the coincidence locus is not a positive-codimension
subset to be shown null, it is a single point of each nested interval.

This is what lets the two-point linked-cluster development use relabel covariance, which holds only
at injective interaction-time assignments — and a strictly decreasing assignment is injective.
-/

namespace intervalIntegral

open MeasureTheory

/-- Prepending a value above a strictly decreasing family keeps it strictly decreasing. -/
private theorem strictAnti_cons {m : ℕ} {τ₀ : ℝ} {rest : Fin m → ℝ}
    (hrest : StrictAnti rest) (hb : ∀ i, rest i < τ₀) : StrictAnti (Fin.cons τ₀ rest) := by
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
  · exact absurd hab (lt_irrefl _)
  · simpa using hb j
  · exact absurd hab (Fin.not_lt_zero _)
  · simp only [Fin.cons_succ]
    exact hrest (Fin.succ_lt_succ_iff.mp hab)

/-- **Only strictly decreasing assignments matter.** Two integrands that agree on every strictly
decreasing assignment bounded by `β` have the same ordered-simplex integral. -/
theorem orderedSimplexIntegral_congr_of_strictAnti :
    ∀ (n : ℕ) (β : ℝ), 0 ≤ β → ∀ f g : (Fin n → ℝ) → ℂ,
      (∀ τ : Fin n → ℝ, StrictAnti τ → (∀ i, τ i < β) → f τ = g τ) →
        orderedSimplexIntegral n β f = orderedSimplexIntegral n β g := by
  intro n
  induction n with
  | zero =>
      intro β _ f g h
      exact h Fin.elim0 (fun a _ _ => a.elim0) (fun i => i.elim0)
  | succ m ih =>
      intro β hβ f g h
      rw [orderedSimplexIntegral_succ, orderedSimplexIntegral_succ]
      have hne : ∀ᵐ τ₀ : ℝ, τ₀ ≠ β := by
        rw [MeasureTheory.ae_iff]
        simp
      refine integral_congr_ae ?_
      filter_upwards [hne] with τ₀ hτ₀ hmem
      have hmem' : 0 < τ₀ ∧ τ₀ ≤ β := by
        rw [Set.uIoc_of_le hβ] at hmem
        exact ⟨hmem.1, hmem.2⟩
      have hlt : τ₀ < β := lt_of_le_of_ne hmem'.2 hτ₀
      refine ih τ₀ (le_of_lt hmem'.1) _ _ fun rest hanti hbound => ?_
      refine h (Fin.cons τ₀ rest) (strictAnti_cons hanti hbound) fun i => ?_
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simpa using hlt
      · simpa using lt_trans (hbound j) hlt

end intervalIntegral

/-! ## Measurable locally bounded integrands -/

namespace intervalIntegral

open MeasureTheory Set

/-- The centered coordinate cube of radius `R`.  It is used instead of `[0, β]^n` so that fixing a
coordinate preserves local boundedness even when later bounds have the opposite sign. -/
def orderedSimplexTimeCube (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.Icc (fun _ => -R) (fun _ => R)

/-- Prepending one coordinate sends a smaller centered cube into a larger one whenever the
new coordinate also lies within the larger radius. -/
theorem finCons_mem_orderedSimplexTimeCube {n : ℕ} {R S t : ℝ}
    {rest : Fin n → ℝ} (hRS : R ≤ S) (ht : |t| ≤ S)
    (hrest : rest ∈ orderedSimplexTimeCube n R) :
    Fin.cons t rest ∈ orderedSimplexTimeCube (n + 1) S := by
  rw [orderedSimplexTimeCube, Set.mem_Icc] at hrest ⊢
  constructor
  · intro i
    refine Fin.cases ((neg_le_neg ht).trans (neg_abs_le t)) (fun j => ?_) i
    exact (neg_le_neg hRS).trans (hrest.1 j)
  · intro i
    refine Fin.cases ((le_abs_self t).trans ht) (fun j => ?_) i
    exact (hrest.2 j).trans hRS

/-- A measurable function that is uniformly bounded on every centered coordinate cube. -/
def MeasurableLocallyBounded {n : ℕ} (f : (Fin n → ℝ) → ℂ) : Prop :=
  Measurable f ∧
    ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ orderedSimplexTimeCube n R, ‖f x‖ ≤ C

/-- A globally measurable finite selection from continuous branches is measurably locally bounded. -/
theorem measurableLocallyBounded_of_finite_continuous_selection
    {ι : Type*} [Finite ι] {n : ℕ}
    (f : (Fin n → ℝ) → ℂ) (g : ι → (Fin n → ℝ) → ℂ)
    (hf : Measurable f) (hg : ∀ i, Continuous (g i))
    (hselect : ∀ x, ∃ i, f x = g i x) :
    MeasurableLocallyBounded f := by
  refine ⟨hf, ?_⟩
  intro R _hR
  classical
  letI := Fintype.ofFinite ι
  have hK : IsCompact (orderedSimplexTimeCube n R) := isCompact_Icc
  have hsum : Continuous (fun x => ∑ i : ι, ‖g i x‖) :=
    continuous_finsetSum _ fun i _ => (hg i).norm
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hsum.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := hselect x
  rw [hi]
  exact (Finset.single_le_sum (fun j _ => norm_nonneg (g j x)) (Finset.mem_univ i)).trans
    ((le_abs_self _).trans ((hC x hx).trans (le_max_left _ _)))

/-- Every continuous finite-dimensional ordered-simplex integrand is measurably locally bounded. -/
theorem Continuous.measurableLocallyBounded {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : Continuous f) : MeasurableLocallyBounded f :=
  measurableLocallyBounded_of_finite_continuous_selection
    f (fun _ : Unit => f) hf.measurable (fun _ => hf) (fun _ => ⟨(), rfl⟩)

/-- Constants are measurably locally bounded. -/
theorem measurableLocallyBounded_const {n : ℕ} (c : ℂ) :
    MeasurableLocallyBounded (fun _ : Fin n → ℝ => c) :=
  ⟨measurable_const, fun _ _ => ⟨‖c‖, norm_nonneg c, fun _ _ => le_rfl⟩⟩

/-- Measurable local boundedness is preserved by pointwise multiplication: the product of two
uniform cube bounds bounds the product. -/
theorem MeasurableLocallyBounded.mul {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : MeasurableLocallyBounded f) (hg : MeasurableLocallyBounded g) :
    MeasurableLocallyBounded (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  intro R hR
  obtain ⟨C, hC0, hC⟩ := hf.2 R hR
  obtain ⟨D, hD0, hD⟩ := hg.2 R hR
  refine ⟨C * D, mul_nonneg hC0 hD0, ?_⟩
  intro x hx
  calc
    ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
    _ ≤ C * D := mul_le_mul (hC x hx) (hD x hx) (norm_nonneg _) hC0

/-- Measurable local boundedness is preserved by addition. -/
theorem MeasurableLocallyBounded.add {n : ℕ} {f g : (Fin n → ℝ) → ℂ}
    (hf : MeasurableLocallyBounded f) (hg : MeasurableLocallyBounded g) :
    MeasurableLocallyBounded (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro R hR
  obtain ⟨C, hC0, hC⟩ := hf.2 R hR
  obtain ⟨D, hD0, hD⟩ := hg.2 R hR
  exact ⟨C + D, add_nonneg hC0 hD0, fun x hx =>
    (norm_add_le _ _).trans (add_le_add (hC x hx) (hD x hx))⟩

/-- Finite sums preserve measurable local boundedness. -/
theorem MeasurableLocallyBounded.finsetSum {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℂ) (hf : ∀ i ∈ s, MeasurableLocallyBounded (f i)) :
    MeasurableLocallyBounded (fun x => ∑ i ∈ s, f i x) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction f MeasurableLocallyBounded
    (fun _ _ ha hb => ha.add hb) (measurableLocallyBounded_const (n := n) 0) hf

/-- A finite product of measurably locally bounded integrands is measurably locally bounded. -/
theorem MeasurableLocallyBounded.finsetProd {ι : Type*} {n : ℕ} (s : Finset ι)
    (f : ι → (Fin n → ℝ) → ℂ) (hf : ∀ i ∈ s, MeasurableLocallyBounded (f i)) :
    MeasurableLocallyBounded (fun x => ∏ i ∈ s, f i x) := by
  simp_rw [← Finset.prod_apply]
  exact Finset.prod_induction f MeasurableLocallyBounded
    (fun _ _ ha hb => ha.mul hb) (measurableLocallyBounded_const (n := n) 1) hf

/-- Pulling back along a selection of finite coordinates preserves measurable local boundedness.
The coordinate selection need not be injective. -/
theorem MeasurableLocallyBounded.comp_finCoordinateSelection {m n : ℕ}
    {f : (Fin m → ℝ) → ℂ} (hf : MeasurableLocallyBounded f) (σ : Fin m → Fin n) :
    MeasurableLocallyBounded (fun τ : Fin n → ℝ => f (fun i => τ (σ i))) := by
  have hσ : Continuous (fun τ : Fin n → ℝ => fun i : Fin m => τ (σ i)) :=
    continuous_pi fun i => continuous_apply (σ i)
  refine ⟨hf.1.comp hσ.measurable, ?_⟩
  intro R hR
  obtain ⟨C, hC0, hC⟩ := hf.2 R hR
  refine ⟨C, hC0, ?_⟩
  intro τ hτ
  apply hC
  rw [orderedSimplexTimeCube, Set.mem_Icc] at hτ ⊢
  exact ⟨fun i => hτ.1 (σ i), fun i => hτ.2 (σ i)⟩

/-- Fixing the outermost finite coordinate preserves measurable local boundedness. -/
theorem MeasurableLocallyBounded.finCons {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℂ} (hf : MeasurableLocallyBounded f) (t : ℝ) :
    MeasurableLocallyBounded (fun rest : Fin n → ℝ => f (Fin.cons t rest)) := by
  refine ⟨hf.1.comp (Continuous.finCons continuous_const continuous_id).measurable, ?_⟩
  intro R hR
  let R' := max R |t|
  have hR' : 0 ≤ R' := le_trans hR (le_max_left _ _)
  obtain ⟨C, hC0, hC⟩ := hf.2 R' hR'
  refine ⟨C, hC0, ?_⟩
  intro rest hrest
  exact hC _ (finCons_mem_orderedSimplexTimeCube
    (le_max_left R |t|) (le_max_right R |t|) hrest)

/-- A selection determined by the strict comparisons of finitely many measurable real
coordinates has measurable preimages of arbitrary sets of selections. Both strict comparisons
are recorded, so ties are included without discarding any exceptional sets. -/
theorem measurableSet_preimage_of_finite_comparisons
    {X ι Y : Type*} [MeasurableSpace X] [Finite ι]
    (time : X → ι → ℝ) (htime : ∀ a, Measurable (fun x => time x a))
    (select : X → Y)
    (hselect : ∀ x y, (∀ a b, time x a < time x b ↔ time y a < time y b) →
      select x = select y) (orders : Set Y) :
    MeasurableSet (select ⁻¹' orders) := by
  classical
  letI := Fintype.ofFinite ι
  let comparisons (x : X) :=
    Finset.univ.filter fun p : ι × ι => time x p.1 < time x p.2
  have hmeas : Measurable comparisons := by
    rw [measurable_finset_iff]
    rintro ⟨a, b⟩
    simpa only [comparisons, Finset.mem_filter, Finset.mem_univ, true_and] using (htime a).lt (htime b)
  let s := select ⁻¹' orders
  have hs : s = comparisons ⁻¹' (comparisons '' s) := by
    ext x
    constructor
    · exact fun h => ⟨x, h, rfl⟩
    · rintro ⟨y, hy, h⟩
      have hc (a b : ι) : time y a < time y b ↔ time x a < time x b := by
        rw [Finset.ext_iff] at h
        simpa only [comparisons, Finset.mem_filter, Finset.mem_univ, true_and] using h (a, b)
      change select x ∈ orders
      rwa [← hselect y x hc]
  change MeasurableSet s
  rw [hs]
  exact hmeas (Set.to_countable _).measurableSet

/-- A measurable finite signature whose branches are continuous and agree with the
integrand on each signature fiber gives measurable local boundedness. -/
theorem measurableLocallyBounded_of_finite_continuous_signature
    {ι : Type*} [Finite ι] {n : ℕ}
    (signature : (Fin n → ℝ) → ι)
    (hFiber : ∀ s : ι,
      MeasurableSet {σ : Fin n → ℝ | signature σ = s})
    (f : (Fin n → ℝ) → ℂ)
    (branch : ι → (Fin n → ℝ) → ℂ)
    (hContinuous : ∀ s, Continuous (branch s))
    (hSelect : ∀ σ, f σ = branch (signature σ) σ) :
    MeasurableLocallyBounded f := by
  refine measurableLocallyBounded_of_finite_continuous_selection f branch ?_
    hContinuous (fun σ => ⟨signature σ, hSelect σ⟩)
  intro s hs
  have : f ⁻¹' s = ⋃ i, {σ | signature σ = i} ∩ branch i ⁻¹' s := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨signature σ, rfl, hSelect σ ▸ h⟩,
      fun ⟨i, hi, h⟩ => (hSelect σ).symm ▸ (hi.symm ▸ h)⟩
  rw [this]
  exact MeasurableSet.iUnion fun i => (hFiber i).inter ((hContinuous i).measurable hs)

/-- A uniform cube bound controls all recursively oriented integrals with endpoint in the cube. -/
private theorem norm_orderedSimplexIntegral_le_of_cube_bound {R C : ℝ} (hC : 0 ≤ C) :
    ∀ (n : ℕ) (β : ℝ) (f : (Fin n → ℝ) → ℂ), |β| ≤ R →
      (∀ x ∈ orderedSimplexTimeCube n R, ‖f x‖ ≤ C) →
      ‖orderedSimplexIntegral n β f‖ ≤ C * R ^ n
  | 0, _, f, _, hbound => by
      simpa using hbound Fin.elim0 ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, β, f, hβ, hbound => by
      rw [orderedSimplexIntegral_succ, pow_succ, ← mul_assoc]
      refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * R ^ n) ?_) ?_
      · intro t ht
        have htR : |t| ≤ R := le_trans
          (by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht) : |t| ≤ |β|) hβ
        exact norm_orderedSimplexIntegral_le_of_cube_bound hC n t
          (fun rest => f (Fin.cons t rest)) htR fun rest hrest =>
            hbound _ (finCons_mem_orderedSimplexTimeCube le_rfl htR hrest)
      · rw [sub_zero]
        exact mul_le_mul_of_nonneg_left hβ (mul_nonneg hC
          (pow_nonneg ((abs_nonneg β).trans hβ) _))

/-- A measurable locally bounded integrand gives a uniform bound for its recursively exposed
ordered-simplex boundary on every finite oriented interval. -/
theorem MeasurableLocallyBounded.exists_norm_bound_orderedSimplexIntegral_boundary
    {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hf : MeasurableLocallyBounded f)
    (β : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.uIcc (0 : ℝ) β,
      ‖orderedSimplexIntegral n t (fun rest => f (Fin.cons t rest))‖ ≤ D := by
  obtain ⟨C, hC0, hC⟩ := hf.2 |β| (abs_nonneg β)
  refine ⟨C * |β| ^ n, mul_nonneg hC0 (pow_nonneg (abs_nonneg β) n), fun t ht => ?_⟩
  have htAbs : |t| ≤ |β| := by simpa using abs_sub_left_of_mem_uIcc ht
  exact norm_orderedSimplexIntegral_le_of_cube_bound hC0 n t
    (fun rest => f (Fin.cons t rest)) htAbs fun rest hrest =>
      hC _ (finCons_mem_orderedSimplexTimeCube le_rfl htAbs hrest)

/-- The recursively exposed outer boundary of a measurable locally bounded ordered-simplex
integrand is interval integrable on every finite oriented interval. -/
theorem MeasurableLocallyBounded.intervalIntegrable_orderedSimplexIntegral_boundary
    {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (hf : MeasurableLocallyBounded f)
    (β : ℝ) :
    IntervalIntegrable
      (fun t : ℝ => orderedSimplexIntegral n t (fun rest => f (Fin.cons t rest)))
      volume 0 β := by
  let H : ℝ → ℂ := fun t =>
    orderedSimplexIntegral n t (fun rest => f (Fin.cons t rest))
  have hMeas : Measurable H := by
    simpa [H] using
      measurable_orderedSimplexIntegral_of_measurable n id
        (fun t rest => f (Fin.cons t rest)) measurable_id
        (hf.1.comp (Continuous.finCons continuous_fst continuous_snd).measurable)
  obtain ⟨D, _hD, hNorm⟩ := hf.exists_norm_bound_orderedSimplexIntegral_boundary β
  have hIntOn : IntegrableOn H (Set.uIcc (0 : ℝ) β) := by
    exact MeasureTheory.IntegrableOn.of_bound
      isCompact_uIcc.measure_lt_top hMeas.aestronglyMeasurable D
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIcc
        (by simpa [H] using hNorm))
  exact hIntOn.intervalIntegrable

/-- **A finite sum commutes with `orderedSimplexIntegral` under measurable local boundedness.**

The continuity hypothesis of `orderedSimplexIntegral_finsetSum` is unavailable for integrands that
are only chamberwise continuous, which is the situation every mixed-order expansion produces.  Only
interval integrability of each recursively exposed boundary is actually needed, and that is exactly
what `MeasurableLocallyBounded` supplies. -/
theorem orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded {ι : Type*}
    (s : Finset ι) (n : ℕ) (β : ℝ) (f : ι → (Fin n → ℝ) → ℂ)
    (hf : ∀ i ∈ s, MeasurableLocallyBounded (f i)) :
    orderedSimplexIntegral n β (fun τ => ∑ i ∈ s, f i τ) =
      ∑ i ∈ s, orderedSimplexIntegral n β (f i) := by
  induction n generalizing β with
  | zero => simp
  | succ n ih =>
    have hcons : ∀ (t : ℝ), ∀ i ∈ s,
        MeasurableLocallyBounded (fun rest : Fin n → ℝ => f i (Fin.cons t rest)) :=
      fun t i hi => (hf i hi).finCons t
    have heq : ∀ t : ℝ,
        orderedSimplexIntegral n t (fun rest => ∑ i ∈ s, f i (Fin.cons t rest)) =
          ∑ i ∈ s, orderedSimplexIntegral n t (fun rest => f i (Fin.cons t rest)) := fun t =>
      ih t (fun i rest => f i (Fin.cons t rest)) (hcons t)
    rw [orderedSimplexIntegral_succ]
    simp_rw [heq]
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => (orderedSimplexIntegral_succ n β (f i)).symm
    · intro i hi
      exact (hf i hi).intervalIntegrable_orderedSimplexIntegral_boundary β

/-- A finite sum commutes with `orderedSimplexIntegral` when every summand is continuous. -/
theorem orderedSimplexIntegral_finsetSum {ι : Type*} (s : Finset ι) (n : ℕ) (β : ℝ)
    (f : ι → (Fin n → ℝ) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    orderedSimplexIntegral n β (fun τ => ∑ i ∈ s, f i τ) =
      ∑ i ∈ s, orderedSimplexIntegral n β (f i) :=
  orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded s n β f
    (fun i hi => Continuous.measurableLocallyBounded (hf i hi))

end intervalIntegral
