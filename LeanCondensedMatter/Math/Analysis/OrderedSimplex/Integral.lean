import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Order.Fin.Tuple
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

For finite chamber selections, global measurability and boundedness on compact sets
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

theorem orderedSimplexIntegral_succ (n : ℕ) (β : ℝ) (f : (Fin (n + 1) → ℝ) → ℂ)
    (_hi : IntervalIntegrable (fun τ => orderedSimplexIntegral n τ (fun rest => f (Fin.cons τ rest)))
      volume 0 β) :
    orderedSimplexIntegral (n + 1) β f =
      ∫ τ in (0 : ℝ)..β, orderedSimplexIntegral n τ (fun rest => f (Fin.cons τ rest)) := rfl

theorem orderedSimplexIntegral_congr {n : ℕ} {β : ℝ} {f g : (Fin n → ℝ) → ℂ}
    (h : ∀ τ, f τ = g τ) : orderedSimplexIntegral n β f = orderedSimplexIntegral n β g := by
  exact congrArg (orderedSimplexIntegral n β) (funext h)

/-- Changing the presentation of the finite coordinate count only precomposes the integrand with the
corresponding `Fin.cast`. -/
theorem orderedSimplexIntegral_cast {a b : ℕ} (h : a = b) (β : ℝ)
    (F : (Fin a → ℝ) → ℂ) :
    orderedSimplexIntegral a β F =
      orderedSimplexIntegral b β (fun τ => F (fun i => τ (Fin.cast h i))) := by
  subst b
  rfl

/-- On a constant function, the ordered-simplex integral is `βⁿ/n!` times the constant. -/
theorem orderedSimplexIntegral_const (n : ℕ) (β : ℝ) (c : ℂ) :
    orderedSimplexIntegral n β (fun _ => c) = (β ^ n / n.factorial : ℝ) * c := by
  induction n generalizing β with
  | zero => simp
  | succ n ih =>
    have hpow : Continuous (fun τ : ℝ => τ ^ n / n.factorial) :=
      (continuous_id.pow n).div_const _
    have _hi := (Complex.continuous_ofReal.comp hpow).intervalIntegrable (μ := volume) 0 β
    have _hc : IntervalIntegrable (fun τ : ℝ => ((τ ^ n / n.factorial : ℝ) : ℂ) * c) volume 0 β :=
      _hi.mul_const c
    have _hconst : IntervalIntegrable
        (fun τ => orderedSimplexIntegral n τ (fun _ => c)) volume 0 β := by
      simp_rw [ih]
      exact _hc
    rw [orderedSimplexIntegral_succ n β (fun _ => c) _hconst]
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

@[simp]
theorem orderedSimplexIntegral_zero_fun (n : ℕ) (β : ℝ) :
    orderedSimplexIntegral n β (fun _ => (0 : ℂ)) = 0 := by
  rw [orderedSimplexIntegral_const, mul_zero]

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
    have hf' : Continuous (Function.uncurry
        (fun (y : X × ℝ) (rest : Fin n → ℝ) => f y.1 (Fin.cons y.2 rest))) := by
      have hcons : Continuous
          (fun z : (X × ℝ) × (Fin n → ℝ) => Fin.cons z.1.2 z.2 : (X × ℝ) × (Fin n → ℝ) →
            Fin (n + 1) → ℝ) :=
        Continuous.finCons (continuous_snd.comp continuous_fst) continuous_snd
      exact hf.comp ((continuous_fst.comp continuous_fst).prodMk hcons)
    have hF := continuous_orderedSimplexIntegral_of_continuous n Prod.snd
      (fun (y : X × ℝ) (rest : Fin n → ℝ) => f y.1 (Fin.cons y.2 rest)) continuous_snd hf'
    have hi (x : X) : IntervalIntegrable
        (fun t => orderedSimplexIntegral n t (fun rest => f x (Fin.cons t rest))) volume 0 (bound x) :=
      (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 (bound x)
    simp_rw [fun x => orderedSimplexIntegral_succ n (bound x) (f x) (hi x)]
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
  have hi (t : ℝ) := hboundary.intervalIntegrable (μ := volume) 0 t
  simpa only [fun t => orderedSimplexIntegral_succ n t f (hi t)] using
    (hboundary.integral_hasStrictDerivAt 0 β).hasDerivAt

end intervalIntegral

/-! ## Measurable locally bounded integrands -/

namespace intervalIntegral

open MeasureTheory Set

section Regularity

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A measurable function bounded on compact sets. On locally compact Euclidean
domains this is equivalent to measurable local boundedness. -/
abbrev MeasurableLocallyBounded (f : X → ℂ) : Prop :=
  Measurable f ∧ ∀ K : Set X, IsCompact K → Bornology.IsBounded (f '' K)

/-- A measurable selection from finitely many continuous branches is bounded on compacts. -/
theorem measurableLocallyBounded_of_finite_continuous_selection
    {ι : Type*} [Finite ι] (f : X → ℂ) (g : ι → X → ℂ)
    (hf : Measurable f) (hg : ∀ i, Continuous (g i))
    (hselect : ∀ x, ∃ i, f x = g i x) :
    MeasurableLocallyBounded f := by
  refine ⟨hf, fun K hK => ?_⟩
  have hb : Bornology.IsBounded (⋃ i, g i '' K) :=
    Bornology.isBounded_iUnion.mpr fun i => (hK.image (hg i)).isBounded
  refine hb.subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi⟩ := hselect x
  exact mem_iUnion.mpr ⟨i, x, hx, hi.symm⟩

/-- Continuous functions are measurable and bounded on compact sets. -/
theorem Continuous.measurableLocallyBounded [OpensMeasurableSpace X] {f : X → ℂ}
    (hf : Continuous f) : MeasurableLocallyBounded f :=
  ⟨hf.measurable, fun _ hK => (hK.image hf).isBounded⟩

/-- Constants are measurable and bounded on compact sets. -/
theorem measurableLocallyBounded_const (c : ℂ) :
    MeasurableLocallyBounded (fun _ : X => c) :=
  ⟨measurable_const, fun _ _ => (isCompact_singleton (x := c)).isBounded.subset
    (by rintro _ ⟨x, _, rfl⟩; exact rfl)⟩

variable {f g : X → ℂ}

/-- Products preserve measurable local boundedness. -/
theorem MeasurableLocallyBounded.mul (hf : MeasurableLocallyBounded f)
    (hg : MeasurableLocallyBounded g) : MeasurableLocallyBounded (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun K hK => (isBounded_mul (hf.2 K hK) (hg.2 K hK)).subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, mem_image_of_mem _ hx, g x, mem_image_of_mem _ hx, rfl⟩

/-- Sums preserve measurable local boundedness. -/
theorem MeasurableLocallyBounded.add (hf : MeasurableLocallyBounded f)
    (hg : MeasurableLocallyBounded g) : MeasurableLocallyBounded (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun K hK => (isBounded_add (hf.2 K hK) (hg.2 K hK)).subset ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, mem_image_of_mem _ hx, g x, mem_image_of_mem _ hx, rfl⟩

/-- Finite sums preserve measurable local boundedness. -/
theorem MeasurableLocallyBounded.finsetSum {ι : Type*} (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, MeasurableLocallyBounded (f i)) :
    MeasurableLocallyBounded (fun x => ∑ i ∈ s, f i x) := by
  simp_rw [← Finset.sum_apply]
  exact Finset.sum_induction f MeasurableLocallyBounded
    (fun _ _ ha hb => ha.add hb) (measurableLocallyBounded_const (X := X) 0) hf

/-- A finite product of measurably locally bounded integrands is measurably locally bounded. -/
theorem MeasurableLocallyBounded.finsetProd {ι : Type*} (s : Finset ι)
    (f : ι → X → ℂ) (hf : ∀ i ∈ s, MeasurableLocallyBounded (f i)) :
    MeasurableLocallyBounded (fun x => ∏ i ∈ s, f i x) := by
  simp_rw [← Finset.prod_apply]
  exact Finset.prod_induction f MeasurableLocallyBounded
    (fun _ _ ha hb => ha.mul hb) (measurableLocallyBounded_const (X := X) 1) hf

/-- Continuous changes of variables preserve bounds on compact sets. -/
theorem MeasurableLocallyBounded.comp_continuous
    {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    [BorelSpace X] {φ : Y → X} (hf : MeasurableLocallyBounded f) (hφ : Continuous φ) :
    MeasurableLocallyBounded (fun y => f (φ y)) := by
  refine ⟨hf.1.comp hφ.measurable, fun K hK => ?_⟩
  simpa only [Set.image_image] using hf.2 _ (hK.image hφ)

end Regularity

/-- Pulling back along a selection of finite coordinates preserves measurable local boundedness.
The coordinate selection need not be injective. -/
theorem MeasurableLocallyBounded.comp_finCoordinateSelection {m n : ℕ}
    {f : (Fin m → ℝ) → ℂ} (hf : MeasurableLocallyBounded f) (σ : Fin m → Fin n) :
    MeasurableLocallyBounded (fun τ : Fin n → ℝ => f (fun i => τ (σ i))) :=
  hf.comp_continuous (continuous_pi fun i => continuous_apply (σ i))

/-- Fixing one coordinate is a continuous change of variables. -/
theorem MeasurableLocallyBounded.finCons {n : ℕ}
    {f : (Fin (n + 1) → ℝ) → ℂ} (hf : MeasurableLocallyBounded f) (t : ℝ) :
    MeasurableLocallyBounded (fun rest : Fin n → ℝ => f (Fin.cons t rest)) :=
  hf.comp_continuous (Continuous.finCons continuous_const continuous_id)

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

private theorem finCons_mem_Icc {n : ℕ} {R t : ℝ} {rest : Fin n → ℝ}
    (ht : |t| ≤ R) (h : rest ∈ Icc (fun _ => -R) (fun _ => R)) :
    Fin.cons t rest ∈ Icc (fun _ => -R) (fun _ => R) :=
  ⟨fun i => Fin.cases (abs_le.mp ht).1 (fun j => h.1 j) i,
    fun i => Fin.cases (abs_le.mp ht).2 (fun j => h.2 j) i⟩

/-- Integrate a jointly measurable function on a measurable family of finite intervals. -/
private theorem measurable_parametric_intervalIntegral_zero
    {X : Type*} [MeasurableSpace X]
    (bound : X → ℝ) (F : X → ℝ → ℂ)
    (hbound : Measurable bound) (hF : Measurable (Function.uncurry F))
    (hi : ∀ x, IntervalIntegrable (F x) volume 0 (bound x)) :
    Measurable (fun x => ∫ t in (0 : ℝ)..bound x, F x t) := by
  let left (x : X) := (Ioc (0 : ℝ) (bound x)).indicator (F x)
  let right (x : X) := (Ioc (bound x) (0 : ℝ)).indicator (F x)
  have hleftSet : MeasurableSet {p : X × ℝ | p.2 ∈ Ioc (0 : ℝ) (bound p.1)} := by
    simp only [Set.mem_Ioc]
    measurability
  have hrightSet : MeasurableSet {p : X × ℝ | p.2 ∈ Ioc (bound p.1) (0 : ℝ)} := by
    simp only [Set.mem_Ioc]
    measurability
  have hleft : StronglyMeasurable (Function.uncurry left) :=
    (hF.indicator hleftSet).stronglyMeasurable
  have hright : StronglyMeasurable (Function.uncurry right) :=
    (hF.indicator hrightSet).stronglyMeasurable
  have _hl (x : X) : Integrable (left x) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hi x).1
  have _hr (x : X) : Integrable (right x) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hi x).2
  have heq : (fun x => ∫ t in (0 : ℝ)..bound x, F x t) =
      fun x => (∫ t, left x t) - ∫ t, right x t := by
    funext x
    have _hli : IntegrableOn (F x) (Ioc 0 (bound x)) volume := (hi x).1
    have _hri : IntegrableOn (F x) (Ioc (bound x) 0) volume := (hi x).2
    simp only [intervalIntegral, left, right, MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [heq]
  exact ((hleft.integral_prod_right (ν := volume)).sub
    (hright.integral_prod_right (ν := volume))).measurable

/-- Prove joint measurability and the cube bound together. The preceding order supplies
both requirements for integrating each slice at the next order. -/
private theorem measurable_and_bound_orderedSimplexIntegral {X : Type*} [MeasurableSpace X] :
    ∀ (n : ℕ) (bound : X → ℝ) (f : X → (Fin n → ℝ) → ℂ),
      Measurable bound → Measurable (Function.uncurry f) → (∀ x, MeasurableLocallyBounded (f x)) →
      Measurable (fun x => orderedSimplexIntegral n (bound x) (f x)) ∧
      ∀ (x : X) {R C : ℝ}, 0 ≤ C → |bound x| ≤ R →
        (∀ τ ∈ Icc (fun _ => -R) (fun _ => R), ‖f x τ‖ ≤ C) →
        ‖orderedSimplexIntegral n (bound x) (f x)‖ ≤ C * R ^ n
  | 0, _bound, f, _hbound, hf, _hl => by
      constructor
      · have hpair : Measurable (fun x : X => (x, (Fin.elim0 : Fin 0 → ℝ))) := by
          measurability
        exact hf.comp hpair
      · intro x R C _ _ h
        simpa using h Fin.elim0 ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | n + 1, bound, f, hbound, hf, hl => by
      let g := fun y : X × ℝ => fun rest : Fin n → ℝ => f y.1 (Fin.cons y.2 rest)
      have hg : Measurable (Function.uncurry g) := by
        have hmap : Measurable
            (fun z : (X × ℝ) × (Fin n → ℝ) =>
              (z.1.1, (Fin.cons z.1.2 z.2 : Fin (n + 1) → ℝ))) := by
          measurability
        exact hf.comp hmap
      obtain ⟨hinner, hnorm⟩ := measurable_and_bound_orderedSimplexIntegral n Prod.snd g
        measurable_snd hg (fun y => (hl y.1).finCons y.2)
      let F (x : X) (t : ℝ) := orderedSimplexIntegral n t (g (x, t))
      have hF : Measurable (Function.uncurry F) := hinner
      have hslice (x : X) {R C : ℝ} (hC : 0 ≤ C)
          (h : ∀ τ ∈ Icc (fun _ => -R) (fun _ => R), ‖f x τ‖ ≤ C)
          {t : ℝ} (ht : |t| ≤ R) : ‖F x t‖ ≤ C * R ^ n :=
        hnorm (x, t) hC ht fun rest hrest => h _ (finCons_mem_Icc ht hrest)
      have hi (x : X) : IntervalIntegrable (F x) volume 0 (bound x) := by
        obtain ⟨C, hC, h⟩ := ((hl x).2
          (Icc (fun _ => -|bound x|) (fun _ => |bound x|)) isCompact_Icc).exists_pos_norm_le
        have hmeas : Measurable (F x) := hF.comp (measurable_const.prodMk measurable_id)
        have hInt : IntegrableOn (F x) (uIcc 0 (bound x)) := by
          refine IntegrableOn.of_bound isCompact_uIcc.measure_lt_top hmeas.aestronglyMeasurable
            (C * |bound x| ^ n) (ae_restrict_of_forall_mem measurableSet_uIcc ?_)
          intro t ht
          exact hslice x hC.le (fun τ hτ => h _ (mem_image_of_mem _ hτ))
            (by simpa using abs_sub_left_of_mem_uIcc ht)
        exact hInt.intervalIntegrable
      constructor
      · have heq : (fun x => orderedSimplexIntegral (n + 1) (bound x) (f x)) =
            fun x => ∫ t in (0 : ℝ)..bound x, F x t :=
          funext fun x => orderedSimplexIntegral_succ n _ _ (hi x)
        rw [heq]
        exact measurable_parametric_intervalIntegral_zero bound F hbound hF hi
      · intro x R C hC hR h
        rw [orderedSimplexIntegral_succ n _ _ (hi x), pow_succ, ← mul_assoc]
        refine le_trans (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * R ^ n) ?_) ?_
        · intro t ht
          exact hslice x hC h (le_trans
            (by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc ht) : |t| ≤ |bound x|) hR)
        · rw [sub_zero]
          exact mul_le_mul_of_nonneg_left hR (mul_nonneg hC
            (pow_nonneg ((abs_nonneg _).trans hR) _))

/-- Joint measurability and local bounds on each time slice suffice for measurable
dependence on a parameter, with no topology on the parameter space. -/
theorem measurable_orderedSimplexIntegral_of_measurable {X : Type*} [MeasurableSpace X]
    (n : ℕ) (bound : X → ℝ) (f : X → (Fin n → ℝ) → ℂ)
    (hbound : Measurable bound) (hf : Measurable (Function.uncurry f))
    (hl : ∀ x, MeasurableLocallyBounded (f x)) :
    Measurable (fun x => orderedSimplexIntegral n (bound x) (f x)) :=
  (measurable_and_bound_orderedSimplexIntegral n bound f hbound hf hl).1

/-- The recursive boundary is bounded on the closed interval between zero and the endpoint. -/
theorem exists_norm_bound_orderedSimplexIntegral_boundary
    {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℂ} (β : ℝ) (hf : MeasurableLocallyBounded f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Set.uIcc (0 : ℝ) β,
      ‖orderedSimplexIntegral n t (fun rest => f (Fin.cons t rest))‖ ≤ D := by
  obtain ⟨C, hC, hbound⟩ := (hf.2
    (Icc (fun _ => -|β|) (fun _ => |β|)) isCompact_Icc).exists_pos_norm_le
  have hnorm := (measurable_and_bound_orderedSimplexIntegral n id
    (fun t rest => f (Fin.cons t rest)) measurable_id
    (hf.1.comp (Continuous.finCons continuous_fst continuous_snd).measurable) hf.finCons).2
  refine ⟨C * |β| ^ n, mul_nonneg hC.le (pow_nonneg (abs_nonneg β) n), fun t ht => ?_⟩
  have htAbs : |t| ≤ |β| := by simpa using abs_sub_left_of_mem_uIcc ht
  exact hnorm t hC.le htAbs fun rest hrest =>
    hbound _ (mem_image_of_mem _ (finCons_mem_Icc htAbs hrest))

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
        (hf.1.comp (Continuous.finCons continuous_fst continuous_snd).measurable) hf.finCons
  obtain ⟨D, _hD, hNorm⟩ := exists_norm_bound_orderedSimplexIntegral_boundary β hf
  have hIntOn : IntegrableOn H (Set.uIcc (0 : ℝ) β) := by
    exact MeasureTheory.IntegrableOn.of_bound
      isCompact_uIcc.measure_lt_top hMeas.aestronglyMeasurable D
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIcc
        (by simpa [H] using hNorm))
  exact hIntOn.intervalIntegrable

/-- A scalar factors out of a proper iterated integral. -/
theorem orderedSimplexIntegral_smul (n : ℕ) (β : ℝ) (c : ℂ) (f : (Fin n → ℝ) → ℂ)
    (hf : MeasurableLocallyBounded f) :
    orderedSimplexIntegral n β (fun τ => c * f τ) = c * orderedSimplexIntegral n β f := by
  induction n generalizing β with
  | zero => rfl
  | succ n ih =>
    have hi := hf.intervalIntegrable_orderedSimplexIntegral_boundary β
    have hs := ((measurableLocallyBounded_const c).mul hf).intervalIntegrable_orderedSimplexIntegral_boundary β
    have heq (t : ℝ) := ih t (fun rest => f (Fin.cons t rest)) (hf.finCons t)
    have _hc := hi.const_mul c
    rw [orderedSimplexIntegral_succ n β (fun τ => c * f τ) hs, orderedSimplexIntegral_succ n β f hi]
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul]

/-- Agreement on strictly decreasing times outside a null set suffices for nonnegative
`β`. Regularity of the comparison integrand supplies integrability of both boundaries
through their almost-everywhere equality. -/
theorem orderedSimplexIntegral_congr_of_strictAnti {s : Set ℝ} (hs : volume s = 0) :
    ∀ (n : ℕ) (β : ℝ), 0 ≤ β → ∀ f g : (Fin n → ℝ) → ℂ, MeasurableLocallyBounded g →
      (∀ τ : Fin n → ℝ, StrictAnti τ → (∀ i, τ i ∈ Set.Ioo 0 β \ s) → f τ = g τ) →
        orderedSimplexIntegral n β f = orderedSimplexIntegral n β g := by
  have avoid : ∀ᵐ t : ℝ, t ∉ s := by simp [MeasureTheory.ae_iff, hs]
  intro n
  induction n with
  | zero =>
      intro β _ f g _ h
      exact h Fin.elim0 (fun a _ _ => a.elim0) (fun i => i.elim0)
  | succ m ih =>
      intro β hβ f g hg h
      have hne : ∀ᵐ t : ℝ, t ≠ β := by simp [MeasureTheory.ae_iff]
      have heq : (fun t => orderedSimplexIntegral m t (fun r => f (Fin.cons t r)))
          =ᵐ[volume.restrict (Set.uIoc 0 β)]
          (fun t => orderedSimplexIntegral m t (fun r => g (Fin.cons t r))) := by
        filter_upwards [ae_restrict_of_ae avoid, ae_restrict_of_ae hne,
          ae_restrict_mem measurableSet_uIoc] with t ht hne hmem
        rw [Set.uIoc_of_le hβ] at hmem
        have hlt := lt_of_le_of_ne hmem.2 hne
        refine ih t hmem.1.le _ _ (hg.finCons t) fun rest hanti hb => ?_
        refine h (Fin.cons t rest) ((Fin.strictMono_cons (α := ℝᵒᵈ)).2
          ⟨fun j => (hb j).1.2, hanti⟩) fun i => ?_
        cases i using Fin.cases with
        | zero => exact ⟨⟨hmem.1, hlt⟩, ht⟩
        | succ j => exact ⟨⟨(hb j).1.1, (hb j).1.2.trans hlt⟩, (hb j).2⟩
      have hi := hg.intervalIntegrable_orderedSimplexIntegral_boundary β
      have hf := hi.congr_ae heq.symm
      rw [orderedSimplexIntegral_succ m β f hf, orderedSimplexIntegral_succ m β g hi]
      exact integral_congr_ae_restrict heq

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
    -- Index by the actual summands, each of which has the boundary regularity.
    have hi (i : s) : IntervalIntegrable
        (fun t => orderedSimplexIntegral n t (fun rest => f i (Fin.cons t rest))) volume 0 β :=
      (hf i i.property).intervalIntegrable_orderedSimplexIntegral_boundary β
    have heq (t : ℝ) :
        orderedSimplexIntegral n t (fun rest => ∑ i ∈ s, f i (Fin.cons t rest)) =
          ∑ i : s, orderedSimplexIntegral n t (fun rest => f i (Fin.cons t rest)) := by
      rw [ih t (fun i rest => f i (Fin.cons t rest)) (hcons t)]
      exact (Finset.sum_attach s (fun i => orderedSimplexIntegral n t
        (fun rest => f i (Fin.cons t rest)))).symm
    have hsum := (MeasurableLocallyBounded.finsetSum s f hf).intervalIntegrable_orderedSimplexIntegral_boundary β
    have _hint : IntervalIntegrable
        (fun t => ∑ i : s, orderedSimplexIntegral n t (fun rest => f i (Fin.cons t rest))) volume 0 β :=
      hsum.congr (fun t _ => heq t)
    rw [orderedSimplexIntegral_succ n β (fun τ => ∑ i ∈ s, f i τ) hsum]
    simp_rw [heq]
    rw [intervalIntegral.integral_finsetSum (fun i _ => hi i)]
    exact (Finset.sum_congr rfl (fun i _ => (orderedSimplexIntegral_succ n β (f (i : s)) (hi i)).symm)).trans
      (Finset.sum_attach s (fun i => orderedSimplexIntegral (n + 1) β (f i)))

/-- A finite sum commutes with `orderedSimplexIntegral` when every summand is continuous. -/
theorem orderedSimplexIntegral_finsetSum {ι : Type*} (s : Finset ι) (n : ℕ) (β : ℝ)
    (f : ι → (Fin n → ℝ) → ℂ) (hf : ∀ i ∈ s, Continuous (f i)) :
    orderedSimplexIntegral n β (fun τ => ∑ i ∈ s, f i τ) =
      ∑ i ∈ s, orderedSimplexIntegral n β (f i) :=
  orderedSimplexIntegral_finsetSum_of_measurableLocallyBounded s n β f
    (fun i hi => Continuous.measurableLocallyBounded (hf i hi))

end intervalIntegral
