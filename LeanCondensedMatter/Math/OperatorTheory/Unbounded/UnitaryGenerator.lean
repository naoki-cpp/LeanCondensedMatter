import LeanCondensedMatter.Math.Analysis.Calculus.InfinitesimalGenerator
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Generators of strongly continuous unitary groups

The domain of the self-adjoint generator of a one-parameter unitary group
consists of the vectors whose orbits have a strong derivative at zero.
The convention is `U(t) = exp(-i t A)`, so the generator in this file is
`A = i U'(0)`, rather than the skew-adjoint infinitesimal generator.
See Stone's theorem, e.g. Teschl, *Mathematical Methods in Quantum Mechanics*, §5.1.
-/

namespace LinearPMap

noncomputable section

open Complex MeasureTheory Filter Set
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private abbrev unitaryGroupMap
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H)) (t : ℝ) : H →L[ℂ] H :=
  U (Multiplicative.ofAdd t)

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))

private theorem unitaryGroupMap_zero : unitaryGroupMap U 0 = 1 :=
  congrArg Subtype.val U.map_one

private theorem unitaryGroupMap_add (s t : ℝ) :
    unitaryGroupMap U (s + t) = unitaryGroupMap U s * unitaryGroupMap U t :=
  congrArg Subtype.val (U.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t))

private def unitaryGroupGeneratorDomain : Submodule ℂ H where
  carrier := {x | DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t x) 0}
  zero_mem' := by
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t 0) 0
    rw [show (fun t : ℝ => unitaryGroupMap U t 0) = (fun _ : ℝ => (0 : H)) from
      funext fun t => (unitaryGroupMap U t).map_zero]
    exact (hasDerivAt_const (0 : ℝ) (0 : H)).differentiableAt
  add_mem' := by
    intro x y hx hy
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t x) 0 at hx
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t y) 0 at hy
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (x + y)) 0
    rw [show (fun t : ℝ => unitaryGroupMap U t (x + y)) =
      (fun t : ℝ => unitaryGroupMap U t x + unitaryGroupMap U t y) from
        funext fun t => (unitaryGroupMap U t).map_add x y]
    exact (hx.hasDerivAt.add hy.hasDerivAt).differentiableAt
  smul_mem' := by
    intro c x hx
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t x) 0 at hx
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (c • x)) 0
    rw [show (fun t : ℝ => unitaryGroupMap U t (c • x)) =
      (fun t : ℝ => c • unitaryGroupMap U t x) from
        funext fun t => (unitaryGroupMap U t).map_smul c x]
    exact (hx.hasDerivAt.const_smul c).differentiableAt

/-- The self-adjoint-generator convention for a unitary group, on precisely the
strongly differentiable orbits. Strong continuity and self-adjointness are separate
properties, not part of this definition. -/
def unitaryGroupGenerator : H →ₗ.[ℂ] H where
  domain := unitaryGroupGeneratorDomain U
  toFun :=
    { toFun := fun x => I • U.infinitesimalGenerator id (x : H) x.property
      map_add' := by
        intro x y
        have hx : DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (x : H)) 0 :=
          x.property
        have hy : DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (y : H)) 0 :=
          y.property
        change I • deriv (fun t : ℝ => unitaryGroupMap U t ((x : H) + (y : H))) 0 =
          I • deriv (fun t : ℝ => unitaryGroupMap U t (x : H)) 0 +
            I • deriv (fun t : ℝ => unitaryGroupMap U t (y : H)) 0
        rw [show (fun t : ℝ => unitaryGroupMap U t ((x : H) + (y : H))) =
          (fun t : ℝ => unitaryGroupMap U t (x : H) + unitaryGroupMap U t (y : H)) from
            funext fun t => (unitaryGroupMap U t).map_add _ _, deriv_fun_add hx hy, smul_add]
      map_smul' := by
        intro c x
        have hx : DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (x : H)) 0 :=
          x.property
        change I • deriv (fun t : ℝ => unitaryGroupMap U t (c • (x : H))) 0 =
          c • (I • deriv (fun t : ℝ => unitaryGroupMap U t (x : H)) 0)
        rw [show (fun t : ℝ => unitaryGroupMap U t (c • (x : H))) =
          (fun t : ℝ => c • unitaryGroupMap U t (x : H)) from
            funext fun t => (unitaryGroupMap U t).map_smul _ _,
          deriv_fun_const_smul c hx, smul_smul, smul_smul, mul_comm I c] }

/-- The domain is exactly the set of differentiable vectors, not an arbitrarily chosen core. -/
theorem mem_unitaryGroupGenerator_domain_iff (x : H) :
    x ∈ (unitaryGroupGenerator U).domain ↔
      DifferentiableAt ℝ (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) x) 0 :=
  Iff.rfl

/-- The group derivative at zero is the infinitesimal generator in the convention `-i A`. -/
theorem unitaryGroupGenerator_hasDerivAt_zero (x : (unitaryGroupGenerator U).domain) :
    HasDerivAt (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) (x : H))
      ((-I : ℂ) • unitaryGroupGenerator U x) 0 := by
  have hx := (mem_unitaryGroupGenerator_domain_iff U (x : H)).mp x.property
  change HasDerivAt (fun t : ℝ => unitaryGroupMap U t (x : H))
    ((-I : ℂ) • (I • deriv (fun t : ℝ => unitaryGroupMap U t (x : H)) 0)) 0
  simpa [smul_smul] using hx.hasDerivAt

/-- Any partial operator inducing the group derivative on its domain is a restriction
of the exact generator. No continuity or self-adjointness assumption is needed. -/
theorem le_unitaryGroupGenerator_of_hasDerivAt_zero (A : H →ₗ.[ℂ] H)
    (h : ∀ x : A.domain,
      HasDerivAt (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) (x : H))
        ((-I : ℂ) • A x) 0) :
    A ≤ unitaryGroupGenerator U := by
  refine ⟨fun x hx => (mem_unitaryGroupGenerator_domain_iff U x).mpr
    (h ⟨x, hx⟩).differentiableAt, ?_⟩
  intro x y hxy
  have hx := h x
  have hy := unitaryGroupGenerator_hasDerivAt_zero U y
  have hf : (fun t : ℝ => unitaryGroupMap U t (x : H)) =
      (fun t : ℝ => unitaryGroupMap U t (y : H)) := funext fun t => congrArg (unitaryGroupMap U t) hxy
  change HasDerivAt (fun t : ℝ => unitaryGroupMap U t (x : H)) _ 0 at hx
  rw [hf] at hx
  simpa [smul_smul] using congrArg (fun v : H => I • v) (hx.unique hy)

/-- Translating the parameter transports the derivative by the group action. -/
theorem unitaryGroupGenerator_hasDerivAt (x : (unitaryGroupGenerator U).domain) (s : ℝ) :
    HasDerivAt (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) (x : H))
      ((-I : ℂ) • (U (Multiplicative.ofAdd s) : H →L[ℂ] H)
        (unitaryGroupGenerator U x)) s := by
  have hmapped := ((unitaryGroupMap U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (unitaryGroupGenerator_hasDerivAt_zero U x)
  have htranslated : HasDerivAt (fun t : ℝ => unitaryGroupMap U (s + t) (x : H))
      ((-I : ℂ) • unitaryGroupMap U s (unitaryGroupGenerator U x)) 0 := by
    convert hmapped using 1
    · funext t
      rw [unitaryGroupMap_add]
      rfl
    · exact ((unitaryGroupMap U s).map_smul _ _).symm
  have hshift := htranslated.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simpa [Function.comp_def] using hshift

/-- Unitarity makes the self-adjoint-generator convention symmetric on its exact domain.
No continuity or density assumption is required for this statement. -/
theorem unitaryGroupGenerator_isFormalAdjoint :
    (unitaryGroupGenerator U).IsFormalAdjoint (unitaryGroupGenerator U) := by
  intro x y
  have hd := (unitaryGroupGenerator_hasDerivAt_zero U x).inner ℂ
    (unitaryGroupGenerator_hasDerivAt_zero U y)
  simp only [Unitary.inner_map_map] at hd
  have hz := hd.unique (hasDerivAt_const 0 (inner ℂ (x : H) (y : H)))
  have hz' : (-I) * inner ℂ (x : H) (unitaryGroupGenerator U y) +
      I * inner ℂ (unitaryGroupGenerator U x) (y : H) = 0 := by
    simpa [inner_smul_left, inner_smul_right] using hz
  apply mul_left_cancel₀ I_ne_zero
  linear_combination hz'

private theorem unitaryGroupGenerator_translated_hasDerivAt_zero
    (x : (unitaryGroupGenerator U).domain) (s : ℝ) :
    HasDerivAt (fun t : ℝ => unitaryGroupMap U t (unitaryGroupMap U s (x : H)))
      ((-I : ℂ) • unitaryGroupMap U s (unitaryGroupGenerator U x)) 0 := by
  have heq : (fun t : ℝ => unitaryGroupMap U t (unitaryGroupMap U s (x : H))) =
      fun t : ℝ => unitaryGroupMap U s (unitaryGroupMap U t (x : H)) := by
    funext t
    change (unitaryGroupMap U t * unitaryGroupMap U s) (x : H) =
      (unitaryGroupMap U s * unitaryGroupMap U t) (x : H)
    rw [← unitaryGroupMap_add, ← unitaryGroupMap_add, add_comm t s]
  rw [heq]
  have hm := ((unitaryGroupMap U s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (unitaryGroupGenerator_hasDerivAt_zero U x)
  change HasDerivAt (fun t : ℝ => unitaryGroupMap U s (unitaryGroupMap U t (x : H)))
    (unitaryGroupMap U s ((-I : ℂ) • unitaryGroupGenerator U x)) 0 at hm
  rw [(unitaryGroupMap U s).map_smul] at hm
  exact hm

/-- The generator domain is invariant under the group. -/
theorem unitaryGroupGenerator_mem_domain
    (x : (unitaryGroupGenerator U).domain) (s : ℝ) :
    (U (Multiplicative.ofAdd s) : H →L[ℂ] H) (x : H) ∈
      (unitaryGroupGenerator U).domain :=
  (mem_unitaryGroupGenerator_domain_iff U _).mpr
    (unitaryGroupGenerator_translated_hasDerivAt_zero U x s).differentiableAt

/-- The generator commutes with the group on its invariant domain. -/
theorem unitaryGroupGenerator_apply_domain
    (x : (unitaryGroupGenerator U).domain) (s : ℝ) :
    unitaryGroupGenerator U ⟨(U (Multiplicative.ofAdd s) : H →L[ℂ] H) (x : H),
      unitaryGroupGenerator_mem_domain U x s⟩ =
      (U (Multiplicative.ofAdd s) : H →L[ℂ] H) (unitaryGroupGenerator U x) := by
  have h := unitaryGroupGenerator_hasDerivAt_zero U
    ⟨_, unitaryGroupGenerator_mem_domain U x s⟩
  have hh := h.unique (unitaryGroupGenerator_translated_hasDerivAt_zero U x s)
  simpa [smul_smul] using congrArg (fun v : H => I • v) hh

private theorem unitaryGroupMap_inner (t : ℝ) (x y : H) :
    inner ℂ x (unitaryGroupMap U t y) = inner ℂ (unitaryGroupMap U (-t) x) y := by
  calc
    _ = inner ℂ (unitaryGroupMap U t (unitaryGroupMap U (-t) x))
        (unitaryGroupMap U t y) := by
      have h : unitaryGroupMap U t (unitaryGroupMap U (-t) x) = x := by
        change (unitaryGroupMap U t * unitaryGroupMap U (-t)) x = x
        rw [← unitaryGroupMap_add, add_neg_cancel, unitaryGroupMap_zero, one_apply_eq_self]
      rw [h]
    _ = _ := Unitary.inner_map_map (U (Multiplicative.ofAdd t)) _ _

variable (hU : ∀ x : H, Continuous (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) x))

include hU

/-- Integrated orbits are differentiable vectors. This is the standard averaging
argument for density of the generator domain of a strongly continuous group. -/
theorem integral_unitaryGroup_mem_generator_domain (x : H) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, (U (Multiplicative.ofAdd t) : H →L[ℂ] H) x) ∈
      (unitaryGroupGenerator U).domain := by
  let F (t : ℝ) := ∫ r in (0 : ℝ)..t, unitaryGroupMap U r x
  have hcont : Continuous (fun t : ℝ => unitaryGroupMap U t x) := hU x
  have hshift (s : ℝ) :
      unitaryGroupMap U s (F b) = F (s + b) - F s := by
    have hcomp : Continuous (fun t => unitaryGroupMap U s (unitaryGroupMap U t x)) :=
      (unitaryGroupMap U s).continuous.comp hcont
    have _hm := hcomp.intervalIntegrable (μ := volume) 0 b
    have _hs : IntervalIntegrable (fun t => unitaryGroupMap U (s + t) x) volume 0 b :=
      (hcont.comp ((continuous_const (y := s)).add continuous_id)).intervalIntegrable 0 b
    have _hends := hcont.intervalIntegrable (μ := volume) (s + 0) (s + b)
    dsimp only [F]
    rw [← (unitaryGroupMap U s).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 b)]
    have heq : (fun t : ℝ => unitaryGroupMap U s (unitaryGroupMap U t x)) =
        fun t : ℝ => unitaryGroupMap U (s + t) x := by
      funext t
      rw [unitaryGroupMap_add]
      rfl
    rw [heq]
    rw [intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := b)
      (fun t => unitaryGroupMap U t x) s, add_zero]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 s)
      (hcont.intervalIntegrable (μ := volume) s (s + b))
    rw [← h]
    abel
  have hF (t : ℝ) : HasDerivAt F (unitaryGroupMap U t x) t :=
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hb := (hF b).scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const b) (by simp)
  have hd : HasDerivAt (fun s : ℝ => F (s + b) - F s)
      (unitaryGroupMap U b x - unitaryGroupMap U 0 x) 0 := by
    have hb' : HasDerivAt (fun s : ℝ => F (s + b)) (unitaryGroupMap U b x) 0 := by
      simpa only [Function.comp_def, id_eq, one_smul] using hb
    exact hb'.sub (hF 0)
  apply (mem_unitaryGroupGenerator_domain_iff U _).mpr
  change DifferentiableAt ℝ (fun s : ℝ => unitaryGroupMap U s (F b)) 0
  simp_rw [hshift]
  exact hd.differentiableAt

/-- Strong continuity implies a dense generator domain. Instead of dividing averaged
vectors by the interval length, differentiate their primitive after testing against
the orthogonal complement of the domain. -/
theorem unitaryGroupGenerator_denseDomain :
    Dense ((unitaryGroupGenerator U).domain : Set H) := by
  have hbot : (unitaryGroupGenerator U).domainᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    let F (t : ℝ) := ∫ r in (0 : ℝ)..t, unitaryGroupMap U r x
    have horth (t : ℝ) : inner ℂ x (F t) = 0 :=
      ((unitaryGroupGenerator U).domain.mem_orthogonal' x).mp hx (F t)
        (integral_unitaryGroup_mem_generator_domain U hU x t)
    have hF : HasDerivAt F (unitaryGroupMap U 0 x) 0 :=
      ((hU x).integral_hasStrictDerivAt 0 0).hasDerivAt
    have h := ((innerSL ℂ x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hF
    have h' : HasDerivAt (fun t : ℝ => inner ℂ x (F t))
        (inner ℂ x (unitaryGroupMap U 0 x)) 0 := h
    simp_rw [horth] at h'
    have hz := h'.unique (hasDerivAt_const 0 (0 : ℂ))
    rw [unitaryGroupMap_zero, one_apply_eq_self] at hz
    exact inner_self_eq_zero.mp hz
  rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe,
    (Submodule.topologicalClosure_eq_top_iff).2 hbot]
  rfl

/-- Stone's converse: the generator of a strongly continuous one-parameter unitary
group is self-adjoint. Testing the integrated evolution against its dense domain
upgrades the weak equation on the adjoint domain to a strong derivative. -/
theorem unitaryGroupGenerator_isSelfAdjoint :
    IsSelfAdjoint (unitaryGroupGenerator U) := by
  let A := unitaryGroupGenerator U
  have hdense : Dense (A.domain : Set H) := unitaryGroupGenerator_denseDomain U hU
  apply (isSelfAdjoint_iff_adjoint_domain_le_of_isFormalAdjoint
    hdense (unitaryGroupGenerator_isFormalAdjoint U)).mpr
  intro w hw
  let wd : A.adjoint.domain := ⟨w, hw⟩
  let a : H := A.adjoint wd
  have hc : Continuous (fun s : ℝ => (-I : ℂ) • unitaryGroupMap U s a) :=
    continuous_const.smul (hU a)
  have _hi (t : ℝ) := hc.intervalIntegrable (μ := volume) 0 t
  let F (t : ℝ) := w + ∫ s in (0 : ℝ)..t, (-I : ℂ) • unitaryGroupMap U s a
  have hF (t : ℝ) : HasDerivAt F ((-I : ℂ) • unitaryGroupMap U t a) t :=
    (hc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add w
  have hvec (t : ℝ) : unitaryGroupMap U t w = F t := by
    apply hdense.eq_of_inner_right ℂ
    intro y hy
    let yd : A.domain := ⟨y, hy⟩
    have hweak (s : ℝ) : HasDerivAt (fun r : ℝ => inner ℂ y (unitaryGroupMap U r w))
        (inner ℂ y ((-I : ℂ) • unitaryGroupMap U s a)) s := by
      have hrev : HasDerivAt (fun r : ℝ => unitaryGroupMap U (-r) y)
          (I • unitaryGroupMap U (-s) (A yd)) s := by
        have h := (unitaryGroupGenerator_hasDerivAt U yd (-s)).scomp s
          ((hasDerivAt_id s).neg)
        change HasDerivAt (fun r : ℝ => unitaryGroupMap U (-r) y)
          ((-1 : ℝ) • ((-I : ℂ) • unitaryGroupMap U (-s) (A yd))) s at h
        rwa [neg_one_smul, neg_smul, neg_neg] at h
      have h := hrev.inner ℂ (hasDerivAt_const s w)
      have heq : (fun r : ℝ => inner ℂ (unitaryGroupMap U (-r) y) w) =
          fun r : ℝ => inner ℂ y (unitaryGroupMap U r w) :=
        funext fun r => (unitaryGroupMap_inner U r y w).symm
      rw [heq] at h
      apply h.congr_deriv
      let v : A.domain :=
        ⟨unitaryGroupMap U (-s) y, unitaryGroupGenerator_mem_domain U yd (-s)⟩
      have hadj := (LinearPMap.adjoint_isFormalAdjoint hdense).symm v wd
      change inner ℂ (A v) w = inner ℂ (unitaryGroupMap U (-s) y) a at hadj
      have hAv : A v = unitaryGroupMap U (-s) (A yd) :=
        unitaryGroupGenerator_apply_domain U yd (-s)
      rw [hAv] at hadj
      simp [inner_smul_left, inner_smul_right, hadj, unitaryGroupMap_inner U s y a]
    have hdiff (s : ℝ) :
        HasDerivAt (fun r : ℝ => inner ℂ y (unitaryGroupMap U r w) - inner ℂ y (F r))
          0 s := by
      have h := ((innerSL ℂ y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hF s)
      have h' : HasDerivAt (fun r : ℝ => inner ℂ y (F r))
          (inner ℂ y ((-I : ℂ) • unitaryGroupMap U s a)) s := h
      have hh := (hweak s).sub h'
      rw [sub_self] at hh
      exact hh
    have hc := is_const_of_deriv_eq_zero
      (fun s => (hdiff s).differentiableAt) (fun s => (hdiff s).deriv) t 0
    apply sub_eq_zero.mp
    have hzero : F 0 = w := by simp only [F, intervalIntegral.integral_same, add_zero]
    simpa only [unitaryGroupMap_zero, one_apply_eq_self, hzero, sub_self] using hc
  change w ∈ (unitaryGroupGenerator U).domain
  apply (mem_unitaryGroupGenerator_domain_iff U w).mpr
  change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t w) 0
  rw [show (fun t : ℝ => unitaryGroupMap U t w) = F from funext hvec]
  exact (hF 0).differentiableAt

end

end LinearPMap
