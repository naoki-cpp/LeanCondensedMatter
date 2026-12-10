import LeanCondensedMatter.Math.OperatorTheory.Unbounded.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.MeanValue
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
    simpa only [map_zero] using (hasDerivAt_const (0 : ℝ) (0 : H)).differentiableAt
  add_mem' := by
    intro x y hx hy
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t x) 0 at hx
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t y) 0 at hy
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (x + y)) 0
    simpa only [map_add] using hx.add hy
  smul_mem' := by
    intro c x hx
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t x) 0 at hx
    change DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (c • x)) 0
    simpa only [map_smul] using (hx.hasDerivAt.const_smul c).differentiableAt

/-- The self-adjoint-generator convention for a unitary group, on precisely the
strongly differentiable orbits. Strong continuity and self-adjointness are separate
properties, not part of this definition. -/
def unitaryGroupGenerator : H →ₗ.[ℂ] H where
  domain := unitaryGroupGeneratorDomain U
  toFun :=
    { toFun := fun x => I • deriv (fun t : ℝ => unitaryGroupMap U t (x : H)) 0
      map_add' := by
        intro x y
        have hx : DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (x : H)) 0 :=
          x.property
        have hy : DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (y : H)) 0 :=
          y.property
        change I • deriv (fun t : ℝ => unitaryGroupMap U t ((x : H) + (y : H))) 0 = _
        simp only [map_add, deriv_add hx hy, smul_add]
      map_smul' := by
        intro c x
        have hx : DifferentiableAt ℝ (fun t : ℝ => unitaryGroupMap U t (x : H)) 0 :=
          x.property
        change I • deriv (fun t : ℝ => unitaryGroupMap U t (c • (x : H))) 0 =
          c • (I • deriv (fun t : ℝ => unitaryGroupMap U t (x : H)) 0)
        simp only [map_smul, deriv_fun_const_smul c hx, smul_smul, mul_comm I c] }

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

variable (hU : ∀ x : H, Continuous (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) x))

/-- Integrated orbits are differentiable vectors. This is the standard averaging
argument for density of the generator domain of a strongly continuous group. -/
theorem integral_unitaryGroup_mem_generator_domain (x : H) (b : ℝ) :
    (∫ t in (0 : ℝ)..b, (U (Multiplicative.ofAdd t) : H →L[ℂ] H) x) ∈
      (unitaryGroupGenerator U).domain := by
  let F (t : ℝ) := ∫ r in (0 : ℝ)..t, unitaryGroupMap U r x
  have hcont : Continuous (fun t : ℝ => unitaryGroupMap U t x) := hU x
  have hshift (s : ℝ) :
      unitaryGroupMap U s (F b) = F (s + b) - F s := by
    dsimp only [F]
    rw [← (unitaryGroupMap U s).intervalIntegral_comp_comm (hcont.intervalIntegrable 0 b)]
    have heq : (fun t : ℝ => unitaryGroupMap U s (unitaryGroupMap U t x)) =
        fun t : ℝ => unitaryGroupMap U (s + t) x := by
      funext t
      rw [unitaryGroupMap_add]
      rfl
    rw [heq, intervalIntegral.integral_comp_add_left, add_zero]
    have h := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 s) (hcont.intervalIntegrable s (s + b))
    rw [← h]
    abel
  have hF (t : ℝ) : HasDerivAt F (unitaryGroupMap U t x) t :=
    (hcont.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hb := (hF b).scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).add_const b) (by simp)
  have hd : HasDerivAt (fun s : ℝ => F (s + b) - F s)
      (unitaryGroupMap U b x - unitaryGroupMap U 0 x) 0 := by
    simpa only [Function.comp_def, id_eq, one_smul] using hb.sub (hF 0)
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

end

end LinearPMap
