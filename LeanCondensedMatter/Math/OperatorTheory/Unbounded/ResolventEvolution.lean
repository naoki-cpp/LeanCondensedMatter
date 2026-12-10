import LeanCondensedMatter.Math.Analysis.ODE
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.BoundedResolvent
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.UnitaryGenerator
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.ResolventApproximation
import LeanCondensedMatter.Math.OperatorTheory.Evolution.Bounded
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Strongly continuous Stone evolution

This module constructs the unitary evolution of a self-adjoint LinearPMap and proves its group,
continuity, domain-preservation, exact generator-domain laws, and uniqueness of the
self-adjoint generator. The infinitesimal generator in the group convention is `-i A`. Resolvent approximation and strong-limit
arguments are implementation details kept private here.
-/


namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The unitary group obtained by exponentiating the bounded resolvent approximation `Aᵣ`. -/
noncomputable def resolventApproximationEvolution
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) (hr : 0 < r) (t : ℝ) : H →L[ℂ] H :=
  boundedEvolution (boundedSelfAdjointApproximation A hA r hr) t

@[simp]
theorem resolventApproximationEvolution_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) (hr : 0 < r) :
    resolventApproximationEvolution A hA r hr 0 = 1 := by
  exact boundedEvolution_zero _

/-- The resolvent-approximating evolution satisfies its bounded-generator equation vectorwise. -/
theorem resolventApproximationEvolution_apply_hasDerivAt
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) (hr : 0 < r) (t : ℝ) (x : H) :
    HasDerivAt (fun τ : ℝ => resolventApproximationEvolution A hA r hr τ x)
      ((resolventApproximationEvolution A hA r hr t *
        ((-I : ℂ) • boundedSelfAdjointApproximation A hA r hr)) x) t := by
  exact boundedEvolution_apply_hasDerivAt _ t x

/-- Difference estimate for the bounded resolvent-approximation evolutions. -/
private theorem norm_resolventApproximationEvolution_sub_le
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (t : ℝ) (x : H) :
    ‖resolventApproximationEvolution A hA r hr t x -
        resolventApproximationEvolution A hA s hs t x‖ ≤
      ‖(boundedSelfAdjointApproximation A hA r hr -
          boundedSelfAdjointApproximation A hA s hs) x‖ * |t| := by
  let Ar : H →L[ℂ] H := boundedSelfAdjointApproximation A hA r hr
  let As : H →L[ℂ] H := boundedSelfAdjointApproximation A hA s hs
  let D : H →L[ℂ] H := Ar - As
  have hAr : IsSelfAdjoint Ar := by
    exact boundedSelfAdjointApproximation_isSelfAdjoint A hA r hr
  have hAs : IsSelfAdjoint As := by
    exact boundedSelfAdjointApproximation_isSelfAdjoint A hA s hs
  have hArAs : Commute Ar As := by
    exact boundedSelfAdjointApproximation_commute A hA r s hr hs
  have hAsD : Commute As D := by
    exact hArAs.symm.sub_right (Commute.refl As)
  have hD : IsSelfAdjoint D := hAr.sub hAs
  have hadd : As + D = Ar := by
    simp [D]
  have hfactor :
      boundedEvolution Ar t =
        boundedEvolution As t * boundedEvolution D t := by
    rw [← hadd]
    exact boundedEvolution_add_generator_of_commute As D hAsD t
  change ‖boundedEvolution Ar t x - boundedEvolution As t x‖ ≤ ‖D x‖ * |t|
  rw [hfactor]
  change
    ‖boundedEvolution As t (boundedEvolution D t x) -
        boundedEvolution As t x‖ ≤ ‖D x‖ * |t|
  rw [← (boundedEvolution As t).map_sub]
  rw [boundedEvolution_apply_norm As hAs t]
  exact norm_boundedEvolution_apply_sub_le D hD t x

/-- A total real-indexed version of the bounded resolvent approximation. -/
private def boundedSelfAdjointApproximationAtScale
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r : ℝ) : H →L[ℂ] H :=
  boundedSelfAdjointApproximation A hA (max 1 r)
    (zero_lt_one.trans_le (le_max_left 1 r))

/-- Bounded evolution of the totalized self-adjoint resolvent approximation. -/
private def resolventApproximationEvolutionAtScale
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r t : ℝ) : H →L[ℂ] H :=
  boundedEvolution (boundedSelfAdjointApproximationAtScale A hA r) t

/-- The totalized bounded generators converge on the original generator domain. -/
private theorem tendsto_boundedSelfAdjointApproximationAtScale_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) :
    Tendsto (fun r : ℝ => boundedSelfAdjointApproximationAtScale A hA r (x : H))
      atTop (𝓝 (A x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, _, hconv⟩ :=
    boundedSelfAdjointApproximation_strong_convergence A hA x ε hε
  filter_upwards [eventually_ge_atTop R] with s hs
  simpa [boundedSelfAdjointApproximationAtScale, dist_eq_norm] using
    hconv (max 1 s) (hs.trans (le_max_right 1 s))
      (zero_lt_one.trans_le (le_max_left 1 s))

/-- On the generator domain, the totalized resolvent evolutions form a Cauchy sequence at
positive infinity. -/
private theorem resolventApproximationEvolutionAtScale_apply_domain_cauchySeq
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : A.domain) :
    CauchySeq (fun r : ℝ => resolventApproximationEvolutionAtScale A hA r t (x : H)) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hgen := cauchySeq_iff_tendsto_dist_atTop_0.mp
    (tendsto_boundedSelfAdjointApproximationAtScale_apply A hA x).cauchySeq
  have hbound : Tendsto (fun p : ℝ × ℝ =>
      dist (boundedSelfAdjointApproximationAtScale A hA p.1 (x : H))
        (boundedSelfAdjointApproximationAtScale A hA p.2 (x : H)) * |t|) atTop (𝓝 0) := by
    simpa only [zero_mul] using hgen.mul_const |t|
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) hbound
  simpa only [dist_eq_norm, resolventApproximationEvolutionAtScale,
    boundedSelfAdjointApproximationAtScale, resolventApproximationEvolution, _root_.sub_apply] using
    norm_resolventApproximationEvolution_sub_le A hA (max 1 p.1) (max 1 p.2)
      (zero_lt_one.trans_le (le_max_left 1 p.1))
      (zero_lt_one.trans_le (le_max_left 1 p.2)) t (x : H)

end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A family of isometries that is pointwise Cauchy on a dense set is pointwise Cauchy
everywhere. -/
private theorem cauchySeq_apply_of_isometry_of_dense
    {ι X Y : Type*} [Nonempty ι] [SemilatticeSup ι]
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    (F : ι → X → Y) {s : Set X} (hs : Dense s)
    (hF : ∀ i, Isometry (F i))
    (hcauchy : ∀ x ∈ s, CauchySeq (fun i => F i x)) :
    ∀ x, CauchySeq (fun i => F i x) := by
  intro x
  refine Metric.cauchySeq_iff.2 ?_
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨y, hys, hxy⟩ := hs.exists_dist_lt x hε3
  obtain ⟨i₀, hi₀⟩ := Metric.cauchySeq_iff.1 (hcauchy y hys) (ε / 3) hε3
  refine ⟨i₀, ?_⟩
  intro i hi j hj
  have hmid : dist (F i y) (F j y) < ε / 3 := hi₀ i hi j hj
  calc
    dist (F i x) (F j x) ≤
        dist (F i x) (F i y) + dist (F i y) (F j y) +
          dist (F j y) (F j x) := dist_triangle4 _ _ _ _
    _ < ε := by
      rw [(hF i).dist_eq, (hF j).dist_eq, dist_comm y x]
      linarith

/-- The vectorwise strong limit of the resolvent-approximating unitary evolutions. -/
private def resolventEvolutionStrongLimit
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : H) : H :=
  limUnder atTop (fun r : ℝ => resolventApproximationEvolutionAtScale A hA r t x)

/-- The totalized resolvent approximations converge strongly to `resolventEvolutionStrongLimit`. -/
private theorem tendsto_resolventApproximationEvolutionAtScale_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    Tendsto (fun r : ℝ => resolventApproximationEvolutionAtScale A hA r t x)
      atTop (𝓝 (resolventEvolutionStrongLimit A hA t x)) := by
  have hcauchy :
      CauchySeq (fun r : ℝ => resolventApproximationEvolutionAtScale A hA r t x) := by
    apply cauchySeq_apply_of_isometry_of_dense
      (fun r y => resolventApproximationEvolutionAtScale A hA r t y)
      hA.dense_domain
    · intro r
      rw [isometry_iff_dist_eq]
      intro y z
      unfold resolventApproximationEvolutionAtScale boundedSelfAdjointApproximationAtScale
      rw [dist_eq_norm, dist_eq_norm, ←
        (boundedEvolution (boundedSelfAdjointApproximation A hA _ _) t).map_sub]
      apply boundedEvolution_apply_norm
      exact boundedSelfAdjointApproximation_isSelfAdjoint A hA _ _
    · intro y hy
      exact resolventApproximationEvolutionAtScale_apply_domain_cauchySeq
        A hA t ⟨y, hy⟩
  simpa [resolventEvolutionStrongLimit] using hcauchy.tendsto_limUnder

end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The totalized bounded approximating evolution preserves vector norms. -/
private theorem resolventApproximationEvolutionAtScale_apply_norm
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r t : ℝ) (x : H) :
    ‖resolventApproximationEvolutionAtScale A hA r t x‖ = ‖x‖ := by
  unfold resolventApproximationEvolutionAtScale boundedSelfAdjointApproximationAtScale
  apply boundedEvolution_apply_norm
  exact boundedSelfAdjointApproximation_isSelfAdjoint A hA _ _

/-- The strong-limit Stone evolution preserves vector norms. -/
private theorem resolventEvolutionStrongLimit_apply_norm
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    ‖resolventEvolutionStrongLimit A hA t x‖ = ‖x‖ := by
  have hlimit := (tendsto_resolventApproximationEvolutionAtScale_apply A hA t x).norm
  have hconst : Tendsto (fun _ : ℝ => ‖x‖) atTop (𝓝 ‖x‖) := tendsto_const_nhds
  have happ :
      Tendsto (fun r : ℝ => ‖resolventApproximationEvolutionAtScale A hA r t x‖) atTop
        (𝓝 ‖x‖) := by
    simpa only [resolventApproximationEvolutionAtScale_apply_norm] using hconst
  exact tendsto_nhds_unique hlimit happ

/-- The vectorwise Stone limit, bundled as a bounded complex-linear operator.

The approximating evolutions are uniformly bounded in operator norm by one, so Mathlib's general
pointwise-limit construction for bounded families of continuous linear maps applies directly. -/
noncomputable def stoneEvolution
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) : H →L[ℂ] H :=
  ContinuousLinearMap.ofTendstoOfBoundedRange
    (resolventEvolutionStrongLimit A hA t)
    (fun r : ℝ => resolventApproximationEvolutionAtScale A hA r t)
    (by
      rw [tendsto_pi_nhds]
      exact fun x => tendsto_resolventApproximationEvolutionAtScale_apply A hA t x)
    (by
      rw [isBounded_iff_forall_norm_le]
      refine ⟨1, ?_⟩
      intro T hT
      obtain ⟨r, rfl⟩ := hT
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      rw [resolventApproximationEvolutionAtScale_apply_norm, one_mul])



end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bundled strong-limit evolution is the identity at time zero. -/
@[simp]
theorem stoneEvolution_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    stoneEvolution A hA 0 = 1 := by
  ext x
  have hlimit := tendsto_resolventApproximationEvolutionAtScale_apply A hA 0 x
  have hconst :
      Tendsto (fun r : ℝ => resolventApproximationEvolutionAtScale A hA r 0 x)
        atTop (𝓝 x) := by
    simpa [resolventApproximationEvolutionAtScale] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => x) atTop (𝓝 x))
  exact tendsto_nhds_unique hlimit hconst

/-- Applying the same varying isometry to a convergent varying vector preserves convergence.  This
is the only extra analytic input needed to pass the approximating group law to the strong limit. -/
private theorem tendsto_resolventApproximationEvolutionAtScale_comp_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t s : ℝ) (x : H) :
    Tendsto
      (fun r : ℝ =>
        resolventApproximationEvolutionAtScale A hA r t
          (resolventApproximationEvolutionAtScale A hA r s x))
      atTop
      (𝓝 (stoneEvolution A hA t
        (stoneEvolution A hA s x))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hs := (Metric.tendsto_nhds.mp
    (tendsto_resolventApproximationEvolutionAtScale_apply A hA s x)) (ε / 2) hε2
  have ht := (Metric.tendsto_nhds.mp
    (tendsto_resolventApproximationEvolutionAtScale_apply A hA t
      (stoneEvolution A hA s x))) (ε / 2) hε2
  filter_upwards [hs, ht] with r hrs hrt
  have hrs' :
      dist (resolventApproximationEvolutionAtScale A hA r s x)
          (stoneEvolution A hA s x) < ε / 2 := by
    exact hrs
  have hrt' :
      dist (resolventApproximationEvolutionAtScale A hA r t
          (stoneEvolution A hA s x))
        (stoneEvolution A hA t
          (stoneEvolution A hA s x)) < ε / 2 := by
    exact hrt
  have htri := dist_triangle
    (resolventApproximationEvolutionAtScale A hA r t
      (resolventApproximationEvolutionAtScale A hA r s x))
    (resolventApproximationEvolutionAtScale A hA r t
      (stoneEvolution A hA s x))
    (stoneEvolution A hA t
      (stoneEvolution A hA s x))
  have hiso :
      dist
        (resolventApproximationEvolutionAtScale A hA r t
          (resolventApproximationEvolutionAtScale A hA r s x))
        (resolventApproximationEvolutionAtScale A hA r t
          (stoneEvolution A hA s x)) =
        dist (resolventApproximationEvolutionAtScale A hA r s x)
          (stoneEvolution A hA s x) :=
    by
      rw [dist_eq_norm, dist_eq_norm,
        ← (resolventApproximationEvolutionAtScale A hA r t).map_sub]
      exact resolventApproximationEvolutionAtScale_apply_norm A hA r t _
  rw [hiso] at htri
  exact lt_of_le_of_lt htri (by linarith)

/-- The additive one-parameter group law passes to the vectorwise strong limit. -/
private theorem resolventEvolutionStrongLimit_add_time_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t s : ℝ) (x : H) :
    resolventEvolutionStrongLimit A hA (t + s) x =
      stoneEvolution A hA t
        (stoneEvolution A hA s x) := by
  have hleft := tendsto_resolventApproximationEvolutionAtScale_apply A hA (t + s) x
  have hright :=
    tendsto_resolventApproximationEvolutionAtScale_comp_apply A hA t s x
  exact tendsto_nhds_unique hleft <|
    hright.congr' (Eventually.of_forall fun r => by
      have hgroup :
          resolventApproximationEvolutionAtScale A hA r (t + s) =
            resolventApproximationEvolutionAtScale A hA r t *
              resolventApproximationEvolutionAtScale A hA r s := by
        unfold resolventApproximationEvolutionAtScale
        exact boundedEvolution_add _ t s
      simpa using
        (congrArg (fun T : H →L[ℂ] H => T x) hgroup).symm)

/-- The bundled strong-limit operators form an additive one-parameter group. -/
theorem stoneEvolution_add
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t s : ℝ) :
    stoneEvolution A hA (t + s) =
      stoneEvolution A hA t *
        stoneEvolution A hA s := by
  ext x
  exact resolventEvolutionStrongLimit_add_time_apply A hA t s x

/-- Star/adjoint reverses time for the limiting evolution. -/
theorem stoneEvolution_star
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) :
    star (stoneEvolution A hA t) =
      stoneEvolution A hA (-t) := by
  have hleft : star (stoneEvolution A hA t) * stoneEvolution A hA t = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (stoneEvolution A hA t)).mp
      (fun x => resolventEvolutionStrongLimit_apply_norm A hA t x)
  have hright : stoneEvolution A hA t * stoneEvolution A hA (-t) = 1 := by
    rw [← stoneEvolution_add]
    simp
  calc
    star (stoneEvolution A hA t) =
        star (stoneEvolution A hA t) * (stoneEvolution A hA t * stoneEvolution A hA (-t)) := by
      rw [hright, mul_one]
    _ = stoneEvolution A hA (-t) := by rw [← mul_assoc, hleft, one_mul]

/-- The Stone propagators as a one-parameter group of unitary bounded operators.
The generator is allowed to be unbounded; no operator-norm continuity is asserted. -/
noncomputable def stoneEvolutionUnitaryGroup
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    Multiplicative ℝ →* unitary (H →L[ℂ] H) where
  toFun t := ⟨stoneEvolution A hA t.toAdd, by
    rw [Unitary.mem_iff]
    constructor <;> rw [stoneEvolution_star, ← stoneEvolution_add] <;> simp⟩
  map_one' := Subtype.ext (stoneEvolution_zero A hA)
  map_mul' t s := Subtype.ext (stoneEvolution_add A hA t.toAdd s.toAdd)

@[simp]
theorem stoneEvolutionUnitaryGroup_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) :
    (stoneEvolutionUnitaryGroup A hA (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      stoneEvolution A hA t := rfl

end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the original generator domain, every totalized bounded approximant has displacement bounded
uniformly in the approximation scale by the original generator. -/
private theorem norm_resolventApproximationEvolutionAtScale_apply_sub_le_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (r t : ℝ) (x : A.domain) :
    ‖resolventApproximationEvolutionAtScale A hA r t (x : H) - (x : H)‖ ≤
      ‖A x‖ * |t| := by
  unfold resolventApproximationEvolutionAtScale boundedSelfAdjointApproximationAtScale
  calc
    ‖boundedEvolution (boundedSelfAdjointApproximation A hA _ _) t (x : H) - (x : H)‖
        ≤ ‖boundedSelfAdjointApproximation A hA _ _ (x : H)‖ * |t| :=
          norm_boundedEvolution_apply_sub_le
            (boundedSelfAdjointApproximation A hA _ _)
            (boundedSelfAdjointApproximation_isSelfAdjoint A hA _ _) t (x : H)
    _ = ‖resolventRegularizer A hA _ _ (A x)‖ * |t| := by
      rw [boundedSelfAdjointApproximation_apply_domain A hA _ _ x]
    _ ≤ ‖A x‖ * |t| := by
      gcongr
      exact norm_resolventRegularizer_le A hA _ _ (A x)

/-- The limiting Stone evolution inherits the domain displacement estimate
`‖U(t)x - x‖ ≤ ‖A x‖ |t|`. -/
theorem norm_stoneEvolution_apply_sub_le_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : A.domain) :
    ‖stoneEvolution A hA t (x : H) - (x : H)‖ ≤
      ‖A x‖ * |t| := by
  have hconv :
      Tendsto
        (fun r : ℝ =>
          ‖resolventApproximationEvolutionAtScale A hA r t (x : H) - (x : H)‖)
        atTop
        (𝓝 ‖stoneEvolution A hA t (x : H) - (x : H)‖) := by
    exact
      ((tendsto_resolventApproximationEvolutionAtScale_apply A hA t (x : H)).sub_const
        (x : H)).norm
  exact le_of_tendsto hconv <|
    Filter.Eventually.of_forall fun r =>
      norm_resolventApproximationEvolutionAtScale_apply_sub_le_domain A hA r t x

/-- For a vector in the generator domain, the limiting evolution is continuous at time zero. -/
private theorem stoneEvolution_apply_continuousAt_zero_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) :
    ContinuousAt (fun t : ℝ => stoneEvolution A hA t (x : H)) 0 := by
  apply continuousAt_of_locally_lipschitz zero_lt_one ‖A x‖
  intro t _
  simpa [stoneEvolution_zero, dist_eq_norm, Real.dist_eq] using
    norm_stoneEvolution_apply_sub_le_domain A hA t x

/-- On the generator domain, the limiting Stone evolution is continuous at every time. -/
private theorem stoneEvolution_apply_continuous_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) :
    Continuous (fun t : ℝ => stoneEvolution A hA t (x : H)) := by
  rw [continuous_iff_continuousAt]
  intro s
  have hshift :
      ContinuousAt (fun t : ℝ => stoneEvolution A hA (t - s) (x : H)) s := by
    simpa [Function.comp_def] using
      (stoneEvolution_apply_continuousAt_zero_domain A hA x).comp_of_eq
        (by fun_prop) (by simp)
  have hmapped :
      ContinuousAt
        (fun t : ℝ =>
          stoneEvolution A hA s
            (stoneEvolution A hA (t - s) (x : H))) s := by
    simpa [Function.comp_def] using
      (stoneEvolution A hA s).continuous.continuousAt.comp hshift
  convert hmapped using 1
  funext t
  change resolventEvolutionStrongLimit A hA t (x : H) = _
  simpa only [show s + (t - s) = t by ring] using
    resolventEvolutionStrongLimit_add_time_apply A hA s (t - s) (x : H)

/-- The limiting Stone evolution is jointly continuous in the vector and time variables.
Continuity on the dense generator domain extends to the whole Hilbert space because every time
slice is an isometry. -/
theorem stoneEvolution_joint_continuous
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    Continuous (fun p : H × ℝ => stoneEvolution A hA p.2 p.1) := by
  apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 hA.dense_domain
  · intro x hx
    exact stoneEvolution_apply_continuous_domain A hA ⟨x, hx⟩
  · intro t
    apply (isometry_iff_dist_eq.mpr ?_).lipschitzWith
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← (stoneEvolution A hA t).map_sub]
    exact resolventEvolutionStrongLimit_apply_norm A hA t (x - y)

/-- The limiting unitary group is strongly continuous: every orbit `t ↦ U(t)x` is continuous. -/
theorem stoneEvolution_apply_continuous
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : H) :
    Continuous (fun t : ℝ => stoneEvolution A hA t x) := by
  have hpair : Continuous (fun t : ℝ => (x, t)) :=
    continuous_const.prodMk continuous_id
  have hcomp :=
    (stoneEvolution_joint_continuous A hA).comp hpair
  have horbit :
      ((fun p : H × ℝ => stoneEvolution A hA p.2 p.1) ∘ fun t : ℝ => (x, t)) =
        fun t : ℝ => stoneEvolution A hA t x := rfl
  rw [horbit] at hcomp
  exact hcomp

end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Nonreal resolvent commutation passes through the vectorwise strong limit. -/
private theorem stoneEvolution_nonrealResolvent_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (t : ℝ) (z : ℂ) (hz : z.im ≠ 0) (y : H) :
    stoneEvolution A hA t (nonrealResolvent A hA z hz y) =
      nonrealResolvent A hA z hz (stoneEvolution A hA t y) := by
  have hleft :=
    tendsto_resolventApproximationEvolutionAtScale_apply A hA t
      (nonrealResolvent A hA z hz y)
  have hright :
      Tendsto
        (fun r : ℝ =>
          nonrealResolvent A hA z hz
            (resolventApproximationEvolutionAtScale A hA r t y))
        atTop
        (𝓝 (nonrealResolvent A hA z hz
          (stoneEvolution A hA t y))) := by
    exact ((nonrealResolvent A hA z hz).continuous.tendsto _).comp
      (tendsto_resolventApproximationEvolutionAtScale_apply A hA t y)
  exact tendsto_nhds_unique
    (hleft.congr' (Eventually.of_forall fun r => by
      have hcomm :
          Commute (resolventApproximationEvolutionAtScale A hA r t)
            (nonrealResolvent A hA z hz) := by
        have hr : 0 < max 1 r := zero_lt_one.trans_le (le_max_left 1 r)
        unfold resolventApproximationEvolutionAtScale
          boundedSelfAdjointApproximationAtScale boundedEvolution
          boundedSelfAdjointApproximation
        apply Commute.exp_left
        apply Commute.smul_left
        apply Commute.smul_left
        apply Commute.add_left
        · exact nonrealResolvent_commute A hA (((max 1 r : ℝ) : ℂ) * I) z
            (by simpa using ne_of_gt hr) hz
        · exact nonrealResolvent_commute A hA (star (((max 1 r : ℝ) : ℂ) * I)) z
            (by simpa using neg_ne_zero.mpr (ne_of_gt hr)) hz
      have happ := congrArg (fun T : H →L[ℂ] H => T y) hcomm.eq
      simpa using happ))
    hright

/-- The limiting Stone evolution preserves the original self-adjoint operator domain. -/
theorem stoneEvolution_mem_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : A.domain) :
    stoneEvolution A hA t (x : H) ∈ A.domain := by
  let z : ℂ := I
  have hz : z.im ≠ 0 := by
    norm_num [z]
  let y : H := z • (x : H) - A x
  have hxrepr : nonrealResolvent A hA z hz y = (x : H) := by
    exact nonrealResolvent_shift_apply A hA z hz x
  have hcomm :=
    stoneEvolution_nonrealResolvent_apply A hA t z hz y
  have hrepr :
      stoneEvolution A hA t (x : H) =
        nonrealResolvent A hA z hz
          (stoneEvolution A hA t y) := by
    calc
      stoneEvolution A hA t (x : H) =
          stoneEvolution A hA t
            (nonrealResolvent A hA z hz y) := by rw [hxrepr]
      _ = nonrealResolvent A hA z hz
            (stoneEvolution A hA t y) := hcomm
  rw [hrepr]
  exact nonrealResolvent_mem_domain A hA z hz _

/-- On its original domain, the unbounded self-adjoint generator intertwines with the limiting
Stone evolution. -/
theorem stoneEvolution_apply_domain
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : A.domain) :
    A ⟨stoneEvolution A hA t (x : H),
        stoneEvolution_mem_domain A hA t x⟩ =
      stoneEvolution A hA t (A x) := by
  let U : H →L[ℂ] H := stoneEvolution A hA t
  let z : ℂ := I
  have hz : z.im ≠ 0 := by
    simpa [z] using I_im_ne_zero
  let R : H →L[ℂ] H := nonrealResolvent A hA z hz
  let y : H := z • (x : H) - A x
  have hxrepr : R y = (x : H) := by
    exact nonrealResolvent_shift_apply A hA z hz x
  have hcomm : U (R y) = R (U y) := by
    exact stoneEvolution_nonrealResolvent_apply A hA t z hz y
  have hUrepr : U (x : H) = R (U y) := by
    calc
      U (x : H) = U (R y) := by rw [hxrepr]
      _ = R (U y) := hcomm
  let ux : A.domain :=
    ⟨U (x : H), stoneEvolution_mem_domain A hA t x⟩
  let rx : A.domain :=
    ⟨R (U y), nonrealResolvent_mem_domain A hA z hz (U y)⟩
  have huxrx : ux = rx := by
    apply Subtype.ext
    exact hUrepr
  change A ux = U (A x)
  rw [huxrx]
  have hshift : z • R (U y) - A rx = U y := by
    simpa [rx, R] using smul_sub_apply_nonrealResolvent A hA z hz (U y)
  have hAeq : A rx = z • R (U y) - U y := by
    calc
      A rx = z • R (U y) - (z • R (U y) - A rx) := by abel
      _ = _ := by rw [hshift]
  have hUy : U y = z • U (x : H) - U (A x) := by
    dsimp [y]
    rw [U.map_sub, U.map_smul]
  calc
    A rx = z • R (U y) - U y := hAeq
    _ = z • U (x : H) - (z • U (x : H) - U (A x)) := by
      rw [← hUrepr, hUy]
    _ = U (A x) := by module

end

end LinearPMap

namespace LinearPMap

noncomputable section

open Complex Filter
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A fixed bounded approximating evolution differs from the limiting evolution by at most its
generator error times `|t|`, on the original generator domain. -/
private theorem norm_stoneEvolution_sub_resolventApproximationEvolution_le
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (r : ℝ) (hr : 0 < r) (t : ℝ) (x : A.domain) :
    ‖stoneEvolution A hA t (x : H) -
        resolventApproximationEvolution A hA r hr t (x : H)‖ ≤
      ‖boundedSelfAdjointApproximation A hA r hr (x : H) - A x‖ * |t| := by
  let Ur : H →L[ℂ] H := resolventApproximationEvolution A hA r hr t
  let Ar : H →L[ℂ] H := boundedSelfAdjointApproximation A hA r hr
  have hU :
      Tendsto
        (fun s : ℝ =>
          ‖Ur (x : H) - resolventApproximationEvolutionAtScale A hA s t (x : H)‖)
        atTop
        (𝓝 ‖Ur (x : H) - stoneEvolution A hA t (x : H)‖) := by
    exact (tendsto_const_nhds.sub
      (tendsto_resolventApproximationEvolutionAtScale_apply A hA t (x : H))).norm
  have hAconv := tendsto_boundedSelfAdjointApproximationAtScale_apply A hA x
  have hgen :
      Tendsto
        (fun s : ℝ =>
          ‖Ar (x : H) - boundedSelfAdjointApproximationAtScale A hA s (x : H)‖ * |t|)
        atTop
        (𝓝 (‖Ar (x : H) - A x‖ * |t|)) := by
    exact (tendsto_const_nhds.sub hAconv).norm.mul_const |t|
  rw [norm_sub_rev]
  exact le_of_tendsto_of_tendsto' hU hgen fun s =>
    norm_resolventApproximationEvolution_sub_le
      A hA r (max 1 s) hr (zero_lt_one.trans_le (le_max_left 1 s)) t
        (x : H)

/-- At zero time, the strong Stone evolution has infinitesimal generator `-i A` on `A.domain`. -/
theorem stoneEvolution_apply_hasDerivAt_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) :
    HasDerivAt (fun t : ℝ => stoneEvolution A hA t (x : H))
      ((-I : ℂ) • A x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add]
  simp only [stoneEvolution_zero, one_apply_eq_self]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨r, hr, hconv⟩ :=
    boundedSelfAdjointApproximation_strong_convergence A hA x (ε / 3) hε3
  have hgen :
      ‖boundedSelfAdjointApproximation A hA r hr (x : H) - A x‖ < ε / 3 :=
    hconv r le_rfl hr
  have hderiv :
      HasDerivAt
        (fun t : ℝ => resolventApproximationEvolution A hA r hr t (x : H))
        ((-I : ℂ) • boundedSelfAdjointApproximation A hA r hr (x : H)) 0 := by
    have h :=
      resolventApproximationEvolution_apply_hasDerivAt A hA r hr 0 (x : H)
    rw [resolventApproximationEvolution_zero, one_mul] at h
    exact h
  have hslope := hderiv.tendsto_slope_zero
  have happ := (Metric.tendsto_nhds.mp hslope) (ε / 3) hε3
  filter_upwards [happ, self_mem_nhdsWithin] with t htapp htmem
  have ht : t ≠ 0 := by
    simpa using htmem
  have hfirst' :
      dist
          (t⁻¹ • (stoneEvolution A hA t (x : H) - (x : H)))
          (t⁻¹ • (resolventApproximationEvolution A hA r hr t (x : H) - (x : H))) <
        ε / 3 := by
    rw [dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul]
    change |t⁻¹| *
      ‖stoneEvolution A hA t (x : H) -
        resolventApproximationEvolution A hA r hr t (x : H)‖ < ε / 3
    rw [abs_inv]
    apply lt_of_le_of_lt ?_ hgen
    apply (inv_mul_le_iff₀ (abs_pos.mpr ht)).2
    simpa only [mul_comm] using
      norm_stoneEvolution_sub_resolventApproximationEvolution_le A hA r hr t x
  have hsecond :
      dist
          (t⁻¹ • (resolventApproximationEvolution A hA r hr t (x : H) - (x : H)))
          ((-I : ℂ) • boundedSelfAdjointApproximation A hA r hr (x : H)) <
        ε / 3 := by
    simpa [resolventApproximationEvolution_zero] using htapp
  have hthird :
      dist ((-I : ℂ) • boundedSelfAdjointApproximation A hA r hr (x : H))
          ((-I : ℂ) • A x) < ε / 3 := by
    rw [dist_eq_norm, ← smul_sub, norm_smul]
    simpa using hgen
  have htri := dist_triangle4
    (t⁻¹ • (stoneEvolution A hA t (x : H) - (x : H)))
    (t⁻¹ • (resolventApproximationEvolution A hA r hr t (x : H) - (x : H)))
    ((-I : ℂ) • boundedSelfAdjointApproximation A hA r hr (x : H))
    ((-I : ℂ) • A x)
  exact lt_of_le_of_lt htri (by linarith)

/-- A differentiable Stone orbit at zero must belong to the original generator domain.
Apply a bounded nonreal resolvent to the derivative, then use its inverse identity.
This recovers the domain without a spectral-measure construction. -/
theorem mem_domain_of_stoneEvolution_hasDerivAt_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x v : H)
    (hv : HasDerivAt (fun t : ℝ => stoneEvolution A hA t x) v 0) :
    x ∈ A.domain := by
  let z : ℂ := I
  have hz : z.im ≠ 0 := by simpa [z] using I_im_ne_zero
  let R : H →L[ℂ] H := nonrealResolvent A hA z hz
  let rx : A.domain := ⟨R x, nonrealResolvent_mem_domain A hA z hz x⟩
  have hcomm : (fun t : ℝ => R (stoneEvolution A hA t x)) =
      (fun t : ℝ => stoneEvolution A hA t (R x)) := by
    funext t
    exact (stoneEvolution_nonrealResolvent_apply A hA t z hz x).symm
  have hmapped := (R.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hv
  have hmapped' : HasDerivAt (fun t : ℝ => R (stoneEvolution A hA t x)) (R v) 0 :=
    hmapped
  rw [hcomm] at hmapped'
  have hderiv : R v = (-I : ℂ) • A rx :=
    hmapped'.unique (stoneEvolution_apply_hasDerivAt_zero A hA rx)
  have hgen : I • R v = A rx := by
    rw [hderiv, smul_smul]
    simp
  have hrepr : R (z • x - I • v) = x := by
    rw [R.map_sub, R.map_smul, R.map_smul, hgen]
    exact smul_sub_apply_nonrealResolvent A hA z hz x
  rw [← hrepr]
  exact nonrealResolvent_mem_domain A hA z hz _

/-- The domain of a self-adjoint generator is exactly the set of vectors with a
strongly differentiable Stone orbit at zero (the generator-domain part of Stone's theorem). -/
theorem mem_domain_iff_stoneEvolution_differentiableAt_zero
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : H) :
    x ∈ A.domain ↔ DifferentiableAt ℝ (fun t : ℝ => stoneEvolution A hA t x) 0 := by
  constructor
  · intro hx
    exact (stoneEvolution_apply_hasDerivAt_zero A hA ⟨x, hx⟩).differentiableAt
  · intro hx
    exact mem_domain_of_stoneEvolution_hasDerivAt_zero A hA x _ hx.hasDerivAt

/-- Taking the strong derivative generator of the Stone group recovers exactly the
original self-adjoint operator, including its domain. -/
theorem unitaryGroupGenerator_stoneEvolutionUnitaryGroup
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    unitaryGroupGenerator (stoneEvolutionUnitaryGroup A hA) = A := by
  apply LinearPMap.ext
  · ext x
    rw [mem_unitaryGroupGenerator_domain_iff,
      mem_domain_iff_stoneEvolution_differentiableAt_zero A hA]
    rfl
  · intro x hxU hxA
    have hu := unitaryGroupGenerator_hasDerivAt_zero (stoneEvolutionUnitaryGroup A hA) ⟨x, hxU⟩
    have ha := stoneEvolution_apply_hasDerivAt_zero A hA ⟨x, hxA⟩
    simp only [stoneEvolutionUnitaryGroup_apply] at hu
    have heq := hu.unique ha
    simpa [smul_smul] using congrArg (fun y : H => I • y) heq

/-- A self-adjoint operator is uniquely determined by its Stone evolution, since
the exact strong derivative generator recovers it. -/
theorem eq_of_stoneEvolution_eq
    (A B : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (h : stoneEvolution A hA = stoneEvolution B hB) : A = B := by
  have hg : stoneEvolutionUnitaryGroup A hA = stoneEvolutionUnitaryGroup B hB := by
    apply MonoidHom.ext
    intro t
    apply Subtype.ext
    exact congrFun h t.toAdd
  calc
    A = unitaryGroupGenerator (stoneEvolutionUnitaryGroup A hA) :=
      (unitaryGroupGenerator_stoneEvolutionUnitaryGroup A hA).symm
    _ = unitaryGroupGenerator (stoneEvolutionUnitaryGroup B hB) := congrArg unitaryGroupGenerator hg
    _ = B := unitaryGroupGenerator_stoneEvolutionUnitaryGroup B hB

/-- The limiting evolution satisfies its strong generator equation at arbitrary time, with the
right-hand side written as the evolved generator. -/
private theorem stoneEvolution_apply_hasDerivAt_intertwined
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) (s : ℝ) :
    HasDerivAt (fun t : ℝ => stoneEvolution A hA t (x : H))
      ((-I : ℂ) • stoneEvolution A hA s (A x)) s := by
  have hzero := stoneEvolution_apply_hasDerivAt_zero A hA x
  have hmapped :=
    ((stoneEvolution A hA s).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hzero
  have htranslated :
      HasDerivAt
        (fun h : ℝ => stoneEvolution A hA (s + h) (x : H))
        ((-I : ℂ) • stoneEvolution A hA s (A x)) 0 := by
    convert hmapped using 1
    · funext h
      rw [stoneEvolution_add]
      rfl
    · exact ((stoneEvolution A hA s).map_smul _ _).symm
  have hshift :=
    htranslated.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (by simp)
  simpa [Function.comp_def] using hshift

/-- Strong Stone derivative on the preserved generator domain. -/
theorem stoneEvolution_apply_hasDerivAt
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) (t : ℝ) :
    HasDerivAt (fun s : ℝ => stoneEvolution A hA s (x : H))
      ((-I : ℂ) •
        A ⟨stoneEvolution A hA t (x : H),
          stoneEvolution_mem_domain A hA t x⟩) t := by
  have h := stoneEvolution_apply_hasDerivAt_intertwined A hA x t
  rw [stoneEvolution_apply_domain A hA t x]
  exact h

/-- Reparametrizing Stone evolution by physical time gives the normalized
Schrödinger derivative on the same operator domain. The parameter scale is
explicit; no second self-adjoint generator or Stone construction is needed. -/
theorem stoneEvolution_apply_hasDerivAt_div
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) (hbar t : ℝ) :
    HasDerivAt (fun s : ℝ => stoneEvolution A hA (s / hbar) (x : H))
      ((-(Complex.I / (hbar : ℂ))) •
        A ⟨stoneEvolution A hA (t / hbar) (x : H),
          stoneEvolution_mem_domain A hA (t / hbar) x⟩) t := by
  have hU := stoneEvolution_apply_hasDerivAt A hA x (t / hbar)
  have hscale : HasDerivAt (fun s : ℝ => s / hbar) (1 / hbar) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const hbar⁻¹
  have hcoeff : (hbar⁻¹ : ℝ) • (-Complex.I : ℂ) =
      -(Complex.I / (hbar : ℂ)) := by
    change ((hbar⁻¹ : ℝ) : ℂ) * (-Complex.I) = _
    rw [show ((hbar⁻¹ : ℝ) : ℂ) = (hbar : ℂ)⁻¹ from RCLike.ofReal_inv hbar]
    ring
  simpa only [one_div, ← smul_assoc, hcoeff, Function.comp_def] using hU.scomp t hscale


/-- A Stone orbit preserves vector norms under either direction of time. -/
private theorem norm_stoneEvolution_orbit
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (t : ℝ) (x : H) :
    ‖stoneEvolution A hA t x‖ = ‖x‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (stoneEvolutionUnitaryGroup A hA (Multiplicative.ofAdd t)).property x

open MeasureTheory Set in
private theorem integrableOn_exp_smul_stoneEvolution_mul_Ioi
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : 0 < z.im)
    (s : ℝ) (x : H) :
    IntegrableOn (fun t : ℝ => Complex.exp (t • (I * z)) • stoneEvolution A hA (s * t) x)
      (Ioi 0) := by
  have hcont : Continuous
      (fun t : ℝ => Complex.exp (t • (I * z)) • stoneEvolution A hA (s * t) x) :=
    (Complex.continuous_exp.comp (continuous_id.smul continuous_const)).smul
      ((stoneEvolution_apply_continuous A hA x).comp (continuous_const.mul continuous_id))
  have hre : (I * z).re + 0 < 0 := by simpa using neg_lt_zero.mpr hz
  apply NormedSpace.integrableOn_of_norm_le_exp_mul _ ‖x‖ ((I * z).re + 0) hre
    hcont.aestronglyMeasurable
  intro t _
  apply NormedSpace.norm_exp_smul_le_of_norm_le_exp_mul
  rw [norm_stoneEvolution_orbit, zero_mul, Real.exp_zero, mul_one]

open MeasureTheory Set in
/-- The positive-time Stone orbit is Bochner integrable after exponential damping
in the upper half-plane. -/
theorem integrableOn_exp_smul_stoneEvolution_Ioi
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : 0 < z.im) (x : H) :
    IntegrableOn (fun t : ℝ => Complex.exp (t • (I * z)) • stoneEvolution A hA t x)
      (Ioi 0) := by
  simpa only [one_mul] using integrableOn_exp_smul_stoneEvolution_mul_Ioi A hA z hz 1 x

open MeasureTheory Set in
/-- A single reparameterized orbit proof supplies both halves of the resolvent.
For time scaling `s`, the damped phase has spectral parameter `s z`. -/
private theorem nonrealResolvent_apply_eq_laplace_integral_mul
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im ≠ 0)
    (s : ℝ) (hs : 0 < ((s : ℂ) * z).im) (x : H) :
    nonrealResolvent A hA z hz x =
      (-((s : ℂ) * I)) • ∫ t in Ioi (0 : ℝ),
        Complex.exp (t • (I * ((s : ℂ) * z))) • stoneEvolution A hA (s * t) x := by
  let y : A.domain := ⟨nonrealResolvent A hA z hz x, nonrealResolvent_mem_domain A hA z hz x⟩
  let w : ℂ := I * ((s : ℂ) * z)
  let k : ℂ := -((s : ℂ) * I)
  let f (t : ℝ) := stoneEvolution A hA (s * t) (y : H)
  let g (t : ℝ) := k • stoneEvolution A hA (s * t) x
  have hAy : A y = z • (y : H) - x := by
    have hshift : z • (y : H) - A y = x := smul_sub_apply_nonrealResolvent A hA z hz x
    calc
      A y = z • (y : H) - (z • (y : H) - A y) := by abel
      _ = _ := by rw [hshift]
  have hd (t : ℝ) : HasDerivAt f (-(w • f t) - g t) t := by
    have ht : HasDerivAt (fun τ : ℝ => s * τ) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    have h := (stoneEvolution_apply_hasDerivAt_intertwined A hA y (s * t)).scomp t ht
    have hu : HasDerivAt f
        (((s : ℂ) * (-I : ℂ)) • stoneEvolution A hA (s * t) (A y)) t := by
      simpa only [f, Function.comp_def, ← Complex.coe_smul, smul_smul] using h
    apply hu.congr_deriv
    rw [hAy, (stoneEvolution A hA (s * t)).map_sub, (stoneEvolution A hA (s * t)).map_smul]
    dsimp only [w, k, f, g]
    module
  have hc : w.re + 0 < 0 := by simpa [w] using neg_lt_zero.mpr hs
  have hg : Continuous g := continuous_const.smul
    ((stoneEvolution_apply_continuous A hA x).comp (continuous_const.mul continuous_id))
  have h := NormedSpace.integral_exp_smul_eq_initial_of_hasDerivAt w f g
    ‖(y : H)‖ (‖k‖ * ‖x‖) 0 hc hd hg
    (fun t _ => by simp only [f, norm_stoneEvolution_orbit, zero_mul, Real.exp_zero, mul_one, le_refl])
    (fun t _ => by simp only [g, norm_smul, norm_stoneEvolution_orbit, zero_mul, Real.exp_zero, mul_one, le_refl])
  have heq : (fun t : ℝ => Complex.exp (t • w) • g t) =
      fun t : ℝ => k • (Complex.exp (t • w) • stoneEvolution A hA (s * t) x) := by
    funext t
    dsimp only [g]
    rw [smul_smul, smul_smul, mul_comm]
  rw [heq, integral_smul] at h
  simpa only [f, w, k, mul_zero, stoneEvolution_zero, one_apply_eq_self] using h.symm

open MeasureTheory Set in
/-- Upper-half-plane resolvent as the positive-time vectorwise Laplace integral,
with convention `R(z) = (z - A)⁻¹` (Engel–Nagel, II.1.10). -/
theorem nonrealResolvent_apply_eq_laplace_integral
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : 0 < z.im) (x : H) :
    nonrealResolvent A hA z (ne_of_gt hz) x =
      (-I : ℂ) • ∫ t in Ioi (0 : ℝ), Complex.exp (t • (I * z)) • stoneEvolution A hA t x := by
  simpa using nonrealResolvent_apply_eq_laplace_integral_mul A hA z (ne_of_gt hz)
    1 (by simpa using hz) x

open MeasureTheory Set in
/-- The negative-time Stone orbit is Bochner integrable after exponential damping
in the lower half-plane (written with a positive integration variable). -/
theorem integrableOn_exp_smul_stoneEvolution_neg_Ioi
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im < 0) (x : H) :
    IntegrableOn (fun t : ℝ => Complex.exp (t • (I * (-z))) • stoneEvolution A hA (-t) x)
      (Ioi 0) := by
  simpa using integrableOn_exp_smul_stoneEvolution_mul_Ioi A hA (-z)
    (by simpa using neg_pos.mpr hz) (-1) x

open MeasureTheory Set in
/-- Lower-half-plane resolvent as the negative-time vectorwise Laplace integral,
with a positive integration variable and convention `R(z) = (z - A)⁻¹`. -/
theorem nonrealResolvent_apply_eq_laplace_integral_neg_time
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (z : ℂ) (hz : z.im < 0) (x : H) :
    nonrealResolvent A hA z (ne_of_lt hz) x =
      I • ∫ t in Ioi (0 : ℝ), Complex.exp (t • (I * (-z))) • stoneEvolution A hA (-t) x := by
  simpa using nonrealResolvent_apply_eq_laplace_integral_mul A hA z (ne_of_lt hz)
    (-1) (by simpa using neg_pos.mpr hz) x

open MeasureTheory Set in
/-- On a bounded realization, the vectorwise Stone Laplace integral agrees with evaluation
of the operator-norm Bochner integral. Both resolvents use the same spectral shift convention. -/
theorem integral_stoneEvolution_eq_integral_boundedEvolution_apply
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (hAB : ∀ x : A.domain, A x = B (x : H))
    (z : ℂ) (hz : 0 < z.im) (hres : z ∈ resolventSet ℂ B) (x : H) :
    (∫ t : ℝ in Ioi 0, Complex.exp (t • (I * z)) • stoneEvolution A hA t x) =
      (∫ t : ℝ in Ioi 0, Complex.exp (I * z * (t : ℂ)) • boundedEvolution B t) x := by
  have he := congrArg (fun T : H →L[ℂ] H => T x)
    (nonrealResolvent_eq_resolvent_of_apply_eq A hA B hAB z (ne_of_gt hz) hres)
  change nonrealResolvent A hA z (ne_of_gt hz) x = resolvent B z x at he
  rw [nonrealResolvent_apply_eq_laplace_integral A hA z hz,
    resolvent_eq_integral_boundedEvolution B hB z hz] at he
  simpa [smul_smul] using congrArg (fun v : H => I • v) he

/-- Stone evolution multiplies a real-energy eigenvector by its scalar Schrödinger phase. The
generator may be unbounded; only the eigenvector is required to lie in its domain. -/
theorem stoneEvolution_eigenvector
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) (E : ℝ)
    (hx : A x = (E : ℂ) • (x : H)) (t : ℝ) :
    stoneEvolution A hA t (x : H) =
      Complex.exp (t • ((-I : ℂ) * (E : ℂ))) • (x : H) := by
  let f (s : ℝ) := stoneEvolution A hA s (x : H)
  let c : ℂ := (-I : ℂ) * (E : ℂ)
  have hf (s : ℝ) : HasDerivAt f (c • f s) s := by
    have h := stoneEvolution_apply_hasDerivAt_intertwined A hA x s
    rw [hx, (stoneEvolution A hA s).map_smul, smul_smul] at h
    exact h
  simpa only [f, c, ← Complex.exp_eq_exp_ℂ, stoneEvolution_zero, one_apply_eq_self] using
    NormedSpace.eq_exp_smul_initial_of_hasDerivAt c f hf t

/-- A real-energy eigenvector has time-independent bounded-observable expectations under Stone
evolution. No domain assumption is imposed on the observable. -/
theorem inner_stoneEvolution_eigenvector
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (x : A.domain) (E : ℝ)
    (hx : A x = (E : ℂ) • (x : H)) (B : H →L[ℂ] H) (t : ℝ) :
    inner ℂ (stoneEvolution A hA t (x : H))
        (B (stoneEvolution A hA t (x : H))) = inner ℂ (x : H) (B (x : H)) := by
  rw [stoneEvolution_eigenvector A hA x E hx t, B.map_smul,
    inner_smul_left, inner_smul_right, ← mul_assoc]
  have hnorm : ‖Complex.exp (t • ((-I : ℂ) * (E : ℂ)))‖ = 1 := by
    rw [Complex.norm_exp]
    change Real.exp (RCLike.re (t • ((-I : ℂ) * (E : ℂ)))) = 1
    rw [RCLike.smul_re]
    simp [Complex.mul_re]
  rw [Complex.conj_mul', hnorm]
  norm_num

/-- Integrating the exact generator of a strongly continuous one-parameter unitary
group recovers the original group. Together with generator recovery and self-adjointness
this is Stone's correspondence, with `U(t) = exp(-i t A)`. -/
theorem stoneEvolutionUnitaryGroup_unitaryGroupGenerator
    (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))
    (hU : ∀ x : H, Continuous (fun t : ℝ => (U (Multiplicative.ofAdd t) : H →L[ℂ] H) x)) :
    stoneEvolutionUnitaryGroup (unitaryGroupGenerator U)
      (unitaryGroupGenerator_isSelfAdjoint U hU) = U := by
  let A := unitaryGroupGenerator U
  let hA : IsSelfAdjoint A := unitaryGroupGenerator_isSelfAdjoint U hU
  let V (t : ℝ) : H →L[ℂ] H := U (Multiplicative.ofAdd t)
  have hVzero : V 0 = 1 := congrArg Subtype.val U.map_one
  have hdense : Dense (A.domain : Set H) := unitaryGroupGenerator_denseDomain U hU
  apply MonoidHom.ext
  intro t
  apply Subtype.ext
  change stoneEvolution A hA t.toAdd = V t.toAdd
  apply ContinuousLinearMap.ext_on hdense
  intro x hx
  let xd : A.domain := ⟨x, hx⟩
  have hinner (s : ℝ) : HasDerivAt (fun r : ℝ =>
      inner ℂ (stoneEvolution A hA r x) (V r x)) 0 s := by
    let u : A.domain := ⟨stoneEvolution A hA s x, stoneEvolution_mem_domain A hA s xd⟩
    let v : A.domain := ⟨V s x, unitaryGroupGenerator_mem_domain U xd s⟩
    have hu : HasDerivAt (fun r : ℝ => stoneEvolution A hA r x)
        ((-I : ℂ) • A u) s := stoneEvolution_apply_hasDerivAt A hA xd s
    have hv : HasDerivAt (fun r : ℝ => V r x) ((-I : ℂ) • A v) s := by
      have h := unitaryGroupGenerator_hasDerivAt U xd s
      have heq : A v = V s (A xd) := unitaryGroupGenerator_apply_domain U xd s
      rw [heq]
      exact h
    have hsymm := unitaryGroupGenerator_isFormalAdjoint U u v
    change inner ℂ (A u) (V s x) = inner ℂ (stoneEvolution A hA s x) (A v) at hsymm
    simpa [inner_smul_left, inner_smul_right, hsymm] using hu.inner ℂ hv
  have hmix (s : ℝ) :
      inner ℂ (stoneEvolution A hA s x) (V s x) = inner ℂ x x := by
    have hc := is_const_of_deriv_eq_zero
      (fun r => (hinner r).differentiableAt) (fun r => (hinner r).deriv) s 0
    simpa [stoneEvolution_zero, hVzero] using hc
  let u := stoneEvolution A hA t.toAdd x
  let v := V t.toAdd x
  have huu : inner ℂ u u = inner ℂ x x :=
    Unitary.inner_map_map (stoneEvolutionUnitaryGroup A hA t) x x
  have hvv : inner ℂ v v = inner ℂ x x := Unitary.inner_map_map (U t) x x
  have huv : inner ℂ u v = inner ℂ x x := hmix t.toAdd
  have hvu : inner ℂ v u = inner ℂ x x := by
    rw [← inner_conj_symm, huv]
    simp
  have hz : inner ℂ (u - v) (u - v) = 0 := by
    simp only [inner_sub_left, inner_sub_right, huu, hvv, huv, hvu, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)

end

end LinearPMap
