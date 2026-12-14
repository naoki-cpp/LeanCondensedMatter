import LeanCondensedMatter.Math.OperatorTheory.POVM.Basic
import Mathlib.RingTheory.Idempotents
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Module
import Mathlib.MeasureTheory.Measure.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Strongly normalized effect and projection families

A family of positive operators that sums strongly to the identity induces the same
general POVM on any measurable outcome space. Subseries define the event operators;
Hellinger–Toeplitz gives continuity of the positive everywhere-defined linear maps.
Orthogonal projection families give projection-valued measures.
-/

noncomputable section

open MeasureTheory ContinuousLinearMap
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : Type*}

namespace POVM

variable (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)

private def effectSubseries (s : Set M) : H →ₗ[ℂ] H where
  toFun x := ∑' m : s, F m x
  map_add' x y := by
    simp only [map_add]
    exact ((hnorm x).summable.subtype (· ∈ s)).tsum_add
      ((hnorm y).summable.subtype (· ∈ s))
  map_smul' r x := by
    simp only [map_smul, RingHom.id_apply]
    exact ((hnorm x).summable.subtype (· ∈ s)).tsum_const_smul r

private theorem eventDiagonal_hasSum (s : Set M) (x : H) :
    HasSum (fun m : s => (diagonalExpectationValue (F m) (hF m).isSelfAdjoint x : ℂ))
      (inner ℂ x (effectSubseries F hnorm s x)) :=
  HasSum.congr_fun
    ((innerSL ℂ x).hasSum ((hnorm x).summable.subtype (· ∈ s)).hasSum)
    (fun m => coe_diagonalExpectationValue_right (F m) (hF m).isSelfAdjoint x)

private theorem eventDiagonal (s : Set M) (x : H) :
    inner ℂ x (effectSubseries F hnorm s x) =
      Complex.ofReal (∑' m : s, diagonalExpectationValue (F m) (hF m).isSelfAdjoint x) :=
  (eventDiagonal_hasSum F hF hnorm s x).tsum_eq.symm.trans (Complex.ofReal_tsum _).symm

variable [MeasurableSpace M]

private def effectMeasure (x : H) : Measure M :=
  Measure.sum fun m =>
    ENNReal.ofReal (diagonalExpectationValue (F m) (hF m).isSelfAdjoint x) • Measure.dirac m

include hnorm in
private theorem effectMeasure_apply (s : Set M) (hs : MeasurableSet s) (x : H) :
    effectMeasure F hF x s =
      ENNReal.ofReal (∑' m : s, diagonalExpectationValue (F m) (hF m).isSelfAdjoint x) := by
  let d : M → ℝ := fun m => diagonalExpectationValue (F m) (hF m).isSelfAdjoint x
  have hsum : Summable (fun m : s => d m) :=
    Complex.summable_ofReal.mp (eventDiagonal_hasSum F hF hnorm s x).summable
  change (Measure.sum fun m => ENNReal.ofReal (d m) • Measure.dirac m) s = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun m : s => diagonalExpectationValue_nonneg _ (hF m) x) hsum,
    Measure.sum_apply _ hs, tsum_subtype s (fun m : M => ENNReal.ofReal (d m))]
  apply tsum_congr
  intro m
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  by_cases hm : m ∈ s <;> simp [hm]

/-- Build a general POVM from a strongly normalized family of positive effects. -/
def ofEffects : POVM H M where
  vectorMeasure := effectMeasure F hF
  vectorMeasure_univ x := by
    rw [effectMeasure_apply F hF hnorm _ MeasurableSet.univ x]
    apply congrArg ENNReal.ofReal
    have h := eventDiagonal F hF hnorm Set.univ x
    have he : effectSubseries F hnorm Set.univ x = x :=
      (tsum_univ (fun m : M => F m x)).trans (hnorm x).tsum_eq
    rw [he] at h
    exact (congrArg Complex.re h).symm.trans (inner_self_eq_norm_sq (𝕜 := ℂ) x)
  eventLinear s _ := effectSubseries F hnorm s
  eventLinear_diagonal s hs x := by
    rw [measureReal_def, effectMeasure_apply F hF hnorm s hs x,
      ENNReal.toReal_ofReal (tsum_nonneg (fun m : s => diagonalExpectationValue_nonneg _ (hF m) x))]
    rw [← inner_conj_symm (effectSubseries F hnorm s x) x, eventDiagonal F hF hnorm]
    simp

/-- The event operator acts by the convergent subseries of the original effects. -/
theorem ofEffects_effect_apply (s : Set M) (hs : MeasurableSet s) (x : H) :
    (ofEffects F hF hnorm).effect s x = ∑' m : s, F m x := by
  rw [(ofEffects F hF hnorm).effect_apply s hs]
  rfl

/-- Singleton effects recover the supplied family. -/
@[simp]
theorem ofEffects_E [MeasurableSingletonClass M] (m : M) : (ofEffects F hF hnorm).E m = F m := by
  ext x
  rw [E, ofEffects_effect_apply F hF hnorm _ (measurableSet_singleton m)]
  exact tsum_singleton m (fun n : M => F n x)

end POVM

namespace PVM

variable [MeasurableSpace M] (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x) (hproj : OrthogonalIdempotents F)

/-- A strongly normalized family of mutually orthogonal projections induces a PVM. -/
def ofEffects : PVM H M := by
  classical
  refine { toPOVM := POVM.ofEffects F hF hnorm, effect_inter := ?_ }
  intro s t hs ht
  ext x
  have hterm (m : M) :
      F m (∑' n : t, F n x) = t.indicator (fun n => F n x) m := by
    rw [(F m).map_tsum (f := fun n : t => F n x) ((hnorm x).summable.subtype (· ∈ t))]
    change (∑' n : t, (F m * F n) x) = _
    rw [tsum_subtype t (fun n : M => (F m * F n) x), tsum_eq_single m]
    · simp only [Set.indicator_apply, hproj.mul_eq, ↓reduceIte]
    · intro n hn
      simp only [Set.indicator_apply, hproj.mul_eq, hn.symm, ↓reduceIte, zero_apply, ite_self]
  rw [mul_apply_eq_comp, POVM.ofEffects_effect_apply F hF hnorm s hs,
    POVM.ofEffects_effect_apply F hF hnorm t ht,
    POVM.ofEffects_effect_apply F hF hnorm _ (hs.inter ht),
    tsum_subtype s (fun m : M => F m (∑' n : t, F n x)), funext hterm,
    Set.indicator_indicator, tsum_subtype (s ∩ t) (fun m : M => F m x)]

@[simp]
theorem ofEffects_E [MeasurableSingletonClass M] (m : M) :
    (ofEffects F hF hnorm hproj).toPOVM.E m = F m :=
  POVM.ofEffects_E F hF hnorm m

end PVM

