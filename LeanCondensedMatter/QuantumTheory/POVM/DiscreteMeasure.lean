import LeanCondensedMatter.QuantumTheory.POVM.PVM
import Mathlib.MeasureTheory.Measure.Dirac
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

namespace QuantumTheory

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
  rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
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

variable [MeasurableSpace M]

/-- A strongly normalized family of orthogonal projections induces a general PVM. -/
def ofEffects (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)
    (hidem : ∀ m, F m * F m = F m)
    (horth : ∀ m n, m ≠ n → F m * F n = 0) : PVM H M := by
  classical
  let P := POVM.ofEffects F hF hnorm
  refine { toPOVM := P, effect_inter := ?_ }
  intro s t hs ht
  have hterm (m : M) (x : H) :
      F m (P.effect t x) = t.indicator (fun n => F n x) m := by
    have hsum : HasSum (fun n : t => F m (F n x)) (F m (∑' n : t, F n x)) :=
      (F m).hasSum ((hnorm x).summable.subtype (· ∈ t)).hasSum
    rw [show P.effect t x = ∑' n : t, F n x from POVM.ofEffects_effect_apply F hF hnorm t ht x]
    rw [← hsum.tsum_eq, tsum_subtype t (fun n : M => F m (F n x))]
    rw [tsum_eq_single m]
    · by_cases hm : m ∈ t
      · simpa [Set.indicator_apply, hm] using
          congrArg (fun T : H →L[ℂ] H => T x) (hidem m)
      · simp [Set.indicator_apply, hm]
    · intro n hn
      have hz : F m (F n x) = 0 := by
        change (F m * F n) x = 0
        simp [horth m n hn.symm]
      simp [Set.indicator_apply, hz]
  ext x
  change P.effect s (P.effect t x) = P.effect (s ∩ t) x
  calc
    _ = ∑' m : s, F m (P.effect t x) := POVM.ofEffects_effect_apply F hF hnorm s hs _
    _ = ∑' m : s, t.indicator (fun n => F n x) m :=
      tsum_congr (fun m => hterm m x)
    _ = P.effect (s ∩ t) x := by
      rw [show P.effect (s ∩ t) x = ∑' m : (s ∩ t : Set M), F m x from
        POVM.ofEffects_effect_apply F hF hnorm _ (hs.inter ht) x]
      rw [tsum_subtype s (fun m : M => t.indicator (fun n => F n x) m),
        tsum_subtype (s ∩ t) (fun m : M => F m x)]
      apply tsum_congr
      intro m
      by_cases hs : m ∈ s <;> by_cases ht : m ∈ t <;>
        simp [Set.indicator_apply, Set.mem_inter_iff, hs, ht]

@[simp]
theorem ofEffects_E [MeasurableSingletonClass M] (F : M → H →L[ℂ] H) (hF : ∀ m, (F m).IsPositive)
    (hnorm : ∀ x : H, HasSum (fun m => F m x) x)
    (hidem : ∀ m, F m * F m = F m)
    (horth : ∀ m n, m ≠ n → F m * F n = 0) (m : M) :
    (ofEffects F hF hnorm hidem horth).toPOVM.E m = F m :=
  POVM.ofEffects_E F hF hnorm m

end PVM

end QuantumTheory
