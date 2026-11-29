import LeanCondensedMatter.QuantumTheory.POVM.Measure
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Strongly normalized effect families

A family of positive operators that sums strongly to the identity induces the same
general POVM on any measurable outcome space. Subseries define the event operators;
Hellinger–Toeplitz gives continuity of the positive everywhere-defined linear maps.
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

private def eventLinear (s : Set M) : H →ₗ[ℂ] H where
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
      (inner ℂ x (eventLinear F hnorm s x)) :=
  HasSum.congr_fun
    ((innerSL ℂ x).hasSum ((hnorm x).summable.subtype (· ∈ s)).hasSum)
    (fun m => coe_diagonalExpectationValue_right (F m) (hF m).isSelfAdjoint x)

private theorem eventDiagonal (s : Set M) (x : H) :
    inner ℂ x (eventLinear F hnorm s x) =
      Complex.ofReal (∑' m : s, diagonalExpectationValue (F m) (hF m).isSelfAdjoint x) :=
  (eventDiagonal_hasSum F hF hnorm s x).tsum_eq.symm.trans (Complex.ofReal_tsum _).symm

include hF in
private theorem eventLinear_positive (s : Set M) :
    (eventLinear F hnorm s).IsPositive := by
  rw [LinearMap.isPositive_iff_complex]
  intro x
  have h : inner ℂ (eventLinear F hnorm s x) x =
      Complex.ofReal (∑' m : s, diagonalExpectationValue (F m) (hF m).isSelfAdjoint x) := by
    rw [← inner_conj_symm (eventLinear F hnorm s x) x, eventDiagonal F hF hnorm]
    simp
  rw [h]
  constructor
  · simp
  · simpa using tsum_nonneg (fun m : s => diagonalExpectationValue_nonneg (F m) (hF m) x)

private def eventOperator (s : Set M) : H →L[ℂ] H :=
  ⟨eventLinear F hnorm s, (eventLinear_positive F hF hnorm s).isSymmetric.continuous⟩

private theorem eventOperator_positive (s : Set M) :
    (eventOperator F hF hnorm s).IsPositive :=
  (ContinuousLinearMap.isPositive_toLinearMap_iff _).mp (eventLinear_positive F hF hnorm s)

variable [MeasurableSpace M]

/-- Build a general POVM from a strongly normalized family of positive effects. -/
def ofEffects : POVM H M := by
  classical
  exact {
    effect := fun s => if MeasurableSet s then eventOperator F hF hnorm s else 0
    pos := fun s hs => by simpa only [ite_eq_left hs] using eventOperator_positive F hF hnorm s
    effect_nonmeasurable := fun s hs => ite_eq_right hs
    effect_univ := by
      rw [ite_eq_left MeasurableSet.univ]
      ext x
      change (∑' m : (Set.univ : Set M), F m x) = x
      exact (tsum_univ (fun m : M => F m x)).trans (hnorm x).tsum_eq
    vectorMeasure := fun x => Measure.sum fun m =>
      ENNReal.ofReal (diagonalExpectationValue (F m) (hF m).isSelfAdjoint x) • Measure.dirac m
    vectorMeasure_apply := by
      intro x s hs
      let d : M → ℝ := fun m => diagonalExpectationValue (F m) (hF m).isSelfAdjoint x
      have hd : ∀ m, 0 ≤ d m := fun m => diagonalExpectationValue_nonneg (F m) (hF m) x
      have hsum : Summable (fun m : s => d m) :=
        Complex.summable_ofReal.mp (eventDiagonal_hasSum F hF hnorm s x).summable
      have hdiag : diagonalExpectationValue
          (if MeasurableSet s then eventOperator F hF hnorm s else 0)
          (by simpa only [ite_eq_left hs] using (eventOperator_positive F hF hnorm s).isSelfAdjoint) x =
          ∑' m : s, d m := by
        apply Complex.ofReal_injective
        rw [coe_diagonalExpectationValue_right, ite_eq_left hs]
        exact eventDiagonal F hF hnorm s x
      change (Measure.sum fun m => ENNReal.ofReal (d m) • Measure.dirac m) s = _
      rw [hdiag, ENNReal.ofReal_tsum_of_nonneg (fun m : s => hd m) hsum,
        Measure.sum_apply _ hs, tsum_subtype s (fun m : M => ENNReal.ofReal (d m))]
      apply tsum_congr
      intro m
      rw [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
      by_cases hm : m ∈ s <;> simp [hm]
    }

/-- The event operator acts by the convergent subseries of the original effects. -/
theorem ofEffects_effect_apply (s : Set M) (hs : MeasurableSet s) (x : H) :
    (ofEffects F hF hnorm).effect s x = ∑' m : s, F m x := by
  classical
  change (if MeasurableSet s then eventOperator F hF hnorm s else 0) x = _
  rw [ite_eq_left hs]
  rfl

/-- Singleton effects recover the supplied family. -/
@[simp]
theorem ofEffects_E [MeasurableSingletonClass M] (m : M) : (ofEffects F hF hnorm).E m = F m := by
  ext x
  rw [E, ofEffects_effect_apply F hF hnorm _ (measurableSet_singleton m)]
  exact tsum_singleton m (fun n : M => F n x)

end POVM

end QuantumTheory
