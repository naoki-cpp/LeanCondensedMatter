import LeanCondensedMatter.Math.Analysis.Dyson.Series
import LeanCondensedMatter.Math.Analysis.OrderedSimplex.Cut

set_option linter.style.header false

/-!
# Ordered-simplex realization of Dyson coefficients

A continuous linear functional of the time-ordered signed interaction
product integrates to the functional of the corresponding Dyson coefficient.
Fixed-time sectors factor into ordered products of coefficients for the
translated interaction families, with arbitrary fixed operators between
the factors. No commutation of the interactions or insertions is required.
-/

namespace Dyson

noncomputable section

open intervalIntegral

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Testing the signed ordered interaction product by a continuous linear
functional commutes with its recursively defined Dyson coefficient. -/
theorem orderedSimplexIntegral_map_prod (V : ℝ → A) (hV : Continuous V)
    (L : A →L[ℂ] ℂ) (n : ℕ) (β : ℝ) :
    orderedSimplexIntegral n β
      (fun σ => L ((List.ofFn (fun i => -V (σ i))).prod)) =
      L (coeff V n β) := by
  induction n generalizing L β with
  | zero => simp
  | succ n ih =>
      have hInt : IntervalIntegrable (fun t => V t * coeff V n t)
          MeasureTheory.volume 0 β :=
        (hV.mul (continuous_coeff hV n)).intervalIntegrable 0 β
      rw [orderedSimplexIntegral_succ, coeff_succ, map_neg,
        ← L.intervalIntegral_comp_comm hInt, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) (-V t))
      simpa [M, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', neg_mul, map_neg] using
        ih (L := M) (β := t)

private theorem integral_map_shifted_coeff_succ (V : ℝ → A) (hV : Continuous V)
    (L : A →L[ℂ] ℂ) (C : A) (n : ℕ) (c β : ℝ) :
    (∫ t in c..β, L ((-V t) * (coeff (fun s => V (c + s)) n (t - c) * C))) =
      L (coeff (fun s => V (c + s)) (n + 1) (β - c) * C) := by
  let W : ℝ → A := fun s => V (c + s)
  let M : A →L[ℂ] ℂ := L.comp (((ContinuousLinearMap.mul ℂ A).flip) C)
  have hW : Continuous W := hV.comp (continuous_const.add continuous_id)
  let F : ℝ → ℂ := fun s => M ((-W s) * coeff W n s)
  calc
    _ = ∫ t in c..β, F (t - c) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp [F, M, W, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]
    _ = ∫ t in (0 : ℝ)..(β - c), F t := by
      rw [intervalIntegral.integral_comp_sub_right F c, sub_self]
    _ = M (coeff W (n + 1) (β - c)) := by
      have hInt : IntervalIntegrable (fun t => W t * coeff W n t)
          MeasureTheory.volume 0 (β - c) :=
        (hW.mul (continuous_coeff hW n)).intervalIntegrable 0 (β - c)
      rw [coeff_succ, map_neg, ← M.intervalIntegral_comp_comm hInt,
        ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      simp [F, neg_mul, map_neg]
    _ = _ := rfl

/-- For a fixed upper cardinality, the cut integral of an ordered product
with one inserted operator factors into the two interval Dyson coefficients.
The upper interaction is translated to start at the cut. -/
theorem orderedSimplexCutIntegral_map_prod (V : ℝ → A) (hV : Continuous V)
    (L : A →L[ℂ] ℂ) (B : A) (n k : ℕ) (hk : k ≤ n) (c β : ℝ) :
    orderedSimplexCutIntegral n k c β (fun σ =>
      let xs := List.ofFn (fun i => -V (σ i))
      L ((xs.take k).prod * B * (xs.drop k).prod)) =
      L (coeff (fun s => V (c + s)) k (β - c) * B * coeff V (n - k) c) := by
  induction n generalizing k L β with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp [orderedSimplexCutIntegral]
  | succ n ih =>
      cases k with
      | zero =>
          let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) B)
          simpa [orderedSimplexCutIntegral, M, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_apply'] using
            orderedSimplexIntegral_map_prod V hV M (n + 1) c
      | succ k =>
          have hkn : k ≤ n := by omega
          rw [orderedSimplexCutIntegral]
          calc
            _ = ∫ t in c..β,
                L ((-V t) * (coeff (fun s => V (c + s)) k (t - c) *
                  B * coeff V (n - k) c)) := by
              apply intervalIntegral.integral_congr
              intro t _
              let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) (-V t))
              simpa [M, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
                ih (L := M) (k := k) hkn (β := t)
            _ = _ := by
              simpa only [mul_assoc, Nat.succ_sub_succ_eq_sub] using
                integral_map_shifted_coeff_succ V hV L (B * coeff V (n - k) c) k c β

/-- A sector for two fixed insertion times factors into three interval
Dyson coefficients in the original operator order. Each interval has its
own translated interaction family; the lowest interval starts at zero. -/
theorem orderedSimplexTwoCutIntegral_map_prod (V : ℝ → A) (hV : Continuous V)
    (L : A →L[ℂ] ℂ) (B C : A) (n k m : ℕ) (hkm : k + m ≤ n) (c d β : ℝ) :
    orderedSimplexTwoCutIntegral n k m c d β (fun σ =>
      let xs := List.ofFn (fun i => -V (σ i))
      L ((xs.take k).prod * B * (((xs.drop k).take m).prod * C * (xs.drop (k + m)).prod))) =
      L (coeff (fun s => V (d + s)) k (β - d) * B *
        (coeff (fun s => V (c + s)) m (d - c) * C * coeff V (n - k - m) c)) := by
  induction n generalizing k L β with
  | zero =>
      have hk0 : k = 0 := by omega
      have hm0 : m = 0 := by omega
      subst k
      subst m
      simp [orderedSimplexTwoCutIntegral, orderedSimplexCutIntegral]
  | succ n ih =>
      cases k with
      | zero =>
          have hm : m ≤ n + 1 := by omega
          let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) B)
          simpa [orderedSimplexTwoCutIntegral, M, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.mul_apply'] using
            orderedSimplexCutIntegral_map_prod V hV M C (n + 1) m hm c d
      | succ k =>
          have hkn : k + m ≤ n := by omega
          rw [orderedSimplexTwoCutIntegral]
          calc
            _ = ∫ t in d..β, L ((-V t) *
                (coeff (fun s => V (d + s)) k (t - d) * B *
                  (coeff (fun s => V (c + s)) m (d - c) * C * coeff V (n - k - m) c))) := by
              apply intervalIntegral.integral_congr
              intro t _
              let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) (-V t))
              simpa [M, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Nat.succ_add, mul_assoc,
                ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
                ih (L := M) (k := k) hkn (β := t)
            _ = _ := by
              simpa only [mul_assoc, Nat.succ_sub_succ_eq_sub] using
                integral_map_shifted_coeff_succ V hV L
                  (B * (coeff (fun s => V (c + s)) m (d - c) * C *
                    coeff V (n - k - m) c)) k d β

end
end Dyson
