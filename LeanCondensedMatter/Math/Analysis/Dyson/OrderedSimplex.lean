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
      have hmap : IntervalIntegrable (fun x => L (V x * coeff V n x))
          MeasureTheory.volume 0 β :=
        (L.continuous.comp (hV.mul (continuous_coeff hV n))).intervalIntegrable 0 β
      have boundary (t : ℝ) :
          orderedSimplexIntegral n t (fun rest =>
            L ((List.ofFn (fun i => -V ((Fin.cons t rest : Fin (n + 1) → ℝ) i))).prod)) =
          -L (V t * coeff V n t) := by
        let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) (-V t))
        simpa [M, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', neg_mul, map_neg] using
          ih (L := M) (β := t)
      have houter := ((L.continuous.comp (hV.mul (continuous_coeff hV n))).neg.congr
        (fun t => (boundary t).symm)).intervalIntegrable 0 β (μ := MeasureTheory.volume)
      rw [orderedSimplexIntegral_succ n β (fun σ => L ((List.ofFn (fun i => -V (σ i))).prod)) houter,
        coeff_succ _ _ _ (Admissible.of_continuousOn hV.continuousOn),
        map_neg, ← L.intervalIntegral_comp_comm hInt, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ => boundary t


private theorem integral_map_shifted_coeff_succ (V : ℝ → A) (hV : Continuous V)
    (L : A →L[ℂ] ℂ) (C : A) (n : ℕ) (c β : ℝ) :
    (∫ t in c..β, L ((-V t) * (coeff (fun s => V (c + s)) n (t - c) * C))) =
      L (coeff (fun s => V (c + s)) (n + 1) (β - c) * C) := by
  let W : ℝ → A := fun s => V (c + s)
  let M : A →L[ℂ] ℂ := L.comp (((ContinuousLinearMap.mul ℂ A).flip) C)
  have hW : Continuous W := hV.comp (continuous_const.add continuous_id)
  let F : ℝ → ℂ := fun s => M ((-W s) * coeff W n s)
  have hc : Continuous F := M.continuous.comp (hW.neg.mul (continuous_coeff hW n))
  have hi := hc.intervalIntegrable 0 (β - c) (μ := MeasureTheory.volume)
  have hs := (hc.comp (continuous_id.sub (continuous_const (y := c)))).intervalIntegrable c β
    (μ := MeasureTheory.volume)
  have hl : IntervalIntegrable
      (fun t => L (-V t * (coeff (fun s => V (c + s)) n (t - c) * C))) MeasureTheory.volume c β :=
    (L.continuous.comp (hV.neg.mul (((continuous_coeff hW n).comp
      (continuous_id.sub (continuous_const (y := c)))).mul_const C))).intervalIntegrable c β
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
      have _hmap : IntervalIntegrable (fun t => M (W t * coeff W n t))
          MeasureTheory.volume 0 (β - c) :=
        (M.continuous.comp (hW.mul (continuous_coeff hW n))).intervalIntegrable 0 (β - c)
      rw [coeff_succ _ _ _ (Admissible.of_continuousOn hW.continuousOn), map_neg, ← M.intervalIntegral_comp_comm hInt,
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
          have boundary (t : ℝ) :
              orderedSimplexCutIntegral n k c t (fun rest =>
                let xs := List.ofFn (fun i => -V ((Fin.cons t rest : Fin (n + 1) → ℝ) i))
                L ((xs.take (k + 1)).prod * B * (xs.drop (k + 1)).prod)) =
              L ((-V t) * (coeff (fun s => V (c + s)) k (t - c) * B * coeff V (n - k) c)) := by
            let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) (-V t))
            simpa [M, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, mul_assoc,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
              ih (L := M) (k := k) hkn (β := t)
          have hW : Continuous (fun s => V (c + s)) := hV.comp (continuous_const.add continuous_id)
          have hc := (continuous_coeff hW k).comp (continuous_id.sub (continuous_const (y := c)))
          have hg := L.continuous.comp (hV.neg.mul ((hc.mul_const B).mul_const (coeff V (n - k) c)))
          have hinner := hg.intervalIntegrable c β (μ := MeasureTheory.volume)
          have houter := (hg.congr (fun t => (boundary t).symm)).intervalIntegrable c β
            (μ := MeasureTheory.volume)
          rw [orderedSimplexCutIntegral, intervalIntegral.integral_congr (fun t _ => boundary t)]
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
          let D := coeff (fun s => V (c + s)) m (d - c) * C * coeff V (n - k - m) c
          have boundary (t : ℝ) :
              orderedSimplexTwoCutIntegral n k m c d t (fun rest =>
                let xs := List.ofFn (fun i => -V ((Fin.cons t rest : Fin (n + 1) → ℝ) i))
                L ((xs.take (k + 1)).prod * B *
                  (((xs.drop (k + 1)).take m).prod * C * (xs.drop (k + 1 + m)).prod))) =
              L ((-V t) * (coeff (fun s => V (d + s)) k (t - d) * B * D)) := by
            let M : A →L[ℂ] ℂ := L.comp ((ContinuousLinearMap.mul ℂ A) (-V t))
            simpa [M, D, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, Nat.succ_add, mul_assoc,
              ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply'] using
              ih (L := M) (k := k) hkn (β := t)
          have hW : Continuous (fun s => V (d + s)) := hV.comp (continuous_const.add continuous_id)
          have hc := (continuous_coeff hW k).comp (continuous_id.sub (continuous_const (y := d)))
          have hg := L.continuous.comp (hV.neg.mul ((hc.mul_const B).mul_const D))
          have hinner := hg.intervalIntegrable d β (μ := MeasureTheory.volume)
          have houter := (hg.congr (fun t => (boundary t).symm)).intervalIntegrable d β
            (μ := MeasureTheory.volume)
          rw [orderedSimplexTwoCutIntegral, intervalIntegral.integral_congr (fun t _ => boundary t)]
          simpa only [D, mul_assoc, Nat.succ_sub_succ_eq_sub] using
            integral_map_shifted_coeff_succ V hV L (B * D) k d β

end
end Dyson
