import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

set_option linter.style.header false

/-!
# Coefficientwise sums of formal power series

A formal series in R⟦X⟧ need not converge at a field element. Coefficientwise
evaluation therefore takes a summability proof. The additive, scalar and
shift laws transport convergence witnesses, and the Cauchy-product law
uses absolute convergence. These results apply even when the evaluation
point does not satisfy the topological nilpotence condition of `PowerSeries.eval₂`.
-/

namespace PowerSeries

noncomputable section

open scoped BigOperators PowerSeries

variable {R : Type*} [NormedField R]

/-- Evaluate a formal power series at a point of convergence. -/
noncomputable def coefficientSum (f : R⟦X⟧) (x : R)
    (_hf : Summable (fun n : ℕ => PowerSeries.coeff n f * x ^ n)) : R :=
  ∑' n : ℕ, PowerSeries.coeff n f * x ^ n

/-- Absolutely convergent formal coefficient series multiply by the Cauchy-product law.
The sum witnesses give actual convergence, so completeness of the coefficient field
is not required. -/
theorem hasSum_coefficientSum_mul (f g : R⟦X⟧) (x : R)
    {a b : R}
    (hf : HasSum (fun n : ℕ => PowerSeries.coeff n f * x ^ n) a)
    (hg : HasSum (fun n : ℕ => PowerSeries.coeff n g * x ^ n) b)
    (hfn : Summable (fun n : ℕ => ‖PowerSeries.coeff n f * x ^ n‖))
    (hgn : Summable (fun n : ℕ => ‖PowerSeries.coeff n g * x ^ n‖)) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (f * g) * x ^ n) (a * b) := by
  have hfg := summable_mul_of_summable_norm' hfn hf.summable hgn hg.summable
  apply (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr (hf.mul hg hfg)).sigma
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul, ← Finset.sum_finset_coe]
  convert hasSum_fintype _ using 1
  apply Finset.sum_congr rfl
  rintro ⟨⟨i, j⟩, hij⟩ _
  obtain rfl := Finset.mem_antidiagonal.mp hij
  exact pow_add x i j ▸ mul_mul_mul_comm _ _ _ _

/-- Addition of convergent formal coefficient series. -/
theorem hasSum_coefficientSum_add (f g : R⟦X⟧) (x : R) {a b : R}
    (hf : HasSum (fun n : ℕ => PowerSeries.coeff n f * x ^ n) a)
    (hg : HasSum (fun n : ℕ => PowerSeries.coeff n g * x ^ n) b) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (f + g) * x ^ n) (a + b) := by
  simpa only [map_add, add_mul] using hf.add hg

/-- Subtraction of convergent formal coefficient series. -/
theorem hasSum_coefficientSum_sub (f g : R⟦X⟧) (x : R) {a b : R}
    (hf : HasSum (fun n : ℕ => PowerSeries.coeff n f * x ^ n) a)
    (hg : HasSum (fun n : ℕ => PowerSeries.coeff n g * x ^ n) b) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (f - g) * x ^ n) (a - b) := by
  simpa only [map_sub, sub_mul] using hf.sub hg

/-- Multiplication by a constant scales the sum witness. -/
theorem hasSum_coefficientSum_C_mul (f : R⟦X⟧) (x c : R) {a : R}
    (hf : HasSum (fun n : ℕ => PowerSeries.coeff n f * x ^ n) a) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (PowerSeries.C c * f) * x ^ n) (c * a) := by
  simpa only [PowerSeries.coeff_C_mul, mul_assoc] using hf.mul_left c

/-- Multiplication by a constant scales the value at every point of convergence. -/
theorem coefficientSum_C_mul (f : R⟦X⟧) (x c : R)
    (hf : Summable (fun n : ℕ => PowerSeries.coeff n f * x ^ n)) :
    coefficientSum (PowerSeries.C c * f) x (hasSum_coefficientSum_C_mul f x c hf.hasSum).summable =
      c * coefficientSum f x hf :=
  (hasSum_coefficientSum_C_mul f x c hf.hasSum).tsum_eq

/-- Formal multiplication by X shifts the coefficient sequence and scales its sum. -/
theorem hasSum_coefficientSum_X_mul (f : R⟦X⟧) (x : R) {a : R}
    (hf : HasSum (fun n : ℕ => PowerSeries.coeff n f * x ^ n) a) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (PowerSeries.X * f) * x ^ n) (x * a) := by
  rw [← hasSum_nat_add_iff' 1, mul_comm x a]
  simpa only [Finset.sum_range_one, PowerSeries.coeff_zero_X_mul, zero_mul, sub_zero,
    PowerSeries.coeff_succ_X_mul, pow_succ, ← mul_assoc] using hf.mul_right x

/-- Multiplication by X scales the value by the evaluation point. -/
theorem coefficientSum_X_mul (f : R⟦X⟧) (x : R)
    (hf : Summable (fun n : ℕ => PowerSeries.coeff n f * x ^ n)) :
    coefficientSum (PowerSeries.X * f) x (hasSum_coefficientSum_X_mul f x hf.hasSum).summable =
      x * coefficientSum f x hf :=
  (hasSum_coefficientSum_X_mul f x hf.hasSum).tsum_eq

/-- Only the constant term contributes to the unit series. -/
theorem hasSum_coefficientSum_one (x : R) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (1 : R⟦X⟧) * x ^ n) 1 := by
  simpa only [PowerSeries.coeff_zero_one, pow_zero, mul_one] using
    hasSum_single (f := fun n : ℕ => PowerSeries.coeff n (1 : R⟦X⟧) * x ^ n) 0
      (fun n hn => by simp [hn])

/-- The unit formal power series evaluates to one. -/
theorem coefficientSum_one (x : R) :
    coefficientSum (1 : R⟦X⟧) x (hasSum_coefficientSum_one x).summable = 1 :=
  (hasSum_coefficientSum_one x).tsum_eq

end

end PowerSeries
