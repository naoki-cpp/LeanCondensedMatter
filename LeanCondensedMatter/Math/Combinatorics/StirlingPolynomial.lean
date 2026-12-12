import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Stirling numbers and falling factorial polynomials

The natural-number power expansion in Mathlib determines the polynomial identity over the
integers by evaluation, and hence over any commutative ring by coefficient transport.
-/

namespace Combinatorics

/-- Powers in the falling-factorial basis, with Stirling numbers of the second kind. -/
theorem X_pow_eq_sum_stirlingSecond_descPochhammer {F : Type*} [CommRing F] (b : ℕ) :
    (Polynomial.X : Polynomial F) ^ b =
      ∑ k ∈ Finset.range (b + 1),
        Polynomial.C (Nat.stirlingSecond b k : F) * descPochhammer F k := by
  have hz : (Polynomial.X : Polynomial ℤ) ^ b =
      ∑ k ∈ Finset.range (b + 1),
        Polynomial.C (Nat.stirlingSecond b k : ℤ) * descPochhammer ℤ k := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinj : Function.Injective (fun n : ℕ => (n : ℤ)) := fun _ _ h => Int.ofNat.inj h
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨n, rfl⟩
    change (Polynomial.X ^ b : Polynomial ℤ).eval (n : ℤ) = _
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
    exact_mod_cast Nat.pow_eq_sum_stirlingSecond_mul_descFactorial n b
  simpa only [Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_natCast, map_natCast, descPochhammer_map] using
    congrArg (Polynomial.map (Int.castRingHom F)) hz

/-- The linear coefficient of a nonconstant falling factorial is a signed factorial. -/
theorem descPochhammer_coeff_one_succ {F : Type*} [CommRing F] (n : ℕ) :
    (descPochhammer F (n + 1)).coeff 1 = (-1 : F) ^ n * (n.factorial : F) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      Polynomial.coeff_zero_eq_eval_zero, descPochhammer_ne_zero_eval_zero F (Nat.succ_ne_zero n),
      Polynomial.coeff_mul_natCast, ih, Nat.factorial_succ, pow_succ]
    push_cast
    ring

end Combinatorics
