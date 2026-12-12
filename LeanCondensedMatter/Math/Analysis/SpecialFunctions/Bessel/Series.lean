import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Bessel function series and identities

The regularized hypergeometric coefficients give the J₀ series, the
three-term recurrence and derivative for arbitrary natural-number orders.
These identities hold at all complex arguments, including the origin.
The second-kind functions at orders zero and one are represented by convergent harmonic-number
series with an explicit logarithmic term. Wronskian and radial moment results are separate.
-/

namespace BesselHypergeometric

/-- The coefficient of the regularized hypergeometric series with lower parameter `k + 1`. -/
theorem regularizedHGFunCoeff_zero_singleton_nat_add_one (k n : ℕ) :
    Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} n =
      1 / ((Nat.factorial n : ℂ) * (Nat.factorial (n + k) : ℂ)) := by
  have hgamma : Complex.Gamma (((k : ℂ) + 1) + (n : ℂ)) =
      (Nat.factorial (n + k) : ℂ) := by
    rw [show ((k : ℂ) + 1) + (n : ℂ) = ((n + k : ℕ) : ℂ) + 1 by
      simp only [Nat.cast_add]
      ring]
    exact Complex.Gamma_nat_eq_factorial (n + k)
  simp [Complex.regularizedHGFunCoeff, Nat.cast_add, hgamma]

private theorem mul_factorial_succ_reciprocal (n m : ℕ) :
    ((n + 1 : ℕ) : ℂ) * (1 / ((m.factorial : ℂ) * ((n + 1).factorial : ℂ))) =
      1 / ((m.factorial : ℂ) * (n.factorial : ℂ)) := by
  rw [Nat.factorial_succ n]
  push_cast
  have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hg : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [hn, hf, hg]

/-- Differentiating a regularized hypergeometric coefficient shifts its lower parameter. -/
theorem regularizedHGFunCoeff_index_shift (k n : ℕ) :
    ((n + 1 : ℕ) : ℂ) * Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} (n + 1) =
      Complex.regularizedHGFunCoeff 0 {((k + 2 : ℕ) : ℂ)} n := by
  rw [regularizedHGFunCoeff_zero_singleton_nat_add_one k (n + 1),
    regularizedHGFunCoeff_zero_singleton_nat_add_one (k + 1) n,
    show n + 1 + k = n + (k + 1) by ac_rfl]
  simpa only [mul_comm] using mul_factorial_succ_reciprocal n (n + (k + 1))

/-- Shifting the lower parameter multiplies the coefficient by the corresponding factorial step. -/
theorem regularizedHGFunCoeff_parameter_shift (k n : ℕ) :
    ((n + k + 1 : ℕ) : ℂ) * Complex.regularizedHGFunCoeff 0 {((k + 2 : ℕ) : ℂ)} n =
      Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} n := by
  rw [regularizedHGFunCoeff_zero_singleton_nat_add_one (k + 1) n,
    regularizedHGFunCoeff_zero_singleton_nat_add_one k n]
  exact mul_factorial_succ_reciprocal (n + k) n

/-- The regularized hypergeometric function with empty upper parameters is its scalar series. -/
theorem regularizedHGFun_zero_eq_tsum (b : Multiset ℂ) (w : ℂ) :
    Complex.regularizedHGFun 0 b w =
      ∑' n : ℕ, Complex.regularizedHGFunCoeff 0 b n * w ^ n := by
  rw [Complex.regularizedHGFun, Complex.regularizedHGFunSeries,
    ← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  simp only [smul_eq_mul]

/-- The scalar series with empty upper parameters is summable at every complex argument. -/
theorem summable_regularizedHGFun_zero (b : Multiset ℂ) (w : ℂ) :
    Summable (fun n : ℕ => Complex.regularizedHGFunCoeff 0 b n * w ^ n) := by
  simpa only [Complex.regularizedHGFunSeries,
    FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using
    (Complex.regularizedHGFunSeries 0 b).summable (by simp)

/-! ## Three-term recurrence -/

noncomputable section

/-- At a natural-number order the complex Bessel function uses an ordinary
natural power, so its representation is valid also at the origin. -/
theorem besselJ_nat_eq (k : ℕ) (z : ℂ) :
    Complex.besselJ (k : ℂ) z =
      (z / 2) ^ k * Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)} (-(z / 2) ^ 2) := by
  simp only [Complex.besselJ_def, Complex.cpow_natCast, Nat.cast_add, Nat.cast_one]

/-- Scalar-series expansion of the complex Bessel function at natural-number orders. -/
theorem besselJ_nat_eq_tsum (k : ℕ) (z : ℂ) :
    Complex.besselJ (k : ℂ) z =
      (z / 2) ^ k * ∑' n : ℕ, Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} n *
        (-(z / 2) ^ 2) ^ n := by
  rw [besselJ_nat_eq, regularizedHGFun_zero_eq_tsum]

/-- Adjacent positive integer lower parameters satisfy the contiguous relation
behind the natural-order Bessel recurrence. -/
private theorem regularizedHGFun_zero_singleton_nat_recurrence (k : ℕ) (w : ℂ) :
    Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)} w -
      ((k + 1 : ℕ) : ℂ) * Complex.regularizedHGFun 0 {((k + 2 : ℕ) : ℂ)} w =
        w * Complex.regularizedHGFun 0 {((k + 3 : ℕ) : ℂ)} w := by
  let c1 : ℕ → ℂ := Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)}
  let c2 : ℕ → ℂ := Complex.regularizedHGFunCoeff 0 {((k + 2 : ℕ) : ℂ)}
  let c3 : ℕ → ℂ := Complex.regularizedHGFunCoeff 0 {((k + 3 : ℕ) : ℂ)}
  have hcoeff (n : ℕ) :
      c1 (n + 1) - ((k + 1 : ℕ) : ℂ) * c2 (n + 1) = c3 n := by
    have h12 : ((n + 1 + k + 1 : ℕ) : ℂ) * c2 (n + 1) = c1 (n + 1) :=
      regularizedHGFunCoeff_parameter_shift k (n + 1)
    have h23 : ((n + 1 : ℕ) : ℂ) * c2 (n + 1) = c3 n :=
      regularizedHGFunCoeff_index_shift (k + 1) n
    simp only [Nat.cast_add, Nat.cast_one] at h12 h23 ⊢
    linear_combination -h12 + h23
  have hzero : c1 0 - ((k + 1 : ℕ) : ℂ) * c2 0 = 0 := by
    apply sub_eq_zero.mpr
    simpa only [c1, c2, Nat.zero_add] using
      (regularizedHGFunCoeff_parameter_shift k 0).symm
  have hs1 : Summable (fun n : ℕ => c1 n * w ^ n) :=
    summable_regularizedHGFun_zero {((k + 1 : ℕ) : ℂ)} w
  have hs2 : Summable (fun n : ℕ => c2 n * w ^ n) :=
    summable_regularizedHGFun_zero {((k + 2 : ℕ) : ℂ)} w
  rw [regularizedHGFun_zero_eq_tsum {((k + 1 : ℕ) : ℂ)},
    regularizedHGFun_zero_eq_tsum {((k + 2 : ℕ) : ℂ)},
    regularizedHGFun_zero_eq_tsum {((k + 3 : ℕ) : ℂ)}]
  change (∑' n : ℕ, c1 n * w ^ n) -
      ((k + 1 : ℕ) : ℂ) * (∑' n : ℕ, c2 n * w ^ n) =
        w * ∑' n : ℕ, c3 n * w ^ n
  have hs2' := hs2.mul_left ((k + 1 : ℕ) : ℂ)
  calc
    _ = ∑' n : ℕ, (c1 n * w ^ n - ((k + 1 : ℕ) : ℂ) * (c2 n * w ^ n)) := by
      rw [hs1.tsum_sub hs2', tsum_mul_left]
    _ = ∑' n : ℕ, w * (c3 n * w ^ n) := by
      rw [(hs1.sub hs2').tsum_eq_zero_add]
      simp only [pow_zero, mul_one, hzero, zero_add]
      apply tsum_congr
      intro n
      calc
        _ = (c1 (n + 1) - ((k + 1 : ℕ) : ℂ) * c2 (n + 1)) * w ^ (n + 1) := by ring
        _ = _ := by rw [hcoeff, pow_succ]; ring
    _ = _ := by rw [tsum_mul_left]

/-- Three-term recurrence for every nonnegative integer Bessel order.
No division by the argument is needed, so the identity holds at zero. -/
theorem besselJ_nat_recurrence (k : ℕ) (z : ℂ) :
    2 * ((k + 1 : ℕ) : ℂ) * Complex.besselJ ((k + 1 : ℕ) : ℂ) z =
      z * (Complex.besselJ (k : ℂ) z + Complex.besselJ ((k + 2 : ℕ) : ℂ) z) := by
  rw [besselJ_nat_eq (k + 1), besselJ_nat_eq k, besselJ_nat_eq (k + 2)]
  have h := regularizedHGFun_zero_singleton_nat_recurrence k (-(z / 2) ^ 2)
  simp only [pow_succ] at h ⊢
  linear_combination -z * (z / 2) ^ k * h

/-- The Bessel recurrence eliminates the apparent singularity of J₁(z)²/z
at the origin, with the convention that division by zero is zero. -/
theorem besselJ_one_sq_div_eq_half_product (z : ℝ) :
    Complex.besselJ 1 (z : ℂ) ^ 2 / (z : ℂ) =
      Complex.besselJ 1 (z : ℂ) *
        (Complex.besselJ 0 (z : ℂ) + Complex.besselJ 2 (z : ℂ)) / 2 := by
  by_cases hz : z = 0
  · subst z
    simp [Complex.besselJ_zero]
  · have hzc : (z : ℂ) ≠ 0 := by exact_mod_cast hz
    apply (div_eq_iff hzc).2
    have hrec : 2 * Complex.besselJ 1 (z : ℂ) =
        (z : ℂ) * (Complex.besselJ 0 (z : ℂ) + Complex.besselJ 2 (z : ℂ)) := by
      simpa using besselJ_nat_recurrence 0 (z : ℂ)
    linear_combination (Complex.besselJ 1 (z : ℂ) / 2) * hrec

/-! ## Analytic derivatives at natural-number orders -/

/-- Differentiating the regularized hypergeometric function with positive integer
lower parameter shifts that parameter by one. -/
theorem regularizedHGFun_zero_singleton_nat_hasDerivAt (k : ℕ) (w : ℂ) :
    HasDerivAt (Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)})
      (Complex.regularizedHGFun 0 {((k + 2 : ℕ) : ℂ)} w) w := by
  let p := Complex.regularizedHGFunSeries 0 {((k + 1 : ℕ) : ℂ)}
  have hradius : ‖w‖ₑ < p.radius := by
    simp [p]
  have hderivRadius : p.derivSeries.radius = ⊤ := by
    apply top_unique
    simpa [p] using p.radius_le_radius_derivSeries
  have hsummable : Summable (fun n : ℕ => p.derivSeries n (fun _ => w)) :=
    p.derivSeries.summable (by simp [hderivRadius])
  have hsum :
      (p.derivSeries.sum w) (1 : ℂ) =
        Complex.regularizedHGFun 0 {((k + 2 : ℕ) : ℂ)} w := by
    calc
      (p.derivSeries.sum w) (1 : ℂ) =
          ∑' n : ℕ, (p.derivSeries n (fun _ => w)) (1 : ℂ) := by
        exact tsum_apply hsummable 1
      _ = ∑' n : ℕ,
          (((n + 1 : ℕ) : ℂ) *
            Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} (n + 1)) * w ^ n := by
        apply tsum_congr
        intro n
        simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
          smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
          smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        simp only [p, Complex.regularizedHGFunSeries_coeff, Nat.cast_add, Nat.cast_one]
        ring_nf
      _ = ∑' n : ℕ, Complex.regularizedHGFunCoeff 0 {((k + 2 : ℕ) : ℂ)} n * w ^ n := by
        apply tsum_congr
        intro n
        rw [regularizedHGFunCoeff_index_shift]
      _ = Complex.regularizedHGFun 0 {((k + 2 : ℕ) : ℂ)} w :=
        (regularizedHGFun_zero_eq_tsum {((k + 2 : ℕ) : ℂ)} w).symm
  have hderiv : HasDerivAt (Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)})
      ((p.derivSeries.sum w) 1) w := by
    change HasDerivAt p.sum ((p.derivSeries.sum w) 1) w
    exact (p.hasFDerivAt_sum hradius).hasDerivAt
  rw [hsum] at hderiv
  exact hderiv

/-- Derivative of the complex Bessel function at every nonnegative integer order.
The expression avoids division by the argument and is valid at zero. -/
theorem besselJ_nat_hasDerivAt (k : ℕ) (w : ℂ) :
    HasDerivAt (Complex.besselJ (k : ℂ))
      (((k : ℂ) * (w / 2) ^ (k - 1) * (1 / 2 : ℂ)) *
        Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)} (-(w / 2) ^ 2) -
          Complex.besselJ ((k + 1 : ℕ) : ℂ) w) w := by
  have harg : HasDerivAt (fun t : ℂ => -(t / 2) ^ 2) (-(w / 2)) w := by
    convert (((hasDerivAt_id w).div_const (2 : ℂ)).pow 2).neg using 1
    · funext t
      simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring_nf
  have hp : HasDerivAt (fun t : ℂ => (t / 2) ^ k)
      ((k : ℂ) * (w / 2) ^ (k - 1) * (1 / 2 : ℂ)) w :=
    ((hasDerivAt_id w).div_const (2 : ℂ)).pow k
  have hh : HasDerivAt
      (fun t : ℂ => Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)} (-(t / 2) ^ 2))
      (Complex.regularizedHGFun 0 {((k + 2 : ℕ) : ℂ)} (-(w / 2) ^ 2) * (-(w / 2))) w :=
    HasDerivAt.comp (h := fun t : ℂ => -(t / 2) ^ 2)
      (h₂ := Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)}) w
      (regularizedHGFun_zero_singleton_nat_hasDerivAt k (-(w / 2) ^ 2)) harg
  let H : ℂ → ℂ := fun t =>
    Complex.regularizedHGFun 0 {((k + 1 : ℕ) : ℂ)} (-(t / 2) ^ 2)
  let Hnext : ℂ := Complex.regularizedHGFun 0 {((k + 2 : ℕ) : ℂ)} (-(w / 2) ^ 2)
  let P : ℂ → ℂ := fun t => (t / 2) ^ k
  let D : ℂ := (k : ℂ) * (w / 2) ^ (k - 1) * (1 / 2 : ℂ)
  have hfun : Complex.besselJ (k : ℂ) = fun t => P t * H t :=
    funext (besselJ_nat_eq k)
  have hnext : Complex.besselJ ((k + 1 : ℕ) : ℂ) w = P w * (w / 2) * Hnext := by
    rw [besselJ_nat_eq (k + 1) w, pow_succ]
  have hvalue : D * H w + P w * (Hnext * (-(w / 2))) =
      D * H w - Complex.besselJ ((k + 1 : ℕ) : ℂ) w := by
    rw [hnext]
    generalize H w = a
    generalize Hnext = b
    generalize P w = c
    ring
  have hprod : HasDerivAt (fun t => P t * H t)
      (D * H w + P w * (Hnext * (-(w / 2)))) w := by
    exact HasDerivAt.mul (c := P) (d := H) hp hh
  rw [hvalue] at hprod
  rw [hfun]
  exact hprod


/-- Natural-order Bessel functions take real values on the real axis. -/
theorem besselJ_nat_ofReal_re (k : ℕ) (r : ℝ) :
    ((Complex.besselJ (k : ℂ) (r : ℂ)).re : ℂ) =
      Complex.besselJ (k : ℂ) (r : ℂ) := by
  apply Complex.conj_eq_iff_re.mp
  have hcoeff (n : ℕ) :
      starRingEnd ℂ (Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} n) =
        Complex.regularizedHGFunCoeff 0 {((k + 1 : ℕ) : ℂ)} n := by
    rw [regularizedHGFunCoeff_zero_singleton_nat_add_one]
    simp only [map_div₀, map_one, map_mul, map_natCast]
  rw [besselJ_nat_eq_tsum]
  simp only [map_mul, map_div₀, map_pow, map_neg, map_ofNat,
    Complex.conj_ofReal, Complex.conj_tsum, hcoeff]

/-- The derivative of the zeroth Bessel function. -/
theorem besselJ_zero_hasDerivAt (z : ℂ) :
    HasDerivAt (Complex.besselJ 0) (-Complex.besselJ 1 z) z := by
  simpa using besselJ_nat_hasDerivAt 0 z

/-- The derivative of the first Bessel function, without division by the argument. -/
theorem besselJ_one_hasDerivAt (z : ℂ) :
    HasDerivAt (Complex.besselJ 1)
      ((Complex.besselJ 0 z - Complex.besselJ 2 z) / 2) z := by
  have h : HasDerivAt (Complex.besselJ 1)
      ((1 / 2 : ℂ) * Complex.regularizedHGFun 0 {(2 : ℂ)} (-(z / 2) ^ 2) -
        Complex.besselJ 2 z) z := by
    simpa using besselJ_nat_hasDerivAt 1 z
  have hrec : Complex.regularizedHGFun 0 {(1 : ℂ)} (-(z / 2) ^ 2) -
      Complex.regularizedHGFun 0 {(2 : ℂ)} (-(z / 2) ^ 2) =
        -(z / 2) ^ 2 * Complex.regularizedHGFun 0 {(3 : ℂ)} (-(z / 2) ^ 2) := by
    simpa using regularizedHGFun_zero_singleton_nat_recurrence 0 (-(z / 2) ^ 2)
  have h0 : Complex.besselJ 0 z =
      Complex.regularizedHGFun 0 {(1 : ℂ)} (-(z / 2) ^ 2) := by
    simpa using besselJ_nat_eq 0 z
  have h2 : Complex.besselJ 2 z =
      (z / 2) ^ 2 * Complex.regularizedHGFun 0 {(3 : ℂ)} (-(z / 2) ^ 2) := by
    simpa using besselJ_nat_eq 2 z
  convert h using 1
  rw [h0, h2]
  linear_combination hrec / 2

end
end BesselHypergeometric

/-!
## Second-kind Bessel Y₀ and Y₁: harmonic-number power series

An explicit **convergent** realization of the DLMF 10.8.2 logarithmic
series for the order-zero Bessel function of the second kind:

  Y₀(z) = (2/π) ((log(z/2)+γ) J₀(z) - Σ Hₙ(-z²/4)ⁿ/(n!)²).

The harmonic correction has infinite radius of absolute convergence,
proved here against the ordinary exponential series. The explicit
logarithm uses the principal complex branch and the existing Mathlib
Euler–Mascheroni constant.

The function must be used on the slit plane, away from zero. Lean's
total `Complex.log 0` is not the physical limiting value.

The second-kind series construction establishes a genuine convergent definition and
elementary normalization; the Bessel ODE, derivative Y₁=-Y₀′,
normalization of the J/Y Wronskian, and outgoing Hankel transform
are separate proof obligations. In particular, merely defining Y₀ does not prove its
Wronskian with J₀ or J₁.
-/

namespace BesselSecondKind

noncomputable section

/-- The rational harmonic number is nonnegative and at most its index,
viewed as a real number. Used to give the logarithmic Y₀ correction
a direct exponential majorant independent of any Bessel-Y axioms. -/
theorem harmonic_real_nonneg_le (n : ℕ) :
    0 ≤ (harmonic n : ℝ) ∧ (harmonic n : ℝ) ≤ (n : ℝ) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      have hfrac : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hfrac_le : (((n + 1 : ℕ) : ℝ)⁻¹) ≤ 1 := by
        have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        rw [← one_div]
        exact (div_le_iff₀ hp).2 (by simpa only [one_mul] using hn)
      have hcast : (harmonic (n + 1) : ℝ) =
          (harmonic n : ℝ) + (((n + 1 : ℕ) : ℝ)⁻¹) := by
        rw [harmonic_succ]
        push_cast
        rfl
      rw [hcast]
      constructor
      · exact add_nonneg ih.1 hfrac
      · simpa only [Nat.cast_add, Nat.cast_one] using
          (add_le_add ih.2 hfrac_le)

/-- The analytic correction coefficient appearing in the DLMF
order-zero second-kind Bessel series, with sign chosen so the Y₀
formula contains its subtraction. -/
noncomputable def besselY0HarmonicTerm (z : ℂ) (n : ℕ) : ℂ :=
  ((harmonic n : ℝ) : ℂ) * (-(z / 2) ^ 2) ^ n /
    ((n.factorial : ℂ) ^ 2)

/-- A factorial bound on a nonnegative real coefficient gives an exponential-series
majorant for its normalized complex power term. -/
private theorem norm_factorial_normalized_term_le (h C : ℝ) (x : ℂ) (n m : ℕ)
    (hh : 0 ≤ h) (hC : h ≤ C * (m.factorial : ℝ)) :
    ‖(h : ℂ) * x ^ n / ((n.factorial : ℂ) * (m.factorial : ℂ))‖ ≤
      C * (‖x‖ ^ n / (n.factorial : ℝ)) := by
  have hn : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hm : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  calc
    _ = h * ‖x‖ ^ n / ((n.factorial : ℝ) * (m.factorial : ℝ)) := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real,
        Complex.norm_natCast, Real.norm_eq_abs, abs_of_nonneg hh]
    _ ≤ (C * (m.factorial : ℝ)) * ‖x‖ ^ n /
          ((n.factorial : ℝ) * (m.factorial : ℝ)) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (pow_nonneg (norm_nonneg x) n))
        (mul_nonneg hn.le hm.le)
    _ = _ := by field_simp

/-- The absolute value of each harmonic correction term is dominated
by the factorial exponential term of argument `‖z/2‖²`. -/
theorem norm_besselY0HarmonicTerm_le_expTerm (z : ℂ) (n : ℕ) :
    ‖besselY0HarmonicTerm z n‖ ≤
      (‖z / 2‖ ^ 2) ^ n / (n.factorial : ℝ) := by
  have hH := harmonic_real_nonneg_le n
  have hHfac : (harmonic n : ℝ) ≤ (n.factorial : ℝ) :=
    hH.2.trans (by exact_mod_cast Nat.self_le_factorial n)
  have hb : (harmonic n : ℝ) ≤ 1 * (n.factorial : ℝ) := by
    rw [one_mul]
    exact hHfac
  have h := norm_factorial_normalized_term_le (harmonic n : ℝ) 1 (-(z / 2) ^ 2) n n hH.1 hb
  rw [norm_neg, norm_pow, one_mul] at h
  unfold besselY0HarmonicTerm
  rw [pow_two (n.factorial : ℂ)]
  exact h

/-- The DLMF harmonic-number correction is absolutely summable for
**every** complex argument, including the origin. No informal
rearrangement of conditionally convergent special-function series. -/
theorem summable_besselY0HarmonicTerm (z : ℂ) :
    Summable (besselY0HarmonicTerm z) :=
  Summable.of_norm_bounded
    (Real.summable_pow_div_factorial (‖z / 2‖ ^ 2))
    (norm_besselY0HarmonicTerm_le_expTerm z)

/-- An entire-series correction to the logarithmic order-zero
second-kind Bessel function. The logarithmic singularity is not part
of this correction. -/
noncomputable def besselY0HarmonicCorrection (z : ℂ) : ℂ :=
  ∑' n : ℕ, besselY0HarmonicTerm z n

/-- The power-series correction vanishes at zero; the nonanalytic
part of the physical Y₀ comes solely from its logarithm. -/
@[simp] theorem besselY0HarmonicCorrection_zero :
    besselY0HarmonicCorrection 0 = 0 := by
  unfold besselY0HarmonicCorrection
  have hterm (n : ℕ) : besselY0HarmonicTerm 0 n = 0 := by
    cases n with
    | zero => simp [besselY0HarmonicTerm]
    | succ n => simp [besselY0HarmonicTerm]
  simp only [hterm, tsum_zero]

/-- DLMF 10.8.2, with Mathlib's canonical Euler–Mascheroni constant.
The function is interpreted on nonzero complex arguments in the
principal logarithm branch; the zero argument is only a totalized
Lean value, not a claim that Y₀ extends continuously to the origin. -/
noncomputable def besselY0Series (z : ℂ) : ℂ :=
  (((2 / Real.pi : ℝ) : ℂ)) *
    ((Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) *
        Complex.besselJ 0 z - besselY0HarmonicCorrection z)

end

end BesselSecondKind

/-!
## Order-one second-kind Bessel Y₁: explicit harmonic-number series

The explicit DLMF 10.8.1 series for integer order one is
reorganized using the harmonic numbers and Euler's constant:

  Y₁(z) = (2/π) [-1/z + (log(z/2)+γ) J₁(z)
                         - (z/4) Σ (Hₙ+Hₙ₊₁) (-z²/4)ⁿ/(n!(n+1)!)].

We establish the *actual absolute convergence* of the correction
series for every complex z using an exponential majorant. The
singular `-2/(πz)` term is retained explicitly, not silently
discarded by a totalized inverse at zero.

The derivative identity Y₁=-Y₀', the second-kind Bessel equation
and its Wronskian with J₀/J₁ are mathematical goals, NOT assumptions
or conclusions in this file. An explicit convergent formula alone
does not by itself establish the Wronskian.
-/

namespace BesselSecondKind

noncomputable section

/-- The combined rational harmonic coefficient in DLMF's order-one
second-kind Bessel power series. -/
noncomputable def besselY1HarmonicTerm (z : ℂ) (n : ℕ) : ℂ :=
  (((harmonic n : ℝ) + (harmonic (n + 1) : ℝ)) : ℂ) *
    (-(z / 2) ^ 2) ^ n /
    ((n.factorial : ℂ) * ((n + 1).factorial : ℂ))

/-- The combined real harmonic coefficient is bounded by twice the
factorial of the higher index; the corrected series is dominated
by two copies of the ordinary exponential series. -/
theorem besselY1Harmonic_nonneg_le_factorial (n : ℕ) :
    0 ≤ ((harmonic n : ℝ) + (harmonic (n + 1) : ℝ)) ∧
      ((harmonic n : ℝ) + (harmonic (n + 1) : ℝ)) ≤
        2 * ((n + 1).factorial : ℝ) := by
  have hn := harmonic_real_nonneg_le n
  have hs := harmonic_real_nonneg_le (n + 1)
  have hfac : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1).factorial : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (n + 1)
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_succ n
  constructor <;> linarith

/-- Direct absolute convergence estimate for the order-one harmonic
series coefficient. -/
theorem norm_besselY1HarmonicTerm_le_two_expTerm (z : ℂ) (n : ℕ) :
    ‖besselY1HarmonicTerm z n‖ ≤
      2 * ((‖z / 2‖ ^ 2) ^ n / (n.factorial : ℝ)) := by
  have hH := besselY1Harmonic_nonneg_le_factorial n
  have h := norm_factorial_normalized_term_le
    ((harmonic n : ℝ) + (harmonic (n + 1) : ℝ)) 2 (-(z / 2) ^ 2) n (n + 1)
    hH.1 hH.2
  rw [norm_neg, norm_pow] at h
  simpa only [besselY1HarmonicTerm, Complex.ofReal_add] using h

/-- The order-one second-kind Bessel harmonic correction converges
absolutely everywhere in the complex plane. -/
theorem summable_besselY1HarmonicTerm (z : ℂ) :
    Summable (besselY1HarmonicTerm z) := by
  apply Summable.of_norm_bounded
    ((Real.summable_pow_div_factorial (‖z / 2‖ ^ 2)).mul_left 2)
  exact norm_besselY1HarmonicTerm_le_two_expTerm z

/-- The analytic correction for the order-one Bessel Y function. -/
noncomputable def besselY1HarmonicCorrection (z : ℂ) : ℂ :=
  ∑' n : ℕ, besselY1HarmonicTerm z n

/-- DLMF 10.8.1 specialized to order one, including the full
negative `2/(π z)` pole and the correct `z/(2π)` series prefactor. -/
noncomputable def besselY1Series (z : ℂ) : ℂ :=
  (((2 / Real.pi : ℝ) : ℂ)) *
    (-(z⁻¹) +
      (Complex.log (z / 2) + (Real.eulerMascheroniConstant : ℂ)) *
        Complex.besselJ 1 z -
      (z / 4) * besselY1HarmonicCorrection z)

end

end BesselSecondKind
