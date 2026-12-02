import LeanCondensedMatter.Analysis.Dyson.Series
import LeanCondensedMatter.Combinatorics.Cumulant.NormalizedCore
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Inverse

set_option linter.style.header false

/-!
# Finite-source Dyson moments

The ordered-word expansion supplies a homogeneous polynomial in ordinary
commuting source variables at each total degree. Evaluation gives the
corresponding Dyson coefficient after applying a continuous linear functional.

One distinguished source is the background interaction; all other sources
are labelled insertions. Extracting degree one in each selected insertion
and degree `n` in the background gives the order-`n` formal source moment.
Dividing by the empty-insertion series produces the existing normalized
finite-set moment interface, so the existing cumulant transforms apply.

This is an integrated-source formal construction, not a fixed-time insertion
or Grassmann-source derivative theorem.
-/

namespace Dyson

open scoped BigOperators

noncomputable section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {ι : Type*} [Fintype ι]

/-- The homogeneous polynomial of total degree `n` in the source couplings,
after applying a continuous linear functional to the ordered coefficients. -/
def sourcePolynomial (V : ι → ℝ → A) (φ : A →L[ℂ] ℂ) (τ : ℝ) (n : ℕ) :
    MvPolynomial ι ℂ :=
  ∑ w : Fin n → ι,
    MvPolynomial.C (φ (mixedCoeff n (fun j => V (w j)) τ)) *
      ∏ j : Fin n, MvPolynomial.X (w j)

/-- Evaluating the polynomial gives the scalar Dyson coefficient of the
combined interaction. -/
theorem eval_sourcePolynomial (V : ι → ℝ → A) (hV : ∀ i, Continuous (V i))
    (φ : A →L[ℂ] ℂ) (z : ι → ℂ) (τ : ℝ) (n : ℕ) :
    MvPolynomial.eval z (sourcePolynomial V φ τ n) =
      φ (coeff (fun t => ∑ i, z i • V i t) n τ) := by
  rw [sourcePolynomial, map_sum, coeff_sum_smul V hV z, map_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp only [map_mul, MvPolynomial.eval_C, map_prod, MvPolynomial.eval_X,
    map_smul, smul_eq_mul, mul_comm]

omit [Fintype ι] in
private theorem prod_X_eq_monomial_sum {κ : Type*} (s : Finset κ) (w : κ → ι) :
    (∏ j ∈ s, MvPolynomial.X (w j) : MvPolynomial ι ℂ) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (w j) (1 : ℕ)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul]

open Classical in
/-- Extracting a monomial retains precisely the source words with that
multiplicity vector. In particular the source labels remain distinct even
when their operator families coincide. -/
theorem coeff_sourcePolynomial (V : ι → ℝ → A) (φ : A →L[ℂ] ℂ)
    (τ : ℝ) (n : ℕ) (m : ι →₀ ℕ) :
    (sourcePolynomial V φ τ n).coeff m =
      ∑ w : Fin n → ι,
        if (∑ j : Fin n, Finsupp.single (w j) (1 : ℕ)) = m then
          φ (mixedCoeff n (fun j => V (w j)) τ)
        else 0 := by
  classical
  rw [sourcePolynomial, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [prod_X_eq_monomial_sum, MvPolynomial.C_apply,
    MvPolynomial.monomial_mul_monomial, zero_add, mul_one,
    MvPolynomial.coeff_monomial]

/-- The evaluated homogeneous polynomials sum, by total degree, to the
functional of the actual bounded Dyson evolution. -/
theorem hasSum_eval_sourcePolynomial (V : ι → ℝ → A)
    (hV : ∀ i, Continuous (V i)) (φ : A →L[ℂ] ℂ)
    (z : ι → ℂ) {τ : ℝ} (hτ : 0 ≤ τ) (hOne : ‖(1 : A)‖ ≤ 1) :
    HasSum (fun n => MvPolynomial.eval z (sourcePolynomial V φ τ n))
      (φ (evolution (fun t => ∑ i, z i • V i t) 1 τ)) := by
  have hs := (hasSum_mixedCoeff V hV z hτ hOne).map φ φ.continuous
  have heq : (φ ∘ fun n : ℕ => ∑ w : Fin n → ι,
      (∏ j, z (w j)) • mixedCoeff n (fun j => V (w j)) τ) =
        fun n => MvPolynomial.eval z (sourcePolynomial V φ τ n) := by
    funext n
    rw [Function.comp_apply, eval_sourcePolynomial V hV φ z,
      coeff_sum_smul V hV z]
  rw [heq] at hs
  exact hs

/-- The background interaction is labelled `none`; each insertion in `S`
appears once with label `some i`. Only the background coupling remains a
formal variable. No assumption of operator commutativity is made. -/
def sourceMomentSeries (V : Option ι → ℝ → A)
    (φ : A →L[ℂ] ℂ) (τ : ℝ) (S : Finset ι) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    (sourcePolynomial V φ τ (n + S.card)).coeff
      (Finsupp.single none n + ∑ i ∈ S, Finsupp.single (some i) (1 : ℕ))

/-- The empty-insertion denominator at zero background coupling is the
functional of the unit. -/
theorem constantCoeff_sourceMomentSeries_empty
    (V : Option ι → ℝ → A) (φ : A →L[ℂ] ℂ) (τ : ℝ) :
    PowerSeries.constantCoeff (sourceMomentSeries V φ τ ∅) = φ 1 := by
  classical
  letI : Unique (Fin 0 → Option ι) := Pi.uniqueOfIsEmpty _
  simp [sourceMomentSeries, PowerSeries.constantCoeff_mk, sourcePolynomial,
    mixedCoeff]

/-- Partition-normalized formal source moments, in the existing finite-set
interface. The empty moment is one; the ordinary finite-set cumulant of
this object is the connected integrated-source cumulant series. -/
def normalizedSourceMoments (V : Option ι → ℝ → A) (φ : A →L[ℂ] ℂ)
    (hφ : φ 1 ≠ 0) (τ : ℝ) : Combinatorics.NormalizedSetFunction ι (PowerSeries ℂ) where
  toFun := fun S => sourceMomentSeries V φ τ S * (sourceMomentSeries V φ τ ∅)⁻¹
  map_empty := PowerSeries.mul_inv_cancel _
    (by rw [constantCoeff_sourceMomentSeries_empty]; exact hφ)

end
end Dyson
