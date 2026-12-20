import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

set_option linter.style.header false

/-!
# q-Commutators

This module develops q-commutators and the associated ordered-product exchange identities.

For an associative unital algebra over a commutative ring, the q-commutator (with parameter written `ζ` here) is

```text
[A,B]_ζ = A B - ζ B A.
```

This convention agrees with *Generating q-Commutator Identities and the q-BCH Formula*
(2016), https://doi.org/10.1155/2016/9598409. The ordinary commutator and anticommutator
are recovered at `ζ = 1` and `ζ = -1`, respectively; no grading or quantum-group structure is assumed.

Concrete endomorphism APIs may specialize this algebra without owning a second copy of the
exchange identities. Finite-product peeling repeatedly moves one fixed element through an
ordered product using these exchange relations, without operator or thermal assumptions.
-/

namespace ScalarExchange

variable {R : Type*} [CommRing R]

open scoped BigOperators

/-- The q-commutator `[A,B]_ζ = A B - ζ B A` in an associative algebra over a commutative ring. -/
noncomputable def qCommutator {A : Type*} [Ring A] [Algebra R A]
    (ζ : R) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mul R A - ζ • (LinearMap.mul R A).flip

/-- The bilinear exchange bracket evaluated on two algebra elements. -/
theorem qCommutator_eq {A : Type*} [Ring A] [Algebra R A]
    (ζ : R) (a b : A) : qCommutator ζ a b = a * b - ζ • (b * a) :=
  rfl

/-- Evaluation of the generic q-commutator on R-linear endomorphisms. -/
theorem qCommutator_apply {V : Type*} [AddCommGroup V] [Module R V]
    (ζ : R) (A B : V →ₗ[R] V) (v : V) :
    qCommutator ζ A B v = A (B v) - ζ • B (A v) := by
  simp [qCommutator_eq, Module.End.mul_eq_comp]

/-- A linear intertwiner for both operators also intertwines their q-commutator.
Neither invertibility of the intertwiner nor a condition on the exchange scalar is needed. -/
theorem qCommutator_apply_intertwiner {V W : Type*} [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (ζ : R) (f : V →ₗ[R] W)
    {A B : Module.End R V} {T U : Module.End R W}
    (hT : T.comp f = f.comp A) (hU : U.comp f = f.comp B) (x : V) :
    qCommutator ζ T U (f x) = f (qCommutator ζ A B x) := by
  have hA (y : V) : T (f y) = f (A y) := LinearMap.congr_fun hT y
  have hB (y : V) : U (f y) = f (B y) := LinearMap.congr_fun hU y
  simp only [qCommutator_apply, hA, hB, map_sub, map_smul]

end ScalarExchange

/-! ## Finite-product peeling -/

namespace ScalarExchange

variable {R : Type*} [CommSemiring R]

/-- Extract central scalar factors from an ordered finite product in an arbitrary algebra.
The algebra elements themselves need not commute. -/
theorem prod_ofFn_smul {A : Type*} [Semiring A] [Algebra R A] {n : ℕ}
    (c : Fin n → R) (a : Fin n → A) :
    (List.ofFn (fun i => c i • a i)).prod = (∏ i, c i) • (List.ofFn a).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, ih,
        smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (∏ i : Fin n, c i.succ) (c 0)]

/-- The exchange sum over the removed position, with all other factors in their original order. -/
noncomputable def peelSum {Label A : Type*} [Semiring A] [Algebra R A]
    (element : Label → A) (exchangeCoeff : Label → R)
    (ζ : R) (l : List Label) : A :=
  ∑ j : Fin l.length,
    (ζ ^ (j : ℕ) * exchangeCoeff (l[(j : ℕ)]'j.isLt)) •
      ((l.eraseIdx j).map element).prod

/-- Peel a fixed element through a finite product when the exchange relation holds only
for factors appearing in the given list. No relations between the tail factors are needed. -/
theorem mul_prod_eq_peelSum
    {Label A : Type*} [Semiring A] [Algebra R A]
    (element : Label → A) (exchangeCoeff : Label → R) (ζ : R)
    (C : A) (l : List Label) :
    (∀ D ∈ l,
      C * element D =
        exchangeCoeff D • (1 : A) + ζ • (element D * C)) →
    C * (l.map element).prod =
      peelSum element exchangeCoeff ζ l +
        ζ ^ l.length • ((l.map element).prod * C) := by
  induction l with
  | nil =>
      intro _
      simp [peelSum]
  | cons D t ih =>
      intro hExchange
      have hpeel : peelSum element exchangeCoeff ζ (D :: t) =
          exchangeCoeff D • (t.map element).prod +
            ζ • (element D * peelSum element exchangeCoeff ζ t) := by
        simp only [peelSum, List.length_cons]
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, pow_zero, one_mul, List.getElem_cons_zero,
          List.eraseIdx_cons_zero]
        congr 1
        rw [Finset.mul_sum, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ,
          List.map_cons, List.prod_cons, pow_succ, mul_smul_comm, smul_smul]
        congr 1
        ring
      have hhead := hExchange D (by simp)
      have htail : ∀ E ∈ t,
          C * element E =
            exchangeCoeff E • (1 : A) + ζ • (element E * C) := by
        intro E hE
        exact hExchange E (List.mem_cons_of_mem D hE)
      have iht := ih htail
      simp only [List.map_cons, List.prod_cons, hpeel, List.length_cons]
      rw [← mul_assoc, hhead, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc]
      rw [mul_assoc (element D) (C) _, iht, mul_add, mul_smul_comm]
      rw [smul_add, smul_smul, pow_succ, ← mul_assoc]
      module

end ScalarExchange

namespace ScalarExchange

/-- Solve an exchange equation and a scalar rotation equation for the unrotated value. -/
theorem eq_ratio_mul_of_exchange_rotation {K : Type*} [Field K]
    {E P R q ζ : K} (hpeel : E = P + ζ * R) (hrotate : E = q * R)
    (hden : q - ζ ≠ 0) : E = (q / (q - ζ)) * P := by
  rw [div_mul_eq_mul_div, eq_div_iff hden]
  linear_combination q * hpeel - ζ * hrotate

end ScalarExchange
