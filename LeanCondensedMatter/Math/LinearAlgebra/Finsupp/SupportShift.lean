import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Logic.Function.Iterate

set_option linter.style.header false

/-!
# Coordinate support and grading shifts of free-module linear maps

Finite-support coordinate expansions for linear maps between free modules,
without any restriction on the cardinalities of the index types. Iterated column supports
bound the reachable indices under successive operator applications. Fixed grading shifts
constrain nonzero matrix coordinates and are stable under linear combinations and composition.
-/

namespace Finsupp

/-- A linear operator acts coordinatewise by its matrix coefficients on any finite set
containing the input vector's support. -/
theorem linearMap_apply_eq_finsetSum_of_support_subset
    {R ι κ : Type*} [CommSemiring R]
    (A : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (x : ι →₀ R) (S : Finset ι) (hx : x.support ⊆ S) (m : κ) :
    A x m = ∑ k ∈ S, A (Finsupp.single k 1) m * x k := by
  classical
  calc
    A x m = ∑ k ∈ x.support, A (Finsupp.single k 1) m * x k := by
      have h := congrArg (fun T : (ι →₀ R) →ₗ[R] (κ →₀ R) => T x m)
        ((Finsupp.lift (κ →₀ R) R ι).apply_symm_apply A).symm
      simpa only [Finsupp.lift_apply, Finsupp.lift_symm_apply, Finsupp.sum,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm] using h
    _ = ∑ k ∈ S, A (Finsupp.single k 1) m * x k := by
      apply Finset.sum_subset hx
      intro k _ hk
      rw [Finsupp.notMem_support_iff.mp hk, mul_zero]

/-- A nonzero output coordinate has a contributing nonzero input coordinate
and a nonzero entry in the corresponding matrix column. -/
theorem exists_mem_support_of_apply_ne_zero
    {R ι κ : Type*} [CommSemiring R]
    (A : (ι →₀ R) →ₗ[R] (κ →₀ R)) (x : ι →₀ R) {m : κ}
    (hm : A x m ≠ 0) : ∃ k ∈ x.support, A (Finsupp.single k 1) m ≠ 0 := by
  rw [linearMap_apply_eq_finsetSum_of_support_subset A x x.support (subset_refl _) m] at hm
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  exact ⟨k, hk, fun hz => hne (by rw [hz, zero_mul])⟩

section

variable {R ι : Type*} [CommSemiring R]

/-- Classical decidable equality used only to construct finite reachable supports. -/
noncomputable local instance indexDecidableEq : DecidableEq ι := Classical.decEq ι

/-- Indices reachable from `n` after exactly `order` applications of the linear operator
`V`, with possible cancellation deliberately ignored. -/
noncomputable def reachableSupport
    (V : (ι →₀ R) →ₗ[R] (ι →₀ R)) (order : ℕ) (n : ι) : Finset ι :=
  (fun S : Finset ι => S.biUnion fun k => (V (Finsupp.single k 1)).support)^[order] {n}

/-- If the matrix columns of `A` are supported in the corresponding columns of `B`,
applying `A` advances the support bound for `B` by one step. -/
theorem support_apply_subset_reachableSupport_succ
    (A B : (ι →₀ R) →ₗ[R] (ι →₀ R))
    (hAB : ∀ k, (A (Finsupp.single k 1)).support ⊆ (B (Finsupp.single k 1)).support)
    (order : ℕ) (n : ι) (x : ι →₀ R)
    (hx : x.support ⊆ reachableSupport B order n) :
    (A x).support ⊆ reachableSupport B (order + 1) n := by
  intro m hm
  obtain ⟨k, hk, hne⟩ := exists_mem_support_of_apply_ne_zero A x
    (Finsupp.mem_support_iff.mp hm)
  rw [reachableSupport, Function.iterate_succ_apply', Finset.mem_biUnion]
  exact ⟨k, hx hk, hAB k (Finsupp.mem_support_iff.mpr hne)⟩

end

end Finsupp

/-! ## Fixed grading shifts -/

namespace Finsupp

variable {R Config G H ι : Type*} [CommSemiring R] [AddCommMonoid G]

/-- Every nonzero coordinate connects indices whose grades differ by `q`. -/
def CarriesShift (grading : Config → G)
    (A : (Config →₀ R) →ₗ[R] (Config →₀ R)) (q : G) : Prop :=
  ∀ m n, A (Finsupp.single n 1) m ≠ 0 → grading m = grading n + q

variable {grading : Config → G}
variable {A B : (Config →₀ R) →ₗ[R] (Config →₀ R)} {q qA qB : G}

/-- A fixed support shift transports along an additive homomorphism. -/
theorem CarriesShift.map [AddCommMonoid H]
    (hA : CarriesShift grading A q) (f : G →+ H) :
    CarriesShift (f ∘ grading) A (f q) := by
  intro m n hmn
  simpa only [Function.comp_apply, map_add] using congrArg f (hA m n hmn)

/-- The zero map carries every shift. -/
theorem CarriesShift.zero (grading : Config → G) (q : G) :
    CarriesShift grading (0 : (Config →₀ R) →ₗ[R] (Config →₀ R)) q := by
  intro m n hmn
  simp at hmn

/-- Maps with the same shift are closed under addition. -/
theorem CarriesShift.add (hA : CarriesShift grading A q) (hB : CarriesShift grading B q) :
    CarriesShift grading (A + B) q := by
  intro m n hmn
  by_cases ha : A (Finsupp.single n 1) m = 0
  · exact hB m n (by simpa [ha] using hmn)
  · exact hA m n ha

/-- Scalar multiplication preserves the shift. -/
theorem CarriesShift.smul (hA : CarriesShift grading A q) (c : R) :
    CarriesShift grading (c • A) q := by
  intro m n hmn
  apply hA m n
  intro h
  apply hmn
  simp [h]

/-- Finite sums of maps with a common shift retain that shift. -/
theorem CarriesShift.sum (s : Finset ι)
    (A : ι → (Config →₀ R) →ₗ[R] (Config →₀ R))
    (q : G) (hA : ∀ i ∈ s, CarriesShift grading (A i) q) :
    CarriesShift grading (∑ i ∈ s, A i) q := by
  intro m n hmn
  simp only [LinearMap.sum_apply, Finsupp.finsetSum_apply] at hmn
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hmn
  exact hA i hi m n hne

/-- A map sending each basis vector to a multiple of a single basis vector
carries a shift when all nonzero multiples have the prescribed target grade. -/
theorem CarriesShift.of_single_smul {target : Config → Config} {coeff : Config → R}
    (hA : ∀ n, A (Finsupp.single n 1) = coeff n • Finsupp.single (target n) 1)
    (hshift : ∀ n, coeff n ≠ 0 → grading (target n) = grading n + q) :
    CarriesShift grading A q := by
  classical
  intro m n hmn
  rw [hA n] at hmn
  by_cases h : m = target n
  · subst m
    exact hshift n (by simpa using hmn)
  · exfalso
    apply hmn
    simp [Ne.symm h]

/-- Composition adds support shifts. -/
theorem CarriesShift.comp (hA : CarriesShift grading A qA) (hB : CarriesShift grading B qB) :
    CarriesShift grading (A.comp B) (qA + qB) := by
  intro m n hmn
  change A (B (Finsupp.single n 1)) m ≠ 0 at hmn
  obtain ⟨k, hk, hAk⟩ := exists_mem_support_of_apply_ne_zero A
    (B (Finsupp.single n 1)) hmn
  calc
    grading m = grading k + qA := hA m k hAk
    _ = (grading n + qB) + qA := by rw [hB k n (Finsupp.mem_support_iff.mp hk)]
    _ = grading n + (qA + qB) := by ac_rfl

/-- A nonzero shift forces every diagonal coordinate to vanish. -/
theorem CarriesShift.diagonal_eq_zero [IsLeftCancelAdd G] (hA : CarriesShift grading A q)
    (hq : q ≠ 0) (n : Config) : A (Finsupp.single n 1) n = 0 := by
  by_contra h
  have hshift := hA n n h
  have hEq : grading n + q = grading n + 0 := by simpa using hshift.symm
  exact hq (add_left_cancel hEq)

/-! ## Diagonal commutators -/

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A fixed scalar grading shift is equivalent to being an eigenoperator of the
commutator with the corresponding diagonal endomorphism. No finiteness assumption
on the coordinate index is required. -/
theorem carriesShift_iff_lie_diagonalOperator {K : Type*} [Field K]
    (d : Config → K) (A : (Config →₀ K) →ₗ[K] (Config →₀ K)) (q : K) :
    CarriesShift d A q ↔ ⁅diagonalOperator d, A⁆ = q • A := by
  classical
  have hentry (m n : Config) :
      ⁅diagonalOperator d, A⁆ (Finsupp.single n 1) m =
        (d m - d n) * A (Finsupp.single n 1) m := by
    rw [← lie_skew, LinearMap.neg_apply, Finsupp.neg_apply,
      lie_diagonalOperator_single_apply, ← neg_mul, neg_sub]
  constructor
  · intro h
    apply Finsupp.basisSingleOne.ext
    intro n
    simp only [Finsupp.coe_basisSingleOne]
    apply Finsupp.ext
    intro m
    rw [hentry, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    by_cases hm : A (Finsupp.single n 1) m = 0
    · simp [hm]
    · rw [h m n hm]
      simp
  · intro h m n hm
    have he := congrArg (fun T : (Config →₀ K) →ₗ[K] (Config →₀ K) =>
      T (Finsupp.single n 1) m) h
    rw [hentry, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] at he
    exact (sub_eq_iff_eq_add.mp (mul_right_cancel₀ hm he)).trans (add_comm _ _)

end Finsupp
