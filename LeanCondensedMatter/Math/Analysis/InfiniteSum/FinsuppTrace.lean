import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.InfiniteSum.Ring

set_option linter.style.header false

/-!
# Diagonal series of free-module endomorphisms

Coordinate expansions, diagonal traces, their summability domains, and cyclicity,
with explicit summability assumptions and no Hilbert-space structure.
-/

namespace Finsupp

variable {R ι κ : Type*} [NormedField R]

/-- The coordinate expansion can be written as an infinite sum because the input has finite support. -/
theorem linearMap_apply_eq_tsum (A : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (x : ι →₀ R) (m : κ) :
    A x m = ∑' k, A (Finsupp.single k 1) m * x k := by
  rw [linearMap_apply_eq_finsetSum_of_support_subset A x x.support (subset_refl _) m]
  exact ((hasSum_sum_of_ne_finset_zero (s := x.support)
    (fun k hk => by rw [Finsupp.notMem_support_iff.mp hk, mul_zero])).tsum_eq).symm

section Trace

variable {Config : Type*}

/-- **The summability-aware diagonal trace**, `Tr'[A] := Σ'ₙ ⟨n|A|n⟩`.

The definition is available for arbitrary `Config`, but useful algebraic properties require
explicit summability assumptions because Mathlib defines a non-summable `tsum` to be zero. -/
noncomputable def tsumTrace (A : (Config →₀ R) →ₗ[R] (Config →₀ R)) : R :=
  ∑' n, A (Finsupp.single n 1) n

/-- `tsumTrace` is additive when both diagonal families are summable. -/
theorem tsumTrace_add {A B : (Config →₀ R) →ₗ[R] (Config →₀ R)}
    (hA : Summable (fun n => A (Finsupp.single n 1) n)) (hB : Summable (fun n => B (Finsupp.single n 1) n)) :
    tsumTrace (A + B) = tsumTrace A + tsumTrace B := by
  simp only [tsumTrace, LinearMap.add_apply, Finsupp.add_apply]
  exact hA.tsum_add hB

/-- `tsumTrace` scales unconditionally. -/
theorem tsumTrace_smul (c : R) (A : (Config →₀ R) →ₗ[R] (Config →₀ R)) :
    tsumTrace (c • A) = c * tsumTrace A := by
  simp only [tsumTrace, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    tsum_mul_left]


/-- Endomorphisms whose diagonal trace after left multiplication by `B` is summable.
This is a partial trace domain, not a Hilbert-space trace-class or operator-domain claim. -/
noncomputable def summableDiagonalTraceDomain
    (B : (Config →₀ R) →ₗ[R] (Config →₀ R)) :
    Submodule R ((Config →₀ R) →ₗ[R] (Config →₀ R)) where
  carrier := {A | Summable (fun n => (B * A) (Finsupp.single n 1) n)}
  zero_mem' := by
    change Summable (fun n : Config =>
      (B * (0 : (Config →₀ R) →ₗ[R] (Config →₀ R))) (Finsupp.single n 1) n)
    simpa [mul_zero] using
      (summable_zero : Summable (fun _ : Config => (0 : R)))
  add_mem' := by
    intro A C hA hC
    change Summable (fun n => (B * (A + C)) (Finsupp.single n 1) n)
    have h := hA.add hC
    simpa only [mul_add, LinearMap.add_apply, Finsupp.add_apply] using h
  smul_mem' := by
    intro c A hA
    change Summable (fun n => (B * (c • A)) (Finsupp.single n 1) n)
    have h := hA.mul_left c
    simpa only [mul_smul_comm, LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul] using h

/-- Trace ratio as a linear functional on its summability domain.
The denominator must be nonzero, and summability of its diagonal is needed for a state. -/
noncomputable def summableDiagonalTraceRatioLinear
    (B : (Config →₀ R) →ₗ[R] (Config →₀ R)) (_hB : tsumTrace B ≠ 0) :
    summableDiagonalTraceDomain B →ₗ[R] R where
  toFun := fun A => tsumTrace (B * A.1) / tsumTrace B
  map_add' := by
    intro A C
    change tsumTrace (B * (A.1 + C.1)) / tsumTrace B =
      tsumTrace (B * A.1) / tsumTrace B +
        tsumTrace (B * C.1) / tsumTrace B
    rw [mul_add, tsumTrace_add A.2 C.2, add_div]
  map_smul' := by
    intro c A
    change tsumTrace (B * (c • A.1)) / tsumTrace B =
      c * (tsumTrace (B * A.1) / tsumTrace B)
    rw [mul_smul_comm, tsumTrace_smul, mul_div_assoc]


/-! ## Selection rules for diagonal traces -/

/-- Every diagonal weighting annihilates the trace of a endomorphism with nonzero grading shift. -/
theorem tsumTrace_diagonalOperator_comp_eq_zero_of_carriesShift
    {G : Type*} [AddCommMonoid G] [IsLeftCancelAdd G] {grading : Config → G}
    {A : (Config →₀ R) →ₗ[R] (Config →₀ R)} {q : G}
    (hA : Finsupp.CarriesShift grading A q) (hq : q ≠ 0) (w : Config → R) :
    tsumTrace (Finsupp.diagonalOperator w * A) = 0 := by
  unfold tsumTrace
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.diagonalOperator_apply,
    hA.diagonal_eq_zero hq, mul_zero, tsum_zero]

end Trace

variable [CompleteSpace R]

/-- A summable double series gives both summable diagonals and the cyclic trace identity.
The two coordinate spaces can have different index types. -/
theorem hasSum_diagonal_comp_comm (A : (κ →₀ R) →ₗ[R] (ι →₀ R))
    (B : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (h : Summable (Function.uncurry
      (fun n k => A (Finsupp.single k 1) n * B (Finsupp.single n 1) k))) :
    HasSum (fun n => (A.comp B) (Finsupp.single n 1) n) (tsumTrace (B.comp A)) ∧
      Summable (fun k => (B.comp A) (Finsupp.single k 1) k) := by
  have hcol : (fun k => (B.comp A) (Finsupp.single k 1) k) =
      fun k => ∑' n, A (Finsupp.single k 1) n * B (Finsupp.single n 1) k := by
    funext k
    rw [LinearMap.comp_apply, linearMap_apply_eq_tsum]
    exact tsum_congr fun _ => mul_comm _ _
  unfold tsumTrace
  rw [hcol, h.tsum_comm]
  exact ⟨h.prod.hasSum.congr_fun fun n => linearMap_apply_eq_tsum A (B (Finsupp.single n 1)) n,
    h.prod_symm.prod⟩

end Finsupp
