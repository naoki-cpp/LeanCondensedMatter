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
theorem hasSum_linearMap_apply (A : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (x : ι →₀ R) (m : κ) :
    HasSum (fun k => A (Finsupp.single k 1) m * x k) (A x m) := by
  rw [linearMap_apply_eq_finsetSum_of_support_subset A x x.support (subset_refl _) m]
  exact hasSum_sum_of_ne_finset_zero (s := x.support)
    (fun k hk => by rw [Finsupp.notMem_support_iff.mp hk, mul_zero])

section Trace

variable {Config : Type*}

/-- The convergent diagonal series in the distinguished free-module basis. -/
noncomputable def tsumTrace (A : (Config →₀ R) →ₗ[R] (Config →₀ R))
    (_hA : Summable fun n => A (Finsupp.single n 1) n) : R :=
  ∑' n, A (Finsupp.single n 1) n

/-- The sum of two summable diagonals is summable and its trace is additive. -/
theorem tsumTrace_add {A B : (Config →₀ R) →ₗ[R] (Config →₀ R)}
    (hA : Summable fun n => A (Finsupp.single n 1) n)
    (hB : Summable fun n => B (Finsupp.single n 1) n) :
    tsumTrace (A + B) (hA.add hB) = tsumTrace A hA + tsumTrace B hB :=
  (hA.hasSum.add hB.hasSum).tsum_eq

/-- Scaling a summable diagonal scales its trace. -/
theorem tsumTrace_smul (c : R) (A : (Config →₀ R) →ₗ[R] (Config →₀ R))
    (hA : Summable fun n => A (Finsupp.single n 1) n) :
    tsumTrace (c • A) (hA.mul_left c) = c * tsumTrace A hA :=
  (hA.hasSum.mul_left c).tsum_eq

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

/-- Linear expectation on the summable diagonal domain of a weight with
a convergent, nonzero trace. -/
noncomputable def summableDiagonalTraceRatioLinear
    (B : (Config →₀ R) →ₗ[R] (Config →₀ R))
    (hB : Summable fun n => B (Finsupp.single n 1) n) (_hZ : tsumTrace B hB ≠ 0) :
    summableDiagonalTraceDomain B →ₗ[R] R where
  toFun := fun A => tsumTrace (B * A.1) A.2 / tsumTrace B hB
  map_add' := by
    intro A C
    rw [← add_div]
    apply congrArg (· / tsumTrace B hB)
    simpa only [tsumTrace, Submodule.coe_add, mul_add] using
      tsumTrace_add (A := B * A.1) (B := B * C.1) A.2 C.2
  map_smul' := by
    intro c A
    change _ = c * (tsumTrace (B * A.1) A.2 / tsumTrace B hB)
    rw [← mul_div_assoc]
    apply congrArg (· / tsumTrace B hB)
    simpa only [tsumTrace, Submodule.coe_smul_of_tower, mul_smul_comm] using
      tsumTrace_smul c (B * A.1) A.2

/-! ## Selection rules for diagonal traces -/

/-- Every diagonal weighting annihilates the trace of an endomorphism with nonzero grading shift.
Each diagonal entry vanishes, so convergence needs no further assumption. -/
theorem tsumTrace_diagonalOperator_comp_eq_zero_of_carriesShift
    {G : Type*} [AddCommMonoid G] [IsLeftCancelAdd G] {grading : Config → G}
    {A : (Config →₀ R) →ₗ[R] (Config →₀ R)} {q : G}
    (hA : Finsupp.CarriesShift grading A q) (hq : q ≠ 0) (w : Config → R) :
    have hz : HasSum (fun n => (Finsupp.diagonalOperator w * A) (Finsupp.single n 1) n) 0 := by
      simp only [Module.End.mul_eq_comp, LinearMap.comp_apply, Finsupp.diagonalOperator_apply,
        hA.diagonal_eq_zero hq, mul_zero, hasSum_zero]
    tsumTrace (Finsupp.diagonalOperator w * A) hz.summable = 0 := by
  intro hz
  exact hz.tsum_eq

end Trace

/-- A summable double series gives both summable diagonals and the cyclic trace identity.
The two coordinate spaces can have different index types. -/
theorem hasSum_diagonal_comp_comm (A : (κ →₀ R) →ₗ[R] (ι →₀ R))
    (B : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (h : Summable (Function.uncurry
      (fun n k => A (Finsupp.single k 1) n * B (Finsupp.single n 1) k))) :
    ∃ z, HasSum (fun n => (A.comp B) (Finsupp.single n 1) n) z ∧
      HasSum (fun k => (B.comp A) (Finsupp.single k 1) k) z := by
  refine ⟨_, h.hasSum.prod_fiberwise ?_,
    ((Equiv.prodComm κ ι).hasSum_iff.mpr h.hasSum).prod_fiberwise ?_⟩
  · exact fun n => hasSum_linearMap_apply A (B (Finsupp.single n 1)) n
  · intro k
    refine (hasSum_linearMap_apply B (A (Finsupp.single k 1)) k).congr_fun ?_
    exact fun n => mul_comm _ _

end Finsupp
