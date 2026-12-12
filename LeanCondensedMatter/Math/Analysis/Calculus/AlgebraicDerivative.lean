import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option linter.style.header false

/-!
# Weak algebraic derivatives

A family valued in an algebraic vector space over a nontrivially normed field has an
algebraic derivative when every scalar linear functional sees the corresponding ordinary
scalar derivative. This gives a calculus for vector spaces with no chosen topology.
-/

open scoped BigOperators

variable {𝕜 V W : Type*} [NontriviallyNormedField 𝕜]
variable [AddCommGroup V] [Module 𝕜 V]
variable [AddCommGroup W] [Module 𝕜 W]

/-- Weak derivative for a family valued in an algebraic vector space.

No topology is imposed on `V`. Instead, every algebraic 𝕜-linear functional `V →ₗ[𝕜] 𝕜`
must turn the family into an ordinarily differentiable scalar function with the stated
derivative. -/
def HasAlgebraicDerivAt (F : 𝕜 → V) (F' : V) (A : 𝕜) : Prop :=
  ∀ ℓ : V →ₗ[𝕜] 𝕜, HasDerivAt (fun z => ℓ (F z)) (ℓ F') A

/-- A scalar differentiable coefficient multiplying a fixed algebraic vector has the expected
algebraic derivative. -/
theorem hasAlgebraicDerivAt_smul_const {f : 𝕜 → 𝕜} {f' A : 𝕜}
    (hf : HasDerivAt f f' A) (v : V) :
    HasAlgebraicDerivAt (fun z => f z • v) (f' • v) A := by
  intro ℓ
  simpa only [map_smul] using hf.smul_const (ℓ v)

namespace HasAlgebraicDerivAt

/-- Algebraic derivatives are additive. -/
theorem add {F G : 𝕜 → V} {F' G' : V} {A : 𝕜}
    (hF : HasAlgebraicDerivAt F F' A) (hG : HasAlgebraicDerivAt G G' A) :
    HasAlgebraicDerivAt (fun z => F z + G z) (F' + G') A := by
  intro ℓ
  simpa only [map_add] using (hF ℓ).fun_add (hG ℓ)

/-- A 𝕜-linear map transports algebraic derivatives. -/
theorem map {F : 𝕜 → V} {F' : V} {A : 𝕜}
    (hF : HasAlgebraicDerivAt F F' A) (T : V →ₗ[𝕜] W) :
    HasAlgebraicDerivAt (fun z => T (F z)) (T F') A := by
  intro ℓ
  simpa only [LinearMap.comp_apply] using hF (ℓ.comp T)

/-- Taking a Lie bracket with a fixed right argument commutes with algebraic differentiation. -/
theorem lie_const {L : Type*} [LieRing L] [LieAlgebra 𝕜 L]
    {F : 𝕜 → L} {F' : L} {A : 𝕜}
    (hF : HasAlgebraicDerivAt F F' A) (D : L) :
    HasAlgebraicDerivAt (fun z => ⁅F z, D⁆) ⁅F', D⁆ A := by
  let T : L →ₗ[𝕜] L :=
    { toFun := fun x => ⁅x, D⁆
      map_add' := fun x y => add_lie x y D
      map_smul' := fun c x => smul_lie c x D }
  exact hF.map T

/-- Multiplying an algebraic-vector-valued family by a constant scalar multiplies its derivative. -/
theorem const_smul {F : 𝕜 → V} {F' : V} {A : 𝕜}
    (hF : HasAlgebraicDerivAt F F' A) (c : 𝕜) :
    HasAlgebraicDerivAt (fun z => c • F z) (c • F') A := by
  intro ℓ
  simpa only [map_smul, smul_eq_mul] using (hF ℓ).const_mul c

/-- Reparametrizing an algebraic-vector-valued family by a scalar differentiable map obeys the
chain rule. -/
theorem comp {F : 𝕜 → V} {F' : V} {g : 𝕜 → 𝕜} {g' A : 𝕜}
    (hF : HasAlgebraicDerivAt F F' (g A)) (hg : HasDerivAt g g' A) :
    HasAlgebraicDerivAt (fun z => F (g z)) (g' • F') A := by
  intro ℓ
  simpa only [map_smul, smul_eq_mul, mul_comm, Function.comp_def] using
    (hF ℓ).comp A hg

/-- Scaling the source of a family at zero multiplies its algebraic derivative. -/
theorem comp_const_mul_zero {F : 𝕜 → V} {F' : V}
    (hF : HasAlgebraicDerivAt F F' 0) (c : 𝕜) :
    HasAlgebraicDerivAt (fun z => F (c * z)) (c • F') 0 := by
  have h : HasAlgebraicDerivAt F F' (c * 0) := by simpa only [mul_zero] using hF
  exact h.comp (hasDerivAt_const_mul (x := (0 : 𝕜)) c)

/-- Finite sums preserve algebraic derivatives. -/
theorem sum {ι : Type*} (s : Finset ι) {F : ι → 𝕜 → V} {F' : ι → V} {A : 𝕜}
    (hF : ∀ i ∈ s, HasAlgebraicDerivAt (F i) (F' i) A) :
    HasAlgebraicDerivAt (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, F' i) A := by
  classical
  intro ℓ
  simpa only [map_sum] using HasDerivAt.fun_sum (fun i hi => hF i hi ℓ)

end HasAlgebraicDerivAt

/-- In finite coordinates, differentiating every matrix entry determines the
algebraic derivative of an endomorphism-valued family. The proof uses the
canonical matrix-unit expansion, not a choice of operator norm. -/
theorem Finsupp.hasAlgebraicDerivAt_of_matrixEntries {ι : Type*} [Finite ι]
    {F : 𝕜 → ((ι →₀ 𝕜) →ₗ[𝕜] (ι →₀ 𝕜))}
    {F' : (ι →₀ 𝕜) →ₗ[𝕜] (ι →₀ 𝕜)} {a : 𝕜}
    (h : ∀ i j : ι, HasDerivAt (fun z => F z (Finsupp.single j 1) i)
      (F' (Finsupp.single j 1) i) a) : HasAlgebraicDerivAt F F' a := by
  classical
  letI := Fintype.ofFinite ι
  have hs := HasAlgebraicDerivAt.sum (Finset.univ : Finset ι)
    (fun i _ => HasAlgebraicDerivAt.sum (Finset.univ : Finset ι)
      (fun j _ => hasAlgebraicDerivAt_smul_const (h i j) (Finsupp.matrixUnit (R := 𝕜) i j)))
  have hf : (fun z : 𝕜 => ∑ i : ι, ∑ j : ι,
      F z (Finsupp.single j 1) i • Finsupp.matrixUnit (R := 𝕜) i j) = F :=
    funext fun z => (Finsupp.eq_sum_matrixUnit (F z)).symm
  have hf' : (∑ i : ι, ∑ j : ι,
      F' (Finsupp.single j 1) i • Finsupp.matrixUnit (R := 𝕜) i j) = F' :=
    (Finsupp.eq_sum_matrixUnit F').symm
  rw [hf, hf'] at hs
  exact hs
