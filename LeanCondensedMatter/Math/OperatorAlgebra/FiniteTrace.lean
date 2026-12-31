module

import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

set_option linter.style.header false

/-!
# Ordinary finite-dimensional operator trace

This module owns general ordinary finite-dimensional trace infrastructure for bounded endomorphisms.
The trace is bundled as a continuous complex-linear functional, with reusable cyclicity,
and matrix/operator transport. The ordinary trace and cyclicity only require a
finite-dimensional normed space; the adjoint law requires an
inner-product space.

Mathlib supplies the underlying `LinearMap.trace`, finite-dimensional cyclicity, the canonical
Euclidean matrix/operator equivalence, and derivative composition machinery. This file provides the
thin analysis-level wrappers needed by downstream physics code.

No Kubo–Bastin, Středa, disorder, model-specific, trace-per-volume, or thermodynamic-limit semantics
are introduced here. Downstream physics layers apply these primitives where an ordinary finite trace
is genuinely required.
-/

/-- A weighted sum of ordered entry pairs is the diagonal expectation of the
reverse commutator. The index swap is not complex conjugation. -/
theorem Matrix.sum_weight_sub_mul_eq_sum_diagonal_reverseCommutator {ι R : Type*}
    [Fintype ι] [CommRing R] (w : ι → R) (A B : Matrix ι ι R) :
    (∑ p : ι × ι, (w p.2 - w p.1) * A p.1 p.2 * B p.2 p.1) =
      ∑ i, w i * ((B * A) i i - (A * B) i i) := by
  simp only [Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, Matrix.mul_apply,
    mul_sub, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm (f := fun i j => w j * (A i j * B j i))]
  simp_rw [mul_comm (A _ _) (B _ _)]

namespace Finsupp

/-- The algebraic trace of a finite free-module endomorphism is the sum of its
diagonal coefficients in the single-coordinate basis. No topology is required. -/
theorem trace_eq_sum_diagonal {K Config : Type*} [CommSemiring K] [Fintype Config]
    (A : (Config →₀ K) →ₗ[K] (Config →₀ K)) :
    LinearMap.trace K (Config →₀ K) A = ∑ n : Config, A (Finsupp.single n 1) n := by
  classical
  rw [LinearMap.trace_eq_matrix_trace K (Finsupp.basisSingleOne : Module.Basis Config K _)]
  simp [Matrix.trace, LinearMap.toMatrix_apply, Finsupp.basisSingleOne]

end Finsupp

namespace Algebra

/-- Trace of the ordered block between two supplied projectors, with independently
chosen measured and source operators. The definition applies to matrices and
bounded operators alike; it needs no idempotence or spectral hypotheses. -/
def projectorBlockTrace {A R : Type*} [Mul A]
    (trace : A → R) (target measured source perturbation : A) : R :=
  trace (target * measured * source * perturbation)

/-- Cyclicity exchanges the two ordered blocks without complex conjugation. -/
theorem projectorBlockTrace_swap {A R : Type*} [Semigroup A]
    (trace : A → R) (hcyclic : ∀ X Y, trace (X * Y) = trace (Y * X))
    (target measured source perturbation : A) :
    projectorBlockTrace trace target measured source perturbation =
      projectorBlockTrace trace source perturbation target measured := by
  simpa only [projectorBlockTrace, mul_assoc] using
    hcyclic (target * measured) (source * perturbation)

end Algebra

namespace ContinuousLinearMap

noncomputable section

variable {H : Type*} [NormedAddCommGroup H]

section Normed

variable [NormedSpace ℂ H] {S : Type*}

/-- Matrix of a compressed operator between two supplied fibers. -/
def matrixBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (embed : S → EuclideanSpace ℂ ι →L[ℂ] H) (proj : S → H →L[ℂ] EuclideanSpace ℂ ι)
    (M : H →L[ℂ] H) (i j : S) : Matrix ι ι ℂ :=
  (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm ((proj i).comp (M.comp (embed j)))

/-- Trace around a four-site loop, taken on the first finite fiber.
The ambient space and site set may both be infinite. -/
def localFourBlockTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (embed : S → EuclideanSpace ℂ ι →L[ℂ] H) (proj : S → H →L[ℂ] EuclideanSpace ℂ ι)
    (B C D E : H →L[ℂ] H) (a b c d : S) : ℂ :=
  let block := matrixBlock embed proj
  Matrix.trace (block B a b * block C b c * block D c d * block E d a)

variable [FiniteDimensional ℂ H]

/-- Ordinary finite-dimensional trace, bundled as a continuous linear functional on bounded
endomorphisms. Continuity follows because the bounded-endomorphism space is finite-dimensional. -/
noncomputable def finiteDimensionalOperatorTrace :
    (H →L[ℂ] H) →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ H).comp (ContinuousLinearMap.coeLM ℂ)).toContinuousLinearMap

theorem finiteDimensionalOperatorTrace_apply (operator : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (H := H) operator =
      LinearMap.trace ℂ H (operator : H →ₗ[ℂ] H) :=
  (rfl)

/-- The finite-dimensional operator trace of a matrix transported through the canonical Euclidean
matrix/operator equivalence is its ordinary matrix trace. -/
theorem finiteDimensionalOperatorTrace_toEuclideanCLM
    {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    finiteDimensionalOperatorTrace
        ((Matrix.toEuclideanCLM :
          Matrix ι ι ℂ ≃⋆ₐ[ℂ]
            (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) M) =
      Matrix.trace M := by
  rw [finiteDimensionalOperatorTrace_apply]
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
    Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq M (EuclideanSpace.basisFun ι ℂ).toBasis

/-- Scaling both vertices contributes the square of the scalar. No spectral
or rank assumptions on the two blocks are needed. -/
theorem projectorBlockTrace_toEuclideanCLM_smul
    {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ℝ) (P X Q Y : Matrix ι ι ℂ) :
    let U := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
    Algebra.projectorBlockTrace finiteDimensionalOperatorTrace
      (U P) (U ((q : ℂ) • X)) (U Q) (U ((q : ℂ) • Y)) =
      ((q ^ 2 : ℝ) : ℂ) * Algebra.projectorBlockTrace Matrix.trace P X Q Y := by
  intro U
  unfold Algebra.projectorBlockTrace
  rw [← map_mul, ← map_mul, ← map_mul, finiteDimensionalOperatorTrace_toEuclideanCLM]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul, Matrix.trace_smul, smul_eq_mul,
    pow_two, Complex.ofReal_mul]

/-- Ordinary trace of an alternating cycle through four supplied insertions and intervening operators. -/
def fourBlockTrace (P : S → H →L[ℂ] H) (B C D E : H →L[ℂ] H) (a b c d : S) : ℂ :=
  finiteDimensionalOperatorTrace (P a * B * P b * C * P c * D * P d * E)

/-- Resolving each insertion as an embedding followed by its projection gives the ordinary
trace of four matrix blocks in the same cyclic order. The maps need not be orthogonal. -/
theorem fourBlockTrace_eq_localFourBlockTrace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (embed : S → EuclideanSpace ℂ ι →L[ℂ] H) (proj : S → H →L[ℂ] EuclideanSpace ℂ ι)
    (B C D E : H →L[ℂ] H) (a b c d : S) :
    fourBlockTrace (fun i => (embed i).comp (proj i)) B C D E a b c d =
      localFourBlockTrace embed proj B C D E a b c d := by
  dsimp only [localFourBlockTrace]
  rw [← finiteDimensionalOperatorTrace_toEuclideanCLM]
  simp only [matrixBlock, map_mul, StarAlgEquiv.apply_symm_apply]
  let P := fun i => (embed i).comp (proj i)
  let T := B * P b * C * P c * D * P d * E
  exact LinearMap.trace_comp_comm' (R := ℂ) ((proj a).comp T).toLinearMap (embed a).toLinearMap

/-- Expand a common weighted insertion at all four positions of an ordered trace. -/
theorem trace_four_weighted_insertions [Fintype S] (u : S → ℂ) (P : S → H →L[ℂ] H)
    (B C D E : H →L[ℂ] H) :
    let V := ∑ a, u a • P a
    finiteDimensionalOperatorTrace (V * B * V * C * V * D * V * E) =
      ∑ a, ∑ b, ∑ c, ∑ d, (u a * u b * u c * u d) * fourBlockTrace P B C D E a b c d := by
  dsimp only
  -- Expand the right-associated word from its first insertion, without permuting the indices.
  simp only [fourBlockTrace, mul_assoc]
  simp only [↓Finset.sum_mul, ↓Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]

/-- Cyclicity of the bundled ordinary trace for two bounded endomorphisms. -/
theorem finiteDimensionalOperatorTrace_mul_comm
    (left right : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (H := H) (left * right) =
      finiteDimensionalOperatorTrace (H := H) (right * left) := by
  simp only [finiteDimensionalOperatorTrace_apply]
  exact LinearMap.trace_mul_comm ℂ (left : H →ₗ[ℂ] H) (right : H →ₗ[ℂ] H)

/-- The two terms containing a second copy of `P` cancel by cyclicity.
The trace identity does not require `P` to be a projection. -/
theorem finiteDimensionalOperatorTrace_insert_one_sub (P X Y : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (P * X * (1 - P) * Y - P * Y * (1 - P) * X) =
      finiteDimensionalOperatorTrace (P * (X * Y - Y * X)) := by
  have h := finiteDimensionalOperatorTrace_mul_comm (P * X) (P * Y)
  simp only [← mul_assoc] at h
  simp only [mul_sub, sub_mul, mul_one, map_sub, ← mul_assoc]
  rw [h, sub_sub_sub_cancel_right]

end Normed

section InnerProduct

variable [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local instance : CompleteSpace H := FiniteDimensional.completeSpace ℂ H

/-- A rank-one trace block is the ordered product of the two matrix elements.
No normalization, orthogonality, or adjoint relation between the vertices is assumed. -/
theorem projectorBlockTrace_rankOne_self
    (target source : H) (measured perturbation : H →L[ℂ] H) :
    Algebra.projectorBlockTrace (finiteDimensionalOperatorTrace (H := H))
      (InnerProductSpace.rankOne ℂ target target) measured
      (InnerProductSpace.rankOne ℂ source source) perturbation =
      inner ℂ target (measured source) * inner ℂ source (perturbation target) := by
  simp [Algebra.projectorBlockTrace, finiteDimensionalOperatorTrace_apply, mul_def,
    InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
    InnerProductSpace.trace_rankOne, adjoint_inner_left]

/-- The ordinary finite trace is bounded by the Hilbert-space dimension times the
operator norm. The dimension factor is explicit (as opposed to an opaque trace-functional
norm) and applies to any finite-dimensional complex Hilbert space. -/
theorem norm_finiteDimensionalOperatorTrace_le_finrank_mul
    (operator : H →L[ℂ] H) :
    ‖finiteDimensionalOperatorTrace (H := H) operator‖ ≤
      (Module.finrank ℂ H : ℝ) * ‖operator‖ := by
  let b := stdOrthonormalBasis ℂ H
  rw [finiteDimensionalOperatorTrace_apply]
  rw [LinearMap.trace_eq_sum_inner (operator : H →ₗ[ℂ] H) b]
  calc
    ‖∑ i, inner ℂ (b i) (operator (b i))‖ ≤
        ∑ i, ‖inner ℂ (b i) (operator (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin (Module.finrank ℂ H), ‖operator‖ := by
      apply Finset.sum_le_sum
      intro i _
      have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      calc
        ‖inner ℂ (b i) (operator (b i))‖ ≤
            ‖b i‖ * ‖operator (b i)‖ := norm_inner_le_norm _ _
        _ = ‖operator (b i)‖ := by rw [hb, one_mul]
        _ ≤ ‖operator‖ * ‖b i‖ := operator.le_opNorm (b i)
        _ = ‖operator‖ := by rw [hb, mul_one]
    _ = (Module.finrank ℂ H : ℝ) * ‖operator‖ := by simp

/-- Dimension-explicit trace bound for a product of two bounded operators. -/
theorem norm_finiteDimensionalOperatorTrace_mul_le
    (left right : H →L[ℂ] H) :
    ‖finiteDimensionalOperatorTrace (left * right)‖ ≤
      ((Module.finrank ℂ H : ℝ) * ‖left‖) * ‖right‖ := by
  calc
    _ ≤ (Module.finrank ℂ H : ℝ) * ‖left * right‖ :=
      norm_finiteDimensionalOperatorTrace_le_finrank_mul _
    _ ≤ (Module.finrank ℂ H : ℝ) * (‖left‖ * ‖right‖) :=
      mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- Ordinary finite-dimensional trace intertwines the operator adjoint with complex conjugation. -/
theorem finiteDimensionalOperatorTrace_star
    (operator : H →L[ℂ] H) :
    finiteDimensionalOperatorTrace (H := H) (star operator) =
      star (finiteDimensionalOperatorTrace (H := H) operator) := by
  let b := stdOrthonormalBasis ℂ H
  rw [finiteDimensionalOperatorTrace_apply, finiteDimensionalOperatorTrace_apply,
    LinearMap.trace_eq_sum_inner _ b, LinearMap.trace_eq_sum_inner _ b]
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ContinuousLinearMap.star_eq_adjoint]
  change inner ℂ (b i) (operator.adjoint (b i)) =
    star (inner ℂ (b i) (operator (b i)))
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (inner_conj_symm _ _).symm

end InnerProduct

end

end ContinuousLinearMap

/-- Jacobi's formula at the identity, with scalar differentiability of
the entries. In the permutation expansion all nonidentity terms vanish
to first order. -/
theorem Matrix.hasDerivAt_det_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℂ} {D : Matrix ι ι ℂ} {t : ℝ} (h : M t = 1)
    (hd : ∀ i j, HasDerivAt (fun s => M s i j) (D i j) t) :
    HasDerivAt (fun s => (M s).det) D.trace t := by
  classical
  let d (σ : Equiv.Perm ι) := ∑ i : ι,
    (∏ j ∈ Finset.univ.erase i, M t (σ j) j) • D (σ i) i
  have hprod (σ : Equiv.Perm ι) :
      HasDerivAt (fun s => ∏ i, M s (σ i) i) (d σ) t :=
    HasDerivAt.fun_finsetProd (f := fun i s => M s (σ i) i)
      (f' := fun i => D (σ i) i) (fun i _ => hd (σ i) i)
  have hzero (σ : Equiv.Perm ι) (hne : σ ≠ 1) : d σ = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hex : ∃ j, j ≠ i ∧ σ j ≠ j := by
      by_contra! hall
      apply hne
      ext j
      change σ j = j
      by_cases hj : j = i
      · subst j
        by_contra hm
        exact hm (σ.injective (hall (σ i) hm))
      exact hall j hj
    obtain ⟨j, hji, hj⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩)
      (by rw [h, Matrix.one_apply_ne hj]), zero_smul]
  have hs := HasDerivAt.fun_sum (u := Finset.univ)
    (fun (σ : Equiv.Perm ι) _ => (hprod σ).const_mul ((Equiv.Perm.sign σ : ℤ) : ℂ))
  rw [Finset.sum_eq_single (1 : Equiv.Perm ι) (fun σ _ hn => by rw [hzero σ hn, mul_zero])
    (by simp)] at hs
  simpa [Matrix.det_apply', d, h, Matrix.one_apply, Matrix.trace] using hs

/-- Jacobi's determinant derivative for an operator path at a point with
a supplied two-sided inverse. -/
theorem ContinuousLinearMap.hasDerivAt_det {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [FiniteDimensional ℂ H]
    {F : ℝ → H →L[ℂ] H} {D : H →L[ℂ] H} {t : ℝ} (hd : HasDerivAt F D t)
    (G : H →L[ℂ] H) (hFG : F t * G = 1) (hGF : G * F t = 1) :
    HasDerivAt (fun s => LinearMap.det (F s : H →ₗ[ℂ] H))
      (LinearMap.trace ℂ H (D * G : H →L[ℂ] H) * LinearMap.det (F t : H →ₗ[ℂ] H)) t := by
  classical
  let b := Module.finBasis ℂ H
  let M (s : ℝ) := LinearMap.toMatrix b b (F s * G : H →L[ℂ] H)
  let N := LinearMap.toMatrix b b (D * G : H →L[ℂ] H)
  have ht : M t = 1 := by
    unfold M
    rw [hFG]
    exact LinearMap.toMatrix_one b
  have hentry (i j) : HasDerivAt (fun s => M s i j) (N i j) t := by
    let T := ((b.coord i).toContinuousLinearMap.comp
      (ContinuousLinearMap.apply ℂ H (b j))).restrictScalars ℝ
    simp only [M, N, LinearMap.toMatrix_apply]
    exact T.hasFDerivAt.comp_hasDerivAt t (hd.mul_const G)
  have h := (Matrix.hasDerivAt_det_of_eq_one ht hentry).mul_const
    (LinearMap.det (F t : H →ₗ[ℂ] H))
  have hm (s : ℝ) : (M s).det * LinearMap.det (F t : H →ₗ[ℂ] H) =
      LinearMap.det (F s : H →ₗ[ℂ] H) := by
    unfold M
    rw [LinearMap.det_toMatrix, ← map_mul]
    change LinearMap.det ((F s * G * F t : H →L[ℂ] H) : H →ₗ[ℂ] H) = _
    rw [mul_assoc, hGF, mul_one]
  simp_rw [hm] at h
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  exact h
