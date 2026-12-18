import LeanCondensedMatter.Transport.Disorder.FiniteSiteTrace
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Data.Matrix.Block

set_option linter.style.header false

/-!
# Site kernels on a finite periodic lattice

Momentum labels form a finite abelian group. A site is a character of the momentum
group, so the inverse Fourier coefficient at a displacement has the positive phase.
The finite momentum average uses counting measure divided by the number of momenta.
-/

namespace QuantumTheory.Transport.FiniteSiteFourier

open ContinuousLinearMap
open scoped BigOperators ComplexConjugate

noncomputable section

variable {K ι : Type*} [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

/-- A momentum-diagonal matrix symbol acting on the internal-space × momentum
Hilbert space. Composition preserves the order of factors at each momentum. -/
def multiplier : (K → Matrix ι ι ℂ) →ₐ[ℂ]
    (EuclideanSpace ℂ (ι × K) →L[ℂ] EuclideanSpace ℂ (ι × K)) :=
  Matrix.toEuclideanCLM.toAlgEquiv.toAlgHom.comp
    { Matrix.blockDiagonalRingHom ι K ℂ with
      commutes' := fun z => by simp [Algebra.algebraMap_eq_smul_one] }

/-- Resolvent of the full translation-invariant Hamiltonian at a common regular
spectral parameter. A singular block cannot be substituted into this identity. -/
theorem resolvent_multiplier (H : K → Matrix ι ι ℂ) (z : ℂ)
    (hz : ∀ k, z ∈ resolventSet ℂ (H k)) :
    resolvent (multiplier H) z = multiplier (fun k => resolvent (H k) z) := by
  let D := algebraMap ℂ (K → Matrix ι ι ℂ) z - H
  have hD : IsUnit D := Pi.isUnit_iff.mpr hz
  have he (k : K) := hD.map_ringInverse (Pi.evalRingHom (fun _ : K => Matrix ι ι ℂ) k)
  have hG : (Ring.inverse D) = fun k => resolvent (H k) z := funext he
  rw [← hG, hD.map_ringInverse multiplier]
  simp only [D, map_sub, AlgHom.commutes, resolvent]

private theorem star_multiplier (B : K → Matrix ι ι ℂ) :
    star (multiplier B) = multiplier (fun k => (B k).conjTranspose) := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × K) (Matrix.blockDiagonal B)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × K) _
  rw [← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × K)) (Matrix.blockDiagonal_conjTranspose B)

variable [AddCommGroup K]

/-- Inverse Fourier coefficient of an internal matrix symbol. -/
def kernel (B : K → Matrix ι ι ℂ) (s : AddChar K ℂ) : Matrix ι ι ℂ :=
  (Fintype.card K : ℂ)⁻¹ • ∑ k, s k • B k

/-- Square-torus Fourier weight in physical momentum units. If the lattice spacing
is `a`, the momentum mesh is `2πℏ/(Na)`; the orthonormal-site kernel is the
area of one cell times the physical momentum quadrature. -/
theorem square_torus_fourier_weight (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0) :
    (Fintype.card (ZMod N × ZMod N) : ℝ)⁻¹ =
      a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp [ha, hℏ, hN, Real.pi_ne_zero]

private def siteColumn (s : AddChar K ℂ) : Matrix (ι × K) ι ℂ :=
  fun p j => if p.1 = j then (Real.sqrt (Fintype.card K) : ℂ)⁻¹ * s (-p.2) else 0

/-- Embedding an entire internal fiber at a site, expressed in momentum coordinates. -/
def embedding (s : AddChar K ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (ι × K) :=
  (Matrix.toEuclideanLin (siteColumn s)).toContinuousLinearMap

private theorem entry_product (B : K → Matrix ι ι ℂ) (a b : AddChar K ℂ) :
    (siteColumn a).conjTranspose * (Matrix.blockDiagonal B * siteColumn b) =
      kernel B (a - b) := by
  classical
  have hsq : (Real.sqrt (Fintype.card K) : ℂ)⁻¹ *
      (Real.sqrt (Fintype.card K) : ℂ)⁻¹ = (Fintype.card K : ℂ)⁻¹ := by
    rw [← pow_two, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    rfl
  ext i j
  simp [siteColumn, Matrix.mul_apply, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, kernel, apply_ite, Matrix.sum_apply, Matrix.smul_apply,
    AddChar.sub_apply, AddChar.map_neg_eq_conj, ite_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (a k * (B k i j) * conj (b k)) * hsq

/-- The four block formulas used by the crossed trace follow from one Fourier identity:
the entry is a function of the site separation, not the two individual sites. -/
theorem siteMatrixBlock_multiplier (B : K → Matrix ι ι ℂ) (a b : AddChar K ℂ) :
    siteMatrixBlock embedding (fun s => (embedding s).adjoint) (multiplier B) a b =
      kernel B (a - b) := by
  rw [siteMatrixBlock, ← entry_product]
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm_apply_eq.mpr
  apply ContinuousLinearMap.coe_injective
  change (Matrix.toEuclideanLin (siteColumn a)).toContinuousLinearMap.adjoint.toLinearMap.comp
      ((Matrix.toEuclideanLin (Matrix.blockDiagonal B)).comp (Matrix.toEuclideanLin (siteColumn b))) = _
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change _ = Matrix.toLpLin 2 2 _
  simp only [Matrix.toLpLin_mul_same, LinearMap.coe_toContinuousLinearMap]

omit [DecidableEq K] in
/-- Fourier coefficients of the identity give orthogonal, isometric site fibers. -/
theorem adjoint_embedding_comp_embedding (a b : AddChar K ℂ) :
    (embedding (ι := ι) a).adjoint.comp (embedding b) =
      if a = b then 1 else 0 := by
  classical
  have h := siteMatrixBlock_multiplier (fun _ : K => (1 : Matrix ι ι ℂ)) a b
  have h1 : multiplier (fun _ : K => (1 : Matrix ι ι ℂ)) = 1 := map_one multiplier
  have hsum : kernel (fun _ : K => (1 : Matrix ι ι ℂ)) (a - b) =
      if a = b then 1 else 0 := by
    rw [kernel, ← Finset.sum_smul, AddChar.sum_eq_ite]
    split_ifs with h₁ h₂ h₂
    · simp [smul_smul, Fintype.card_ne_zero]
    · exact (h₂ (sub_eq_zero.mp h₁)).elim
    · exact (h₁ (sub_eq_zero.mpr h₂)).elim
    · simp
  rw [hsum, siteMatrixBlock, h1] at h
  have h' := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm_apply_eq.mp h
  simpa [apply_ite] using h'

/-- On the finite Fourier lattice the mixed-branch part of the opposite-site
contraction is exactly X plus Ψ, including the site multiplicity. The two unmixed
endpoint words are retained. [Ado et al., Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658#page=4)
motivate the loop topology, not an equality of the two differently ordered vertices. -/
theorem crossing_eq_endpoints_add_displacement_sum (X R Y : K → Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hY : ∀ k, (Y k).IsHermitian) :
    let A := fun k => (R k).conjTranspose
    let P := fun s => (embedding (ι := ι) s).comp (embedding s).adjoint
    let J := ![kernel (fun k => A k * X k * R k), kernel (fun k => R k * Y k * A k)]
    (∑ a, ∑ b, quarticTwoGreenSiteWord P (multiplier X) (multiplier R)
      (multiplier Y) (multiplier A) a b a b) =
      (∑ a, ∑ b, (fourSiteTrace P (multiplier A * multiplier X * multiplier R *
          multiplier Y * multiplier A) (multiplier A) (multiplier A) (multiplier A) a b a b +
        fourSiteTrace P (multiplier R * multiplier Y * multiplier A * multiplier X *
          multiplier R) (multiplier R) (multiplier R) (multiplier R) a b a b)) +
      (Fintype.card (AddChar K ℂ) : ℂ) * ∑ s,
        (gaussianCrossedTraceKernel .x (kernel R) (kernel A) J s +
         gaussianCrossedTraceKernel .psi (kernel R) (kernel A) J s) := by
  classical
  dsimp only
  let A := fun k => (R k).conjTranspose
  have sa (B : K → Matrix ι ι ℂ) (hB : ∀ k, (B k).IsHermitian) :
      IsSelfAdjoint (multiplier B) := (star_multiplier B).trans (congrArg multiplier (funext hB))
  have collect (f : AddChar K ℂ → ℂ) :
      (∑ a, ∑ b, f (a - b)) = Fintype.card (AddChar K ℂ) * ∑ s, f s := by
    simp_rw [show ∀ a, (∑ b, f (a - b)) = ∑ s, f s from fun a => (Equiv.subLeft a).sum_comp f]
    simp
  have hP (s : AddChar K ℂ) : IsSelfAdjoint ((embedding (ι := ι) s).comp (embedding s).adjoint) := by
    rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]
  have triple (B C D : K → Matrix ι ι ℂ) (a b : AddChar K ℂ) :
      siteMatrixBlock embedding (fun s => (embedding s).adjoint)
        (multiplier B * multiplier C * multiplier D) a b =
        kernel (fun k => B k * C k * D k) (a - b) := by
    rw [← map_mul, ← map_mul]
    exact siteMatrixBlock_multiplier (B * C * D) a b
  rw [← collect]
  exact quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed embedding
    (fun s => (embedding s).adjoint) hP _ _ _ _ (sa X hX) (sa Y hY) (star_multiplier R)
    (· - ·) (fun a b => (neg_sub a b).symm) (kernel R) (kernel A)
    ![kernel (fun k => A k * X k * R k), kernel (fun k => R k * Y k * A k)]
    (siteMatrixBlock_multiplier R) (siteMatrixBlock_multiplier A) (triple A X R) (triple R Y A)

end
end QuantumTheory.Transport.FiniteSiteFourier
