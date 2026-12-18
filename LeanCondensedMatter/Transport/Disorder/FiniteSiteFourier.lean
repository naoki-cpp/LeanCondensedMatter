import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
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

omit [DecidableEq ι] [Fintype ι] in
/-- Actual square-lattice coefficient with its integer-site phase and physical
momentum mesh. Changing either integer representative by a period gives the same
site character. No refinement or removal of the Brillouin zone is asserted. -/
theorem kernel_square_torus (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (B : ZMod N × ZMod N → Matrix ι ι ℂ) (x y : ℤ) :
    kernel B (ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N))) =
      ((a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 : ℝ) : ℂ) •
        ∑ k, Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) * k.1.val / N + (y : ℂ) * k.2.val / N)) • B k := by
  have weight := congrArg (fun r : ℝ => (r : ℂ)) (square_torus_fourier_weight N a ℏ ha hℏ)
  rw [kernel, show (Fintype.card (ZMod N × ZMod N) : ℂ)⁻¹ = _ from
    (by simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using weight)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have phase := ZMod.rectangularFourierEquiv_intCast N N x y (k.1.val : ℤ) (k.2.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at phase
  rw [phase]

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
  suffices h : (∑ k, (Real.sqrt (Fintype.card K) : ℂ)⁻¹ * a k *
      (B k i j * ((Real.sqrt (Fintype.card K) : ℂ)⁻¹ * conj (b k)))) =
      ∑ k, (Fintype.card K : ℂ)⁻¹ * (a k * conj (b k) * B k i j) by
    simpa [siteColumn, Matrix.mul_apply, Matrix.blockDiagonal_apply, Fintype.sum_prod_type,
    Matrix.conjTranspose_apply, kernel, apply_ite, Matrix.sum_apply, Matrix.smul_apply,
    AddChar.sub_apply, AddChar.map_neg_eq_conj, ite_mul, Finset.mul_sum] using h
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
  have idb : (1 : EuclideanSpace ℂ (ι × K) →L[ℂ] EuclideanSpace ℂ (ι × K)).comp
      (embedding (ι := ι) b) = embedding b := rfl
  rw [idb] at h'
  by_cases hab : a = b <;> simpa [hab] using h'

omit [DecidableEq K] in
private theorem selfAdjoint_siteProjection (s : AddChar K ℂ) :
    IsSelfAdjoint ((embedding (ι := ι) s).comp (embedding s).adjoint) := by
  rw [IsSelfAdjoint, star_eq_adjoint, adjoint_comp, adjoint_adjoint]

omit [AddCommGroup K] in
private theorem selfAdjoint_multiplier (B : K → Matrix ι ι ℂ) (hB : ∀ k, (B k).IsHermitian) :
    IsSelfAdjoint (multiplier B) := (star_multiplier B).trans (congrArg multiplier (funext hB))

private theorem block_triple (B C D : K → Matrix ι ι ℂ) (a b : AddChar K ℂ) :
    siteMatrixBlock embedding (fun s => (embedding s).adjoint)
      (multiplier B * multiplier C * multiplier D) a b =
      kernel (fun k => B k * C k * D k) (a - b) := by
  rw [← map_mul multiplier B C, ← map_mul multiplier (B * C) D]
  exact siteMatrixBlock_multiplier (B * C * D) a b

private theorem sum_displacements {S : Type*} [Fintype S] [AddCommGroup S] (f : S → ℂ) :
    (∑ a, ∑ b, f (a - b)) = Fintype.card S * ∑ s, f s := by
  simp_rw [show ∀ a, (∑ b, f (a - b)) = ∑ s, f s from fun a => (Equiv.subLeft a).sum_comp f]
  simp

/-- On the finite Fourier lattice the mixed-branch part of the opposite-site
contraction is exactly X plus Ψ, including the site multiplicity. The two unmixed
endpoint words are retained. [Ado et al., Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658#page=4)
motivate the loop topology, not an equality of the two differently ordered vertices. -/
theorem crossing_eq_endpoints_add_displacement_sum (X R Y : K → Matrix ι ι ℂ)
    (hX : ∀ k, (X k).IsHermitian) (hY : ∀ k, (Y k).IsHermitian) :
    let A : K → Matrix ι ι ℂ := fun k => (R k).conjTranspose
    let X' := multiplier X
    let R' := multiplier R
    let Y' := multiplier Y
    let A' := multiplier A
    let P := fun s : AddChar K ℂ => (embedding (ι := ι) s).comp (embedding s).adjoint
    let J : Fin 2 → AddChar K ℂ → Matrix ι ι ℂ :=
      ![kernel (fun k => A k * X k * R k), kernel (fun k => R k * Y k * A k)]
    (∑ a : AddChar K ℂ, ∑ b : AddChar K ℂ, quarticTwoGreenSiteWord P X' R' Y' A' a b a b) =
      (∑ a : AddChar K ℂ, ∑ b : AddChar K ℂ,
        (fourSiteTrace P (A' * X' * R' * Y' * A') A' A' A' a b a b +
         fourSiteTrace P (R' * Y' * A' * X' * R') R' R' R' a b a b)) +
      (Fintype.card (AddChar K ℂ) : ℂ) * ∑ s : AddChar K ℂ,
        (gaussianCrossedTraceKernel .x (kernel R) (kernel A) J s +
         gaussianCrossedTraceKernel .psi (kernel R) (kernel A) J s) := by
  let A := fun k => (R k).conjTranspose
  let J := ![kernel (fun k => A k * X k * R k), kernel (fun k => R k * Y k * A k)]
  let f := fun s : AddChar K ℂ => gaussianCrossedTraceKernel .x (kernel R) (kernel A) J s +
                    gaussianCrossedTraceKernel .psi (kernel R) (kernel A) J s
  have h := quarticTwoGreenSiteWord_crossing_eq_endpoints_add_gaussianCrossed
    (embedding (K := K) (ι := ι)) (fun s => (embedding s).adjoint) selfAdjoint_siteProjection
    (multiplier X) (multiplier R) (multiplier Y) (multiplier A)
    (selfAdjoint_multiplier X hX) (selfAdjoint_multiplier Y hY) (star_multiplier R)
    (· - ·) (fun (a b : AddChar K ℂ) => (neg_sub a b).symm) (kernel R) (kernel A) J
    (siteMatrixBlock_multiplier R) (siteMatrixBlock_multiplier A)
    (block_triple A X R) (block_triple R Y A)
  apply h.trans
  exact congrArg (fun t : ℂ => _ + t) (sum_displacements f)

end
end QuantumTheory.Transport.FiniteSiteFourier
