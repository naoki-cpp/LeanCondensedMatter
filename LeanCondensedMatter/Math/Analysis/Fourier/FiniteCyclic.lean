import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Fourier modes and Laplacians on a finite cyclic group

The positive-exponent convention uses the standard additive character of `ZMod N`.
The inner product is the counting-measure inner product of `EuclideanSpace`.
-/

open scoped BigOperators InnerProductSpace

namespace AddChar

/-- Translating a function multiplies its Fourier coefficient at the difference
of two characters by their relative phase, written without division. -/
theorem sum_mul_translate_pair {G R : Type*} [AddCommGroup G] [Fintype G] [CommSemiring R]
    (χ ψ : AddChar G R) (g : G) (f f' : G → R) (h : ∀ x, f' (x + g) = f x) :
    ψ g * ∑ x, f' x * (χ x * ψ (-x)) = χ g * ∑ x, f x * (χ x * ψ (-x)) := by
  rw [← Equiv.sum_comp (Equiv.addRight g) (fun x => f' x * (χ x * ψ (-x)))]
  simp only [Equiv.coe_addRight, h, AddChar.map_add_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ψ g * ψ (-(x + g)) = ψ (-x) := by
    rw [← AddChar.map_add_eq_mul, neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]
  rw [← hx]
  ring

/-- Distinct characters of a finite abelian group, normalized for the counting-measure
inner product on Euclidean space, form an orthonormal family. Mathlib supplies the
character orthogonality for the average inner product. -/
theorem orthonormal_normalized_family {G ι : Type*} [AddCommGroup G] [Fintype G]
    (χ : ι → AddChar G ℂ) (hχ : Function.Injective χ) :
    Orthonormal ℂ (fun q => (WithLp.toLp 2 fun j : G =>
      (Real.sqrt (Fintype.card G) : ℂ)⁻¹ * χ q j : EuclideanSpace ℂ G)) := by
  classical
  rw [orthonormal_iff_ite]
  intro q r
  have h := AddChar.wInner_cWeight_eq_boole (χ q) (χ r)
  simp only [hχ.eq_iff] at h
  rw [← h]
  simp only [PiLp.inner_apply, RCLike.wInner, RCLike.cWeight, Function.const_apply,
    RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal,
    RCLike.real_smul_eq_coe_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm, ← pow_two, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  rfl

end AddChar

namespace ZMod

noncomputable section
variable {N : ℕ} [NeZero N]

private def normalizedFourierCharacter (q : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun j => (Real.sqrt N : ℂ)⁻¹ * stdAddChar (q * j)

/-- The complete orthonormal Fourier basis with positive phase and counting normalization. -/
def fourierBasis : OrthonormalBasis (ZMod N) ℂ (EuclideanSpace ℂ (ZMod N)) := by
  have h : Orthonormal ℂ (normalizedFourierCharacter (N := N)) := by
    unfold normalizedFourierCharacter
    simpa only [ZMod.card, AddChar.mulShift_apply] using
      AddChar.orthonormal_normalized_family (fun q : ZMod N => stdAddChar.mulShift q)
        (AddChar.to_mulShift_inj_of_isPrimitive (isPrimitive_stdAddChar N))
  exact (basisOfOrthonormalOfCardEqFinrank h (by simp)).toOrthonormalBasis (by simpa using h)

theorem fourierBasis_apply (q j : ZMod N) :
    fourierBasis q j = (Real.sqrt N : ℂ)⁻¹ * stdAddChar (q * j) := by
  have h : fourierBasis q = normalizedFourierCharacter q := by simp [fourierBasis]
  exact congrArg (fun v : EuclideanSpace ℂ (ZMod N) => v j) h

/-- Coordinates of all spatial characters for a rectangular periodic momentum lattice.
The inverse transform uses the positive phase in each cyclic direction. -/
def rectangularFourierEquiv (M N : ℕ) [NeZero M] [NeZero N] :
    ZMod M × ZMod N ≃+ AddChar (ZMod M × ZMod N) ℂ := by
  let e : ZMod M × ZMod N →+ AddChar (ZMod M × ZMod N) ℂ := {
    toFun := fun s =>
      ((stdAddChar.mulShift s.1).compAddMonoidHom (AddMonoidHom.fst _ _)) +
      ((stdAddChar.mulShift s.2).compAddMonoidHom (AddMonoidHom.snd _ _))
    map_zero' := by ext k; simp [AddChar.add_apply]
    map_add' := by
      intro s t
      ext k
      simp [AddChar.add_apply, add_mul, AddChar.map_add_eq_mul, mul_mul_mul_comm] }
  have hinj : Function.Injective e := by
    intro s t h
    apply Prod.ext
    · apply injective_stdAddChar
      simpa [e, AddChar.add_apply] using DFunLike.congr_fun h ((1, 0) : ZMod M × ZMod N)
    · apply injective_stdAddChar
      simpa [e, AddChar.add_apply] using DFunLike.congr_fun h ((0, 1) : ZMod M × ZMod N)
  exact AddEquiv.ofBijective e ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hinj, (Fintype.card_le_of_injective _ hinj).antisymm (AddChar.card_addChar_le _ _)⟩)

/-- Positive Cartesian phase in integer representatives; no choice of centered
Brillouin-zone representative enters the lattice character. -/
theorem rectangularFourierEquiv_intCast (M N : ℕ) [NeZero M] [NeZero N] (x y p q : ℤ) :
    rectangularFourierEquiv M N ((x : ZMod M), (y : ZMod N)) ((p : ZMod M), (q : ZMod N)) =
      Complex.exp (2 * Real.pi * Complex.I * ((x : ℂ) * p / M + (y : ℂ) * q / N)) := by
  change stdAddChar ((x : ZMod M) * (p : ZMod M)) * stdAddChar ((y : ZMod N) * (q : ZMod N)) = _
  rw [← Int.cast_mul, ← Int.cast_mul, stdAddChar_coe, stdAddChar_coe, ← Complex.exp_add]
  push_cast
  congr 1
  ring

end
end ZMod

/-!
## Weighted Laplacian on a finite cyclic group

The operator is w times the nearest-neighbor difference 2f(i) - f(i-1) - f(i+1).
Its normalized positive-exponent Fourier eigenbasis is the canonical cyclic basis.
The weight is real; no spin representation or physical energy convention is assumed.
-/

namespace ZMod

open scoped BigOperators InnerProductSpace

noncomputable section
variable {N : ℕ}

/-- The real-weighted nearest-neighbor Laplacian on a finite cyclic group. -/
def cyclicLaplacian (w : ℝ) : EuclideanSpace ℂ (ZMod N) →ₗ[ℂ]
    EuclideanSpace ℂ (ZMod N) where
  toFun ψ := WithLp.toLp 2 fun i => (w : ℂ) * (2 * ψ i - ψ (i - 1) - ψ (i + 1))
  map_add' ψ φ := by ext i; simp; ring
  map_smul' a ψ := by ext i; simp; ring

theorem cyclicLaplacian_single (w : ℝ) (k : ZMod N) :
    cyclicLaplacian w (EuclideanSpace.single k 1) =
      (w : ℂ) • ((EuclideanSpace.single k 1 - EuclideanSpace.single (k + 1) 1) +
        (EuclideanSpace.single k 1 - EuclideanSpace.single (k - 1) 1)) := by
  ext i
  have hleft : i - 1 = k ↔ i = k + 1 := sub_eq_iff_eq_add
  have hright : i + 1 = k ↔ i = k - 1 := eq_sub_iff_add_eq.symm
  simp [cyclicLaplacian, PiLp.single_apply, hleft, hright]
  split_ifs <;> ring

/-- The eigenvalue of the weighted cyclic Laplacian at Fourier label q. -/
def cyclicLaplacianEigenvalue [_hN : NeZero N] (w : ℝ) (q : ZMod N) : ℝ :=
  have _hn : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  2 * w * (1 - Real.cos (2 * Real.pi * (q.val / N)))

variable [NeZero N]

theorem cyclicLaplacianEigenvalue_zero (w : ℝ) : cyclicLaplacianEigenvalue (N := N) w 0 = 0 := by
  simp [cyclicLaplacianEigenvalue]

private theorem cyclicLaplacianEigenvalue_eq_normSq (w : ℝ) (q : ZMod N) :
    cyclicLaplacianEigenvalue w q = w * Complex.normSq (stdAddChar q - 1) := by
  rw [cyclicLaplacianEigenvalue, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    AddChar.norm_apply, Complex.normSq_one, map_one, mul_one, stdAddChar_apply,
    toCircle_eq_circleExp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  ring

theorem cyclicLaplacianEigenvalue_nonneg (w : ℝ) (hw : 0 ≤ w) (q : ZMod N) :
    0 ≤ cyclicLaplacianEigenvalue w q := by
  rw [cyclicLaplacianEigenvalue_eq_normSq]
  exact mul_nonneg hw (Complex.normSq_nonneg _)

/-- The complete normalized Fourier basis diagonalizes the weighted cyclic Laplacian. -/
theorem cyclicLaplacian_fourierBasis (w : ℝ) (q : ZMod N) :
    cyclicLaplacian w (ZMod.fourierBasis q) =
      (cyclicLaplacianEigenvalue w q : ℂ) • ZMod.fourierBasis q := by
  ext j
  rw [cyclicLaplacianEigenvalue_eq_normSq, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, map_sub, map_one, ← AddChar.map_neg_eq_conj,
    sub_mul, mul_sub (stdAddChar (-q)), ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]
  simp only [cyclicLaplacian, LinearMap.coe_mk, AddHom.coe_mk, fourierBasis_apply,
    PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_add_neg, mul_add, mul_one,
    mul_neg, AddChar.map_add_eq_mul]
  ring

theorem cyclicLaplacianEigenvalue_pos (w : ℝ) (hw : 0 < w) (q : ZMod N) (hq : q ≠ 0) :
    0 < cyclicLaplacianEigenvalue w q := by
  rw [cyclicLaplacianEigenvalue_eq_normSq]
  refine mul_pos hw (Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_))
  simpa only [AddChar.map_zero_eq_one] using injective_stdAddChar.ne hq

end
end ZMod

/-! ## Matrix-valued Fourier multipliers on finite abelian groups

The Hilbert-space basis is orthonormal for counting measure. The inverse
Fourier coefficient therefore uses `1 / |K|` and the positive character,
while the fiber inclusion in momentum coordinates uses the negative character.
-/

namespace FiniteFourier

open ContinuousLinearMap
open scoped BigOperators ComplexConjugate

noncomputable section

variable {K ι : Type*} [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

/-- A momentum-diagonal matrix symbol acting on the internal-space × momentum
Hilbert space. Composition preserves the order of factors at each momentum. -/
def matrixMultiplier : (K → Matrix ι ι ℂ) →ₐ[ℂ]
    (EuclideanSpace ℂ (ι × K) →L[ℂ] EuclideanSpace ℂ (ι × K)) :=
  Matrix.toEuclideanCLM.toAlgEquiv.toAlgHom.comp
    { Matrix.blockDiagonalRingHom ι K ℂ with
      commutes' := fun z => by simp [Algebra.algebraMap_eq_smul_one] }

/-- Taking the adjoint of a finite Fourier multiplier takes each symbol to its pointwise adjoint. -/
theorem star_matrixMultiplier (B : K → Matrix ι ι ℂ) :
    star (matrixMultiplier B) = matrixMultiplier (fun k => (B k).conjTranspose) := by
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × K) (Matrix.blockDiagonal B)) =
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × K) _
  rw [← map_star]
  exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × K))
    (Matrix.blockDiagonal_conjTranspose B)

/-- Resolvent of the full translation-invariant Hamiltonian at a common regular
spectral parameter. A singular block cannot be substituted into this identity. -/
theorem resolvent_matrixMultiplier (H : K → Matrix ι ι ℂ) (z : ℂ)
    (hz : ∀ k, z ∈ resolventSet ℂ (H k)) :
    resolvent (matrixMultiplier H) z = matrixMultiplier (fun k => resolvent (H k) z) := by
  let D := algebraMap ℂ (K → Matrix ι ι ℂ) z - H
  have hD : IsUnit D := Pi.isUnit_iff.mpr hz
  have he (k : K) := hD.map_ringInverse (Pi.evalRingHom (fun _ : K => Matrix ι ι ℂ) k)
  have hG : (Ring.inverse D) = fun k => resolvent (H k) z := funext he
  rw [← hG, hD.map_ringInverse matrixMultiplier]
  simp only [D, map_sub, AlgHom.commutes, resolvent]

variable [AddCommGroup K]

/-- The normalized inverse Fourier coefficient of a module-valued symbol,
with the positive character convention. -/
def inverseFourierCoeff {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (B : K → V) (s : AddChar K ℂ) : V :=
  (Fintype.card K : ℂ)⁻¹ • ∑ k, s k • B k

private def siteColumn (s : AddChar K ℂ) : Matrix (ι × K) ι ℂ :=
  fun p j => if p.1 = j then (Real.sqrt (Fintype.card K) : ℂ)⁻¹ * s (-p.2) else 0

/-- Embedding an entire internal fiber at a site, expressed in momentum coordinates. -/
def characterFiberEmbedding (s : AddChar K ℂ) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ (ι × K) :=
  (Matrix.toEuclideanLin (siteColumn s)).toContinuousLinearMap

private theorem entry_product (B : K → Matrix ι ι ℂ) (a b : AddChar K ℂ) :
    (siteColumn a).conjTranspose * (Matrix.blockDiagonal B * siteColumn b) =
      inverseFourierCoeff B (a - b) := by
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
    Matrix.conjTranspose_apply, inverseFourierCoeff, apply_ite, Matrix.sum_apply, Matrix.smul_apply,
    AddChar.sub_apply, AddChar.map_neg_eq_conj, ite_mul, Finset.mul_sum] using h
  apply Finset.sum_congr rfl
  intro k _
  linear_combination (a k * (B k i j) * conj (b k)) * hsq

/-- The block of a finite Fourier multiplier between two character fibers is its
inverse Fourier coefficient at their oriented separation. -/
theorem characterFiberBlock_matrixMultiplier (B : K → Matrix ι ι ℂ) (a b : AddChar K ℂ) :
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).symm
        ((characterFiberEmbedding a).adjoint.comp ((matrixMultiplier B).comp (characterFiberEmbedding b))) =
      inverseFourierCoeff B (a - b) := by
  rw [← entry_product]
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm_apply_eq.mpr
  apply ContinuousLinearMap.coe_injective
  change (Matrix.toEuclideanLin (siteColumn a)).toContinuousLinearMap.adjoint.toLinearMap.comp
      ((Matrix.toEuclideanLin (Matrix.blockDiagonal B)).comp (Matrix.toEuclideanLin (siteColumn b))) = _
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change _ = Matrix.toLpLin 2 2 _
  simp only [Matrix.toLpLin_mul_same, LinearMap.coe_toContinuousLinearMap]

omit [DecidableEq K] in
/-- Fourier coefficients of the identity give orthogonal, isometric site fibers. -/
theorem adjoint_characterFiberEmbedding_comp_characterFiberEmbedding (a b : AddChar K ℂ) :
    (characterFiberEmbedding (ι := ι) a).adjoint.comp (characterFiberEmbedding b) =
      if a = b then 1 else 0 := by
  classical
  have h := characterFiberBlock_matrixMultiplier (fun _ : K => (1 : Matrix ι ι ℂ)) a b
  have h1 : matrixMultiplier (fun _ : K => (1 : Matrix ι ι ℂ)) = 1 := map_one matrixMultiplier
  have hsum : inverseFourierCoeff (fun _ : K => (1 : Matrix ι ι ℂ)) (a - b) =
      if a = b then 1 else 0 := by
    rw [inverseFourierCoeff, ← Finset.sum_smul, AddChar.sum_eq_ite]
    split_ifs with h₁ h₂ h₂
    · simp [smul_smul, Fintype.card_ne_zero]
    · exact (h₂ (sub_eq_zero.mp h₁)).elim
    · exact (h₁ (sub_eq_zero.mpr h₂)).elim
    · simp
  rw [hsum, h1] at h
  have h' := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)).symm_apply_eq.mp h
  have idb : (1 : EuclideanSpace ℂ (ι × K) →L[ℂ] EuclideanSpace ℂ (ι × K)).comp
      (characterFiberEmbedding (ι := ι) b) = characterFiberEmbedding b := rfl
  rw [idb] at h'
  by_cases hab : a = b <;> simpa [hab] using h'

end
end FiniteFourier
