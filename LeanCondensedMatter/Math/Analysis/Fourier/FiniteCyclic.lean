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

/-- The normalized positive-exponent Fourier mode on a finite cyclic group. -/
def fourierMode (q : ZMod N) : EuclideanSpace ℂ (ZMod N) :=
  WithLp.toLp 2 fun j => (Real.sqrt N : ℂ)⁻¹ * stdAddChar (q * j)

theorem orthonormal_fourierMode : Orthonormal ℂ (fourierMode (N := N)) := by
  unfold fourierMode
  simpa only [ZMod.card, AddChar.mulShift_apply] using
    AddChar.orthonormal_normalized_family (fun q : ZMod N => stdAddChar.mulShift q)
      (AddChar.to_mulShift_inj_of_isPrimitive (isPrimitive_stdAddChar N))

/-- The normalized Fourier modes as a complete orthonormal basis. -/
def fourierBasis : OrthonormalBasis (ZMod N) ℂ (EuclideanSpace ℂ (ZMod N)) :=
  (basisOfOrthonormalOfCardEqFinrank orthonormal_fourierMode
    (by simp)).toOrthonormalBasis (by
      simpa using (orthonormal_fourierMode (N := N)))

theorem fourierBasis_apply (q : ZMod N) : fourierBasis q = fourierMode q := by
  simp [fourierBasis]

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
def cyclicLaplacianEigenvalue (w : ℝ) (q : ZMod N) : ℝ :=
  2 * w * (1 - Real.cos (2 * Real.pi * (q.val / N)))

theorem cyclicLaplacianEigenvalue_nonneg (w : ℝ) (hw : 0 ≤ w) (q : ZMod N) :
    0 ≤ cyclicLaplacianEigenvalue w q := by
  unfold cyclicLaplacianEigenvalue
  exact mul_nonneg (mul_nonneg (by norm_num) hw) (sub_nonneg.mpr (Real.cos_le_one _))

theorem cyclicLaplacianEigenvalue_zero (w : ℝ) : cyclicLaplacianEigenvalue (N := N) w 0 = 0 := by
  simp [cyclicLaplacianEigenvalue]

variable [NeZero N]

private theorem cyclicLaplacianEigenvalue_eq_normSq (w : ℝ) (q : ZMod N) :
    cyclicLaplacianEigenvalue w q = w * Complex.normSq (stdAddChar q - 1) := by
  rw [cyclicLaplacianEigenvalue, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    AddChar.norm_apply, Complex.normSq_one, map_one, mul_one, stdAddChar_apply,
    toCircle_eq_circleExp, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  ring

theorem cyclicLaplacian_fourierMode (w : ℝ) (q : ZMod N) :
    cyclicLaplacian w (ZMod.fourierMode q) =
      (cyclicLaplacianEigenvalue w q : ℂ) • ZMod.fourierMode q := by
  ext j
  rw [cyclicLaplacianEigenvalue_eq_normSq, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, map_sub, map_one, ← AddChar.map_neg_eq_conj,
    sub_mul, mul_sub (stdAddChar (-q)), ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one]
  simp only [cyclicLaplacian, LinearMap.coe_mk, AddHom.coe_mk, fourierMode,
    PiLp.toLp_apply, PiLp.smul_apply, smul_eq_mul, sub_eq_add_neg, mul_add, mul_one,
    mul_neg, AddChar.map_add_eq_mul]
  ring

/-- The complete normalized Fourier basis diagonalizes the weighted cyclic Laplacian. -/
theorem cyclicLaplacian_fourierBasis (w : ℝ) (q : ZMod N) :
    cyclicLaplacian w (ZMod.fourierBasis q) =
      (cyclicLaplacianEigenvalue w q : ℂ) • ZMod.fourierBasis q := by
  simpa only [ZMod.fourierBasis_apply] using cyclicLaplacian_fourierMode w q

theorem cyclicLaplacianEigenvalue_pos (w : ℝ) (hw : 0 < w) (q : ZMod N) (hq : q ≠ 0) :
    0 < cyclicLaplacianEigenvalue w q := by
  rw [cyclicLaplacianEigenvalue_eq_normSq]
  refine mul_pos hw (Complex.normSq_pos.mpr (sub_ne_zero.mpr ?_))
  simpa only [AddChar.map_zero_eq_one] using injective_stdAddChar.ne hq

end
end ZMod
