/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.IntegralReflection
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.FinTwoCharpoly
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Planar Gram matrix constraints

Planar rotations and reflections impose explicit constraints on a symmetric Gram matrix.
The elementary congruence identities require no lattice reduction. The later results
specialize to sign-independent Gauss metric conditions and index-two conventional cells.
See Bright, Cooper and Kurlin, [*Geographic style maps for two-dimensional lattices*,
Acta Cryst. A79 (2023), Definition 2.1 and §3](https://doi.org/10.1107/S2053273322010075).
The signed Gauss region allows either sign of the cross term; orthogonality is a boundary
condition only after identifying the sign or choosing a non-acute/non-obtuse representative.
These identities concern specified symmetry matrices, not an exhaustive Bravais classification.
-/

namespace Matrix

noncomputable section


/-- A shear reflection preserves a symmetric planar form precisely when its
shear coefficient relates the off-diagonal entry to the first diagonal entry. -/
theorem gram_shearReflection_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (k : ℝ) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, k; 0, -1];
      A.transpose * G * A = G) ↔ 2 * G 0 1 = k * G 0 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro hOff
    have hk := congrArg (fun z : ℝ => k * z) hOff
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm] <;> nlinarith [hk]

/-- The companion matrix of `X² - k X + 1` preserves a symmetric planar
form exactly when the diagonal entries agree and twice the cross term is
`k` times their common value. The quarter-turn and sixth-turn cases are
obtained by setting `k` to zero and one. -/
theorem gram_companion_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (k : ℝ) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, k];
      A.transpose * G * A = G) ↔
      G 0 0 = G 1 1 ∧ 2 * G 0 1 = k * G 0 0 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h00 : G 1 1 = G 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
    have h01 : -G 1 0 + G 1 1 * k = G 0 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using
        congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
    refine ⟨h00.symm, ?_⟩
    rw [h00, ← hSymm] at h01
    linarith
  · rintro ⟨hDiag, hOff⟩
    have hk := congrArg (fun z : ℝ => k * z) hOff
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm, ← hDiag] <;>
      nlinarith [hk]

/-- Swapping two primitive basis vectors preserves a symmetric Gram matrix
exactly when they have equal squared lengths. This is the rhombic primitive-basis
condition relevant to the centered-rectangular Bravais class. It is not by
itself an exhaustive characterization of that class. -/
theorem gram_basisSwap_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0];
      A.transpose * G * A = G) ↔ G 0 0 = G 1 1 := by
  constructor
  · intro hInv
    dsimp at hInv
    have h00 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
    have heq : G 1 1 = G 0 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
    exact heq.symm
  · intro hDiag
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- For an integral reflection fixing the first primitive vector,
Gram preservation forces twice the off-diagonal coefficient to be an
integer multiple of the first squared length. -/
theorem gram_fixedFirst_reflection_relation
    (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hFirst : A 0 0 = 1 ∧ A 1 0 = 0)
    (hDet : A.det = -1)
    (hInv :
      (A.map (Int.cast : ℤ → ℝ)).transpose * G *
        (A.map (Int.cast : ℤ → ℝ)) = G) :
    2 * G 0 1 = (A 0 1 : ℝ) * G 0 0 := by
  have h11 : A 1 1 = -1 := by
    have hNormal := integer_fixedFirst_reflection_normalform A hFirst hDet
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 1) hNormal
    simpa using h
  have h01 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hInv
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply,
    hFirst.1, hFirst.2, h11] at h01
  linarith

/-- For a positive symmetric planar Gram metric, one of the two sixth-turn
integer matrices preserves the metric if and only if its two diagonal entries
agree and the absolute off-diagonal entry is half their common value.
The disjunction makes the hexagonal condition independent of the sign of
the primitive-basis angle. In the Gauss-reduced region this condition is
also equivalent to `G 0 0 + G 1 1 - 2 * |G 0 1| = G 0 0`. -/
theorem gram_sixthTurn_either_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (hPos : 0 < G 0 0) :
    ((let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 1];
        A.transpose * G * A = G) ∨
      (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 1];
        A.transpose * G * A = G)) ↔
      G 0 0 = G 1 1 ∧ 2 * |G 0 1| = G 0 0 := by
  have hNeg : (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ) =
      -!![0, -1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hTranspose : (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose =
      -(!![0, -1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).transpose :=
    congrArg Matrix.transpose hNeg
  change ((!![0, -1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * G *
      !![0, -1; 1, 1] = G ∨
    (!![0, 1; -1, 1] : Matrix (Fin 2) (Fin 2) ℝ).transpose * G *
      !![0, 1; -1, 1] = G) ↔ _
  rw [hTranspose, hNeg]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [gram_companion_iff G hSymm 1, gram_companion_iff G hSymm (-1)]
  simp only [one_mul, neg_one_mul]
  rw [← and_or_left, ← abs_eq_abs, abs_of_pos hPos, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

/-- The two integral shear-reflections jointly characterize the
sign-independent edge `2 |G₀₁| = G₀₀` for positive primitive metrics.
Together with `gram_shearReflection_iff` at coefficient zero and
`gram_basisSwap_iff`, this describes the three symmetry loci of these
particular reflection witnesses. -/
theorem gram_shearReflection_either_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (hPos : 0 < G 0 0) :
    ((let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, -1];
        A.transpose * G * A = G) ∨
      (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, -1];
        A.transpose * G * A = G)) ↔
      2 * |G 0 1| = G 0 0 := by
  rw [gram_shearReflection_iff G hSymm 1, gram_shearReflection_iff G hSymm (-1)]
  simp only [one_mul, neg_one_mul]
  rw [← abs_eq_abs, abs_of_pos hPos, abs_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]

/-- On the positive Gauss size-reduction edge, the index-two conventional
cell with columns `e₁` and `2 e₂ - e₁` is orthogonal. Conversely,
orthogonality of this conventional cell forces that edge condition.
Unlike an integral primitive basis change, this matrix has determinant `2`. -/
theorem gram_shiftedConventionalCell_diagonal_iff
    (G : Matrix (Fin 2) (Fin 2) ℝ) (hSymm : G 0 1 = G 1 0) :
    (let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 2];
     S.transpose * G * S =
       !![G 0 0, 0; 0, 4 * G 1 1 - G 0 0]) ↔
      2 * G 0 1 = G 0 0 := by
  constructor
  · intro h
    dsimp at h
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro hEdge
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-- A determinant-minus-one integral Gram symmetry fixing the first vector of
a Gauss-reduced basis has shear coefficient between minus one and one.
The metric relation determines the shear coefficient: the three possibilities
are the axis reflection and the positive/negative unit shear-reflections.
An arbitrary reflection need not fix that particular basis vector. -/
theorem gram_reduced_fixedFirst_reflection_bound
    (G : Matrix (Fin 2) (Fin 2) ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hPos : 0 < G 0 0)
    (hOff : 2 * |G 0 1| ≤ G 0 0)
    (hFirst : A 0 0 = 1 ∧ A 1 0 = 0)
    (hDet : A.det = -1)
    (hInv :
      (A.map (Int.cast : ℤ → ℝ)).transpose * G *
        (A.map (Int.cast : ℤ → ℝ)) = G) :
    ((-1 : ℤ) ≤ A 0 1 ∧ A 0 1 ≤ 1) ∧
      2 * G 0 1 = (A 0 1 : ℝ) * G 0 0 := by
  have hRelation :=
    gram_fixedFirst_reflection_relation G A hFirst hDet hInv
  have hAbs : |(A 0 1 : ℝ)| ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hPos).mp
    calc
      |(A 0 1 : ℝ)| * G 0 0 = |(A 0 1 : ℝ) * G 0 0| := by
        rw [abs_mul, abs_of_pos hPos]
      _ = 2 * |G 0 1| := by
        rw [← hRelation, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      _ ≤ 1 * G 0 0 := by simpa only [one_mul] using hOff
  have hZBound : (-1 : ℤ) ≤ A 0 1 ∧ A 0 1 ≤ 1 := by
    exact_mod_cast (abs_le.mp hAbs)
  exact ⟨hZBound, hRelation⟩

/-- The sum and difference of two primitive lattice vectors form an orthogonal
conventional cell exactly when the vectors have equal squared lengths.

For a symmetric Gram metric `G`, the columns of `S = !![1, 1; 1, -1]`
are the sum and difference of the primitive basis vectors. When `G₀₀ = G₁₁`,
the conventional squared lengths are `2 * (G₀₀ + G₀₁)` and
`2 * (G₀₀ - G₀₁)`. This is the metric relation underlying the
centered-rectangular Bravais class. The matrix `S` has determinant `-2`,
so this conventional cell is not an integral primitive basis change. -/
theorem gram_sumDiff_diagonal_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let S : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1];
     S.transpose * G * S =
       !![2 * (G 0 0 + G 0 1), 0;
          0, 2 * (G 0 0 - G 0 1)]) ↔ G 0 0 = G 1 1 := by
  constructor
  · intro h
    dsimp at h
    have h01 := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
    linarith
  · intro hDiag
    dsimp
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

end

end Matrix
