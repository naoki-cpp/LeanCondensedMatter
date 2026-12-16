/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Planar Gram matrix constraints

Planar rotations and reflections impose explicit constraints on a symmetric Gram matrix.
The elementary congruence identities require no lattice reduction. The later results
specialize to sign-independent Gauss metric conditions and index-two conventional cells.
See Bright, Cooper and Kurlin, [*Geographic style maps for two-dimensional lattices*,
Acta Cryst. A79 (2023), Definition 2.1 and §3](https://doi.org/10.1107/S2053273322010075).
The signed Gauss region allows either sign of the cross term; orthogonality is a boundary
condition only after identifying the sign or choosing a non-acute/non-obtuse representative.
The reflection criterion detects whether an integral symmetry of determinant minus one
exists; it does not classify the full stabilizer up to integral conjugacy.
-/

namespace Matrix

noncomputable section


/-- A shear reflection preserves a symmetric planar form precisely when its
shear coefficient relates the off-diagonal entry to the first diagonal entry. -/
theorem gram_shearReflection_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (k : ℝ) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, k; 0, -1];
      A.transpose * G * A = G) ↔ 2 * G 0 1 = k * G 0 0 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨_, h⟩, _⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h
    linarith
  · intro h
    have hk := congrArg (fun z : ℝ => k * z) h
    split_ands <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm] <;> linarith

/-- The companion matrix of `X² - k X + 1` preserves a symmetric planar
form exactly when the diagonal entries agree and twice the cross term is
`k` times their common value. The quarter-turn and sixth-turn cases are
obtained by setting `k` to zero and one. -/
theorem gram_companion_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (k : ℝ) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, k];
      A.transpose * G * A = G) ↔
      G 0 0 = G 1 1 ∧ 2 * G 0 1 = k * G 0 0 := by
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  constructor
  · rintro ⟨⟨hDiag, h⟩, _⟩
    have hd : G 1 1 = G 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_two] using hDiag
    refine ⟨hd.symm, ?_⟩
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm, hd] at h
    linarith
  · rintro ⟨hDiag, hOff⟩
    have hk := congrArg (fun z : ℝ => k * z) hOff
    split_ands <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm, ← hDiag] <;> linarith

/-- Swapping two primitive basis vectors preserves a symmetric Gram matrix
exactly when they have equal squared lengths. This is the rhombic primitive-basis
condition relevant to the centered-rectangular Bravais class. It is not by
itself an exhaustive characterization of that class. -/
theorem gram_basisSwap_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) :
    (let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0];
      A.transpose * G * A = G) ↔ G 0 0 = G 1 1 := by
  rw [← Matrix.ext_iff]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, ← hSymm, eq_comm (a := G 1 1)]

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
    simpa [Matrix.det_fin_two, hFirst.1, hFirst.2] using hDet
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
  simp only [hNeg, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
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
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  constructor <;> intro h <;> split_ands <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm] at h ⊢ <;> linarith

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
  refine ⟨?_, hRelation⟩
  have hAbs : |(A 0 1 : ℝ)| ≤ 1 := by
    apply (mul_le_mul_iff_of_pos_right hPos).mp
    rw [one_mul, ← abs_of_pos hPos, ← abs_mul, ← hRelation, abs_mul,
      abs_of_pos hPos, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact hOff
  exact_mod_cast (abs_le.mp hAbs)

private theorem le_reduced_norm_sq_of_snd_ne_zero {a b c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hb : 2 * |b| ≤ a) (x y : ℤ) (hy : y ≠ 0) :
    c ≤ a * (x : ℝ) ^ 2 + 2 * b * x * y + c * (y : ℝ) ^ 2 := by
  -- x² + y² - |xy| and y² are positive integers, hence both at least one.
  have hi : 0 < x ^ 2 + y ^ 2 - |x * y| := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y,
      sq_nonneg x, sq_pos_of_ne_zero hy]
  have h : 1 ≤ (x : ℝ) ^ 2 + (y : ℝ) ^ 2 - |(x : ℝ) * y| := by
    exact_mod_cast Int.add_one_le_of_lt hi
  have hxy := neg_abs_le (2 * b * ((x : ℝ) * y))
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hxy
  have hy' : 1 ≤ (y : ℝ) ^ 2 := by exact_mod_cast Int.add_one_le_of_lt (sq_pos_of_ne_zero hy)
  linarith only [mul_le_mul_of_nonneg_left h ha.le, hxy,
    mul_le_mul_of_nonneg_right hb (abs_nonneg ((x : ℝ) * y)),
    mul_le_mul_of_nonneg_left hy' (sub_nonneg.mpr hac)]

/-- For a Gauss-reduced metric with nonnegative cross term, the shortest
directions are the first axis, also the second axis for equal lengths, and
also the difference of the axes at the hexagonal corner. -/
theorem reduced_gram_shortest_direction {a b c : ℝ}
    (ha : 0 < a) (hac : a ≤ c) (hb : 0 ≤ b) (ht : 2 * b ≤ a)
    (x y : ℤ) (h : a * (x : ℝ) ^ 2 + 2 * b * x * y + c * (y : ℝ) ^ 2 = a) :
    y = 0 ∨ a = c ∧ (x = 0 ∨ 2 * b = a ∧ x + y = 0) := by
  by_cases hy : y = 0
  · exact Or.inl hy
  have hc : a = c := hac.antisymm (h ▸ le_reduced_norm_sq_of_snd_ne_zero ha hac
    (by rwa [abs_of_nonneg hb]) x y hy)
  refine Or.inr ⟨hc, ?_⟩
  by_cases hx : x = 0
  · exact Or.inl hx
  subst c
  have hneg : (x : ℝ) * y < 0 := by
    by_contra! hp
    have hsq : (1 : ℝ) ≤ (x : ℝ) ^ 2 := by
      exact_mod_cast Int.add_one_le_of_lt (sq_pos_of_ne_zero hx)
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    linarith only [h, mul_nonneg hb hp, mul_le_mul_of_nonneg_left hsq ha.le,
      mul_pos ha (sq_pos_of_ne_zero hy')]
  have hone : (x : ℝ) * y ≤ -1 := by
    have : x * y < 0 := by exact_mod_cast hneg
    exact_mod_cast Int.le_sub_one_of_lt this
  have hs := mul_nonneg ha.le (sq_nonneg ((x : ℝ) + y))
  have hu := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht) hneg.le
  have he := mul_le_mul_of_nonneg_left hone ha.le
  right
  constructor
  · refine ht.eq_or_lt.resolve_right fun hlt => ?_
    linarith only [h, hs, he, mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hneg]
  · by_contra hn
    have hn' : (x : ℝ) + y ≠ 0 := by exact_mod_cast hn
    linarith only [h, hu, he, mul_pos ha (sq_pos_of_ne_zero hn')]

private theorem reduced_gram_diagonal_le {G H : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : G 0 1 = G 1 0) (hPos : 0 < G 0 0)
    (hDiag : G 0 0 ≤ G 1 1) (hOff : 2 * |G 0 1| ≤ G 0 0)
    (hOrder : H 0 0 ≤ H 1 1)
    (P : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
    (h : (P.val.map (Int.cast : ℤ → ℝ)).transpose * G * P.val.map (Int.cast : ℤ → ℝ) = H) :
    G 0 0 ≤ H 0 0 ∧ G 1 1 ≤ H 1 1 := by
  have hcol (j : Fin 2) : H j j = G 0 0 * (P.val 0 j : ℝ) ^ 2 +
      2 * G 0 1 * P.val 0 j * P.val 1 j + G 1 1 * (P.val 1 j : ℝ) ^ 2 := by
    rw [← h]
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm]
    ring
  have hbound (j : Fin 2) (hy : P.val 1 j ≠ 0) : G 1 1 ≤ H j j := by
    rw [hcol]
    exact le_reduced_norm_sq_of_snd_ne_zero hPos hDiag hOff _ _ hy
  by_cases h10 : P.val 1 0 = 0
  · have hu : IsUnit (P.val 0 0 * P.val 1 1) := by
      simpa [det_fin_two, h10] using (show IsUnit P.val.det from P.isUnit.map detMonoidHom)
    refine ⟨?_, hbound 1 (isUnit_of_mul_isUnit_right hu).ne_zero⟩
    rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu) with hx | hx <;>
      simp [hcol, h10, hx]
  · exact ⟨hDiag.trans (hbound 0 h10), (hbound 0 h10).trans hOrder⟩

/-- Unimodularly congruent Gauss-reduced metrics have the same squared successive
minima and absolute cross term. Compare Kurlin, *Mathematics of 2-dimensional
lattices*, [Proposition 3.10(a)](https://arxiv.org/abs/2201.05150): here we
allow either sign of the second vector instead of choosing a non-acute basis. -/
theorem reduced_gram_entries_eq_of_congruent {G H : Matrix (Fin 2) (Fin 2) ℝ}
    (hG : G 0 1 = G 1 0) (ha : 0 < G 0 0)
    (hac : G 0 0 ≤ G 1 1) (hb : 2 * |G 0 1| ≤ G 0 0)
    (hH : H 0 1 = H 1 0) (ha' : 0 < H 0 0)
    (hac' : H 0 0 ≤ H 1 1) (hb' : 2 * |H 0 1| ≤ H 0 0)
    (P : (Matrix (Fin 2) (Fin 2) ℤ)ˣ)
    (h : (P.val.map (Int.cast : ℤ → ℝ)).transpose * G * P.val.map (Int.cast : ℤ → ℝ) = H) :
    G 0 0 = H 0 0 ∧ |G 0 1| = |H 0 1| ∧ G 1 1 = H 1 1 := by
  let A := P.val.map (Int.cast : ℤ → ℝ)
  let B := (P⁻¹).val.map (Int.cast : ℤ → ℝ)
  have hAB : A * B = 1 := by
    change (Int.castRingHom ℝ).mapMatrix P.val * (Int.castRingHom ℝ).mapMatrix (P⁻¹).val = 1
    rw [← _root_.map_mul, Units.mul_inv, _root_.map_one]
  have hi : B.transpose * H * B = G := by
    rw [← h]
    change B.transpose * (A.transpose * G * A) * B = G
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.transpose_mul, hAB,
      transpose_one, Matrix.one_mul, Matrix.mul_assoc, hAB, Matrix.mul_one]
  obtain ⟨h₀, h₁⟩ := reduced_gram_diagonal_le hG ha hac hb hac' P h
  obtain ⟨h₀', h₁'⟩ := reduced_gram_diagonal_le hH ha' hac' hb' hac P⁻¹ hi
  have e₀ := h₀.antisymm h₀'
  have e₁ := h₁.antisymm h₁'
  refine ⟨e₀, (sq_eq_sq_iff_abs_eq_abs _ _).mp ?_, e₁⟩
  have hd : G.det = H.det := by
    rw [← h, det_mul, det_mul, det_transpose]
    change G.det = ((Int.castRingHom ℝ).mapMatrix P.val).det * G.det *
      ((Int.castRingHom ℝ).mapMatrix P.val).det
    rw [← RingHom.map_det]
    rcases Int.isUnit_iff.mp (show IsUnit P.val.det from P.isUnit.map detMonoidHom) with hP | hP <;>
      simp [hP]
  rw [det_fin_two, det_fin_two, e₀, e₁, ← hG, ← hH] at hd
  linarith only [hd]

/-- A Gauss-reduced planar Gram matrix admits an integral reflection exactly
when the basis is orthogonal, its lengths agree, or size reduction is tight.
For unequal lengths a shortest vector lies on the first axis, fixed up to sign.
Compare Kurlin, *Mathematics of 2-dimensional lattices*, Lemma 3.3(a–b)
(https://arxiv.org/abs/2201.05150): after choosing the obtuse sign, the ordered
conorms are `|b|, a - |b|, c - |b|` for entries `a, b, c` of the reduced form. -/
theorem exists_gram_reduced_reflection_iff (G : Matrix (Fin 2) (Fin 2) ℝ)
    (hSymm : G 0 1 = G 1 0) (hPos : 0 < G 0 0)
    (hDiag : G 0 0 ≤ G 1 1) (hOff : 2 * |G 0 1| ≤ G 0 0) :
    (∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = -1 ∧
      (A.map (Int.cast : ℤ → ℝ)).transpose * G * (A.map (Int.cast : ℤ → ℝ)) = G) ↔
      G 0 1 = 0 ∨ G 0 0 = G 1 1 ∨ 2 * |G 0 1| = G 0 0 := by
  constructor
  · rintro ⟨A, hDet, hInv⟩
    rcases hDiag.eq_or_lt with h | h
    · exact Or.inr (Or.inl h)
    have h10 : A 1 0 = 0 := by
      by_contra hy
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hInv
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, ← hSymm] at h00
      linarith only [h00, h, le_reduced_norm_sq_of_snd_ne_zero hPos hDiag hOff (A 0 0) (A 1 0) hy]
    have hu : IsUnit (A 0 0 * A 1 1) := by
      simpa [det_fin_two, h10] using (show IsUnit A.det by rw [hDet]; simp)
    obtain ⟨k, ⟨hk₁, hk₂⟩, he⟩ : ∃ k : ℤ, (-1 ≤ k ∧ k ≤ 1) ∧
        2 * G 0 1 = (k : ℝ) * G 0 0 := by
      rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu) with hx | hx
      · exact ⟨_, gram_reduced_fixedFirst_reflection_bound G A hPos hOff ⟨hx, h10⟩ hDet hInv⟩
      · refine ⟨_, gram_reduced_fixedFirst_reflection_bound G (-A) hPos hOff
          (by simp [hx, h10]) (by simp [det_neg, hDet]) ?_⟩
        rw [Matrix.map_neg _ Int.cast_neg, transpose_neg, Matrix.neg_mul, Matrix.neg_mul,
          Matrix.mul_neg, neg_neg, hInv]
    have hk : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hk with hk | hk | hk <;> subst k <;> norm_num at he
    · right; right; rw [abs_of_nonpos (by linarith)]; linarith
    · exact Or.inl he
    · right; right; rw [abs_of_nonneg (by linarith)]; exact he
  have hmap (a b c d : ℤ) :
      (!![a, b; c, d].map (Int.cast : ℤ → ℝ)) = !![(a : ℝ), b; c, d] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rintro (h | h | h)
  · refine ⟨!![1, 0; 0, -1], by simp [det_fin_two], ?_⟩
    simpa [hmap] using (gram_shearReflection_iff G hSymm 0).mpr (by simp [h])
  · refine ⟨!![0, 1; 1, 0], by simp [det_fin_two], ?_⟩
    simpa [hmap] using (gram_basisSwap_iff G hSymm).mpr h
  · rcases (gram_shearReflection_either_iff G hSymm hPos).mpr h with h | h
    · exact ⟨!![1, 1; 0, -1], by simp [det_fin_two], by simpa [hmap] using h⟩
    · exact ⟨!![1, -1; 0, -1], by simp [det_fin_two], by simpa [hmap] using h⟩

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
  rw [← Matrix.ext_iff]
  simp only [Fin.forall_fin_two]
  constructor <;> intro h <;> split_ands <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← hSymm] at h ⊢ <;> linarith

end

end Matrix
