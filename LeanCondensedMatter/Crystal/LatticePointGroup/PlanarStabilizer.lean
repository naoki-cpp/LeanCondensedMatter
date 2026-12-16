import LeanCondensedMatter.Crystal.LatticePointGroup.PlanarReduction
import LeanCondensedMatter.Crystal.LatticePointGroup.Gram
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.PlanarGram
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Integral conjugacy of planar lattice point groups

The possible first columns of a symmetry lie on at most three shortest lines.
Compute the stabilizer of the first line, then its cosets over those lines. The
two rectangular stabilizers have equal size but different reductions modulo two.
Compare Kurlin, [*Mathematics of 2-dimensional lattices*, Example 3.2 and §6](https://arxiv.org/abs/2201.05150).
-/

namespace LeanCondensedMatter.Crystal

open Matrix

local notation "GL₂" => GeneralLinearGroup (Fin 2) ℤ
local notation "Gram₂" => Matrix (Fin 2) (Fin 2) ℝ

namespace PlanarBravaisType

private def axis (s : ℤ) : GL₂ :=
  let A := !![1, s; 0, -1]
  have h : A * A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  ⟨A, A, h, h⟩

private def swap : GL₂ := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by decide, by decide⟩

private def signs : Finset GL₂ := {1, -1}

private def paired (r : GL₂) : Finset GL₂ := {r, -r, 1, -1}

private noncomputable def firstLine (G : Gram₂) : Finset GL₂ :=
  if G 0 1 = 0 then paired (axis 0)
  else if 2 * G 0 1 = G 0 0 then paired (axis 1) else signs

private noncomputable def pull (G : Gram₂) (A : GL₂) : Gram₂ :=
  let M := (Int.castRingHom ℝ).mapMatrix A.val
  Mᵀ * G * M

private theorem pull_mul (G : Gram₂) (A B : GL₂) :
    pull G (A * B) = pull (pull G A) B := by
  simp only [pull, Units.val_mul, _root_.map_mul, transpose_mul, Matrix.mul_assoc]

private theorem pull_one (G : Gram₂) : pull G 1 = G := by
  simp only [pull, Units.val_one, _root_.map_one, transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem pull_neg (G : Gram₂) (A : GL₂) : pull G (-A) = pull G A := by
  simp only [pull, Units.val_neg, _root_.map_neg, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

private theorem pull_axis {G : Gram₂} (hs : G 0 1 = G 1 0) (s : ℤ)
    (h : 2 * G 0 1 = (s : ℝ) * G 0 0) : pull G (axis s) = G := by
  have hm : (Int.castRingHom ℝ).mapMatrix (axis s).val = !![1, (s : ℝ); 0, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [axis]
  unfold pull
  rw [hm]
  exact (gram_shearReflection_iff G hs s).mpr h

private theorem pull_swap {G : Gram₂} (hs : G 0 1 = G 1 0)
    (h : G 0 0 = G 1 1) : pull G swap = G := by
  have hm : (Int.castRingHom ℝ).mapMatrix swap.val = !![0, 1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swap]
  unfold pull
  rw [hm]
  exact (gram_basisSwap_iff G hs).mpr h

variable {G : Gram₂}

private theorem fixed_first (ha : 0 < G 0 0) (hb : 0 ≤ G 0 1) (ht : 2 * G 0 1 ≤ G 0 0)
    {A : GL₂} (hi : pull G A = G) (hx : A.val 0 0 = 1) (hy : A.val 1 0 = 0) :
    A ∈ firstLine G := by
  have hu : IsUnit (A.val 1 1) := by
    simpa [det_fin_two, hx, hy] using (show IsUnit A.val.det from A.isUnit.map detMonoidHom)
  rcases Int.isUnit_iff.mp hu with hd | hd
  · have h := congrArg (fun M : Gram₂ => M 0 1) hi
    simp [pull, Matrix.mul_apply, Fin.sum_univ_two, hx, hy, hd] at h
    have hz : A.val 0 1 = 0 := h.resolve_left ha.ne'
    have he : A = 1 := by
      apply Units.ext
      rw [← Matrix.ext_iff]
      simp [Fin.forall_fin_two, hx, hy, hd, hz, Matrix.one_apply]
    unfold firstLine
    split_ifs <;> simp [he, paired, signs]
  · obtain ⟨⟨hmin, hmax⟩, h⟩ := gram_reduced_fixedFirst_reflection_bound G A.val ha
      (by rwa [abs_of_nonneg hb]) ⟨hx, hy⟩ (by simp [det_fin_two, hx, hy, hd]) hi
    have he : A = axis (A.val 0 1) := by
      apply Units.ext
      simp [← Matrix.ext_iff, Fin.forall_fin_two, axis, hx, hy, hd]
    have hk : A.val 0 1 = -1 ∨ A.val 0 1 = 0 ∨ A.val 0 1 = 1 := by omega
    rcases hk with hk | hk | hk <;> rw [hk] at he h <;> norm_num at h
    · linarith
    · simp [firstLine, h, he, paired]
    · simp [firstLine, show G 0 1 ≠ 0 by linarith, h, he, paired]

private theorem first_mem (ha : 0 < G 0 0) (hb : 0 ≤ G 0 1) (ht : 2 * G 0 1 ≤ G 0 0)
    {A : GL₂} (hi : pull G A = G) (hy : A.val 1 0 = 0) : A ∈ firstLine G := by
  have hu : IsUnit (A.val 0 0 * A.val 1 1) := by
    simpa [det_fin_two, hy] using (show IsUnit A.val.det from A.isUnit.map detMonoidHom)
  rcases Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left hu) with hx | hx
  · exact fixed_first ha hb ht hi hx hy
  have h := fixed_first ha hb ht (A := -A) (by rw [pull_neg, hi]) (by simp [hx]) (by simp [hy])
  unfold firstLine at h ⊢
  split_ifs at h ⊢ <;> simp only [paired, signs, Finset.mem_insert, Finset.mem_singleton,
    neg_eq_iff_eq_neg, neg_neg] at h ⊢ <;> tauto

private theorem pull_of_first_mem (hs : G 0 1 = G 1 0)
    {A : GL₂} (h : A ∈ firstLine G) : pull G A = G := by
  have aux (s : ℤ) (he : 2 * G 0 1 = (s : ℝ) * G 0 0) (hm : A ∈ paired (axis s)) :
      pull G A = G := by
    simp only [paired, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> simp only [pull_neg, pull_one, pull_axis hs s he]
  unfold firstLine at h
  split_ifs at h with h₀ h₁
  · exact aux 0 (by simp [h₀]) h
  · exact aux 1 (by simpa using h₁) h
  · simp only [signs, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> simp only [pull_neg, pull_one]


private def leftCoset (r : GL₂) (s : Finset GL₂) : Finset GL₂ := s.image (r * ·)

private noncomputable def stabilizer (G : Gram₂) : Finset GL₂ :=
  let s := firstLine G
  if G 0 0 = G 1 1 then
    if 2 * G 0 1 = G 0 0 then s ∪ leftCoset swap s ∪ leftCoset (axis 1 * swap) s
    else s ∪ leftCoset swap s
  else s

private theorem mem_stabilizer {A : GL₂} :
    A ∈ stabilizer G ↔ A ∈ firstLine G ∨ G 0 0 = G 1 1 ∧
      (A ∈ leftCoset swap (firstLine G) ∨ 2 * G 0 1 = G 0 0 ∧
        A ∈ leftCoset (axis 1 * swap) (firstLine G)) := by
  unfold stabilizer
  split_ifs <;> simp_all only [Finset.mem_union] <;> tauto

private theorem pull_iff (hs : G 0 1 = G 1 0) (ha : 0 < G 0 0) (hac : G 0 0 ≤ G 1 1)
    (hb : 0 ≤ G 0 1) (ht : 2 * G 0 1 ≤ G 0 0) (A : GL₂) :
    pull G A = G ↔ A ∈ stabilizer G := by
  rw [mem_stabilizer]
  constructor
  · intro hi
    have h := congrArg (fun M : Gram₂ => M 0 0) hi
    simp only [pull, Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, Int.coe_castRingHom, ← hs] at h
    rcases reduced_gram_shortest_direction ha hac hb ht (A.val 0 0) (A.val 1 0)
      (by linarith only [h]) with hy | ⟨he, hx | ⟨ht', hd⟩⟩
    · exact Or.inl (first_mem ha hb ht hi hy)
    · refine Or.inr ⟨he, Or.inl (Finset.mem_image.mpr ⟨swap * A, ?_, ?_⟩)⟩
      · exact first_mem ha hb ht (by rw [pull_mul, pull_swap hs he, hi])
          (by simp [swap, Matrix.mul_apply, Fin.sum_univ_two, hx])
      · rw [← _root_.mul_assoc, show swap * swap = 1 by decide, _root_.one_mul]
    · refine Or.inr ⟨he, Or.inr ⟨ht', Finset.mem_image.mpr ⟨swap * axis 1 * A, ?_, ?_⟩⟩⟩
      · exact first_mem ha hb ht
          (by rw [pull_mul, pull_mul, pull_swap hs he, pull_axis hs 1 (by simpa using ht'), hi])
          (by simp [swap, axis, Matrix.mul_apply, Fin.sum_univ_two, hd])
      · rw [← _root_.mul_assoc, show axis 1 * swap * (swap * axis 1) = 1 by decide, _root_.one_mul]
  · rintro (hm | ⟨he, hm | ⟨ht', hm⟩⟩)
    · exact pull_of_first_mem hs hm
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
      rw [pull_mul, pull_swap hs he, pull_of_first_mem hs hB]
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hm
      rw [pull_mul, pull_mul, pull_axis hs 1 (by simpa using ht'), pull_swap hs he,
        pull_of_first_mem hs hB]

private def Conjugate (f g : GL₂ → Prop) : Prop :=
  ∃ P : GL₂, ∀ A : GL₂, f A ↔ g (P * A * P⁻¹)

variable {f g h : GL₂ → Prop}

private theorem Conjugate.of_iff (he : ∀ A, f A ↔ g A) : Conjugate f g :=
  ⟨1, fun A => by simpa using he A⟩

private theorem Conjugate.trans (hfg : Conjugate f g) (hgh : Conjugate g h) : Conjugate f h := by
  obtain ⟨P, hp⟩ := hfg
  obtain ⟨Q, hq⟩ := hgh
  refine ⟨Q * P, fun A => ?_⟩
  simpa only [_root_.mul_inv_rev, _root_.mul_assoc] using (hp A).trans (hq _)

private theorem Conjugate.symm (hfg : Conjugate f g) : Conjugate g f := by
  obtain ⟨P, hp⟩ := hfg
  refine ⟨P⁻¹, fun A => ?_⟩
  simpa only [inv_inv, _root_.mul_assoc, mul_inv_cancel, _root_.mul_one, mul_inv_cancel_left]
    using (hp (P⁻¹ * A * P)).symm

private theorem conjugate_pull (G : Gram₂) (P : GL₂) :
    Conjugate (fun A => pull G A = G) (fun A => pull (pull G P) A = pull G P) := by
  refine ⟨P⁻¹, fun A => ?_⟩
  dsimp only
  rw [← pull_mul, inv_inv, ← _root_.mul_assoc, mul_inv_cancel_left, pull_mul]
  refine ⟨fun h => by rw [h], fun h => ?_⟩
  have he := congrArg (fun M => pull M P⁻¹) h
  simpa only [← pull_mul, mul_inv_cancel_right, mul_inv_cancel, pull_one] using he

private def normal : PlanarBravaisType → Finset GL₂
  | .oblique => signs
  | .primitiveRectangular => paired (axis 0)
  | .centeredRectangular => paired swap
  | .square => paired (axis 0) ∪ leftCoset swap (paired (axis 0))
  | .hexagonal =>
    let s := paired (axis 1)
    s ∪ leftCoset swap s ∪ leftCoset (axis 1 * swap) s

private theorem conjugate_centered :
    Conjugate (fun A => A ∈ paired (axis 1)) (fun A => A ∈ paired swap) := by
  let U : GL₂ := ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by decide, by decide⟩
  have hs : MulAut.conj U (axis 1) = swap := by decide +revert
  have hn : MulAut.conj U (-(axis 1)) = -swap := by decide +revert
  have ho : MulAut.conj U (-1) = -1 := by decide +revert
  refine ⟨U, fun A => ?_⟩
  change A ∈ paired (axis 1) ↔ MulAut.conj U A ∈ paired swap
  simp only [paired, Finset.mem_insert, Finset.mem_singleton]
  simp only [← (MulAut.conj U).injective.eq_iff (a := A), hs, hn, ho, _root_.map_one]

private theorem conjugate_reduced_of_nonneg {k : PlanarBravaisType}
    (hs : G 0 1 = G 1 0) (ha : 0 < G 0 0) (hac : G 0 0 ≤ G 1 1)
    (hb : 0 ≤ G 0 1) (ht : 2 * G 0 1 ≤ G 0 0) (hk : k.Matches G) :
    Conjugate (fun A => pull G A = G) (fun A => A ∈ normal k) := by
  refine (Conjugate.of_iff (pull_iff hs ha hac hb ht)).trans ?_
  suffices he : stabilizer G = normal k ∨
      stabilizer G = paired (axis 1) ∧ normal k = paired swap by
    rcases he with he | ⟨he, hr⟩
    · exact Conjugate.of_iff fun A => by rw [he]
    · rw [he, hr]
      exact conjugate_centered
  cases k <;> simp only [Matches, abs_of_nonneg hb] at hk
  · obtain ⟨hlt, hp, hu⟩ := hk
    left
    simp [stabilizer, firstLine, normal, hlt.ne, show G 0 1 ≠ 0 by linarith, hu.ne]
  · left
    simp [stabilizer, firstLine, normal, hk.1.ne, show G 0 1 = 0 by linarith [hk.2]]
  · rcases hk with ⟨he, hp, hu⟩ | ⟨hlt, he⟩
    · left
      simp only [stabilizer, firstLine, normal, ite_eq_left he,
        ite_eq_right (show G 0 1 ≠ 0 by linarith), ite_eq_right hu.ne]
      decide
    · right
      simp [stabilizer, firstLine, normal, hlt.ne, he, show G 0 1 ≠ 0 by linarith]
  · left
    have hz : G 0 1 = 0 := by linarith [hk.2]
    simp only [stabilizer, firstLine, normal, ite_eq_left hk.1, ite_eq_left hz,
      ite_eq_right (show 2 * G 0 1 ≠ G 0 0 by linarith)]
  · left
    simp only [stabilizer, firstLine, normal, ite_eq_left hk.1, ite_eq_left hk.2,
      ite_eq_right (show G 0 1 ≠ 0 by linarith [hk.2])]

private theorem conjugate_reduced {k : PlanarBravaisType}
    (hs : G 0 1 = G 1 0) (ha : 0 < G 0 0) (hac : G 0 0 ≤ G 1 1)
    (ht : 2 * |G 0 1| ≤ G 0 0) (hk : k.Matches G) :
    Conjugate (fun A => pull G A = G) (fun A => A ∈ normal k) := by
  rcases le_or_gt 0 (G 0 1) with hb | hb
  · exact conjugate_reduced_of_nonneg hs ha hac hb (by rwa [abs_of_nonneg hb] at ht) hk
  let H := pull G (axis 0)
  have h₀ : H 0 0 = G 0 0 := by simp [H, pull, axis, Matrix.mul_apply, Fin.sum_univ_two]
  have h₁ : H 1 1 = G 1 1 := by simp [H, pull, axis, Matrix.mul_apply, Fin.sum_univ_two]
  have h₂ : H 0 1 = -G 0 1 := by simp [H, pull, axis, Matrix.mul_apply, Fin.sum_univ_two]
  have h₃ : H 1 0 = -G 1 0 := by simp [H, pull, axis, Matrix.mul_apply, Fin.sum_univ_two]
  refine (conjugate_pull G (axis 0)).trans (conjugate_reduced_of_nonneg (G := H)
    (by rw [h₂, h₃, hs]) (by rwa [h₀]) (by rwa [h₀, h₁]) (by rw [h₂]; exact neg_nonneg.mpr hb.le)
    (by rw [h₂, h₀, ← abs_of_neg hb]; exact ht) ?_)
  simpa only [Matches, h₀, h₁, h₂, abs_neg] using hk

-- The axis-aligned group acts trivially on the quotient by twice the lattice.
-- The centered rectangle exchanges the two primitive vectors there.
private theorem not_conjugate_rectangular :
    ¬Conjugate (fun A => A ∈ paired swap) (fun A => A ∈ paired (axis 0)) := by
  rintro ⟨P, hp⟩
  let φ := (Int.castRingHom (ZMod 2)).mapMatrix (m := Fin 2)
  have aux (A : GL₂) (hm : A ∈ paired (axis 0)) : φ A.val = 1 := by
    simp only [paired, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide +revert
  have he := aux _ ((hp swap).mp (by decide))
  have hw : φ swap.val = 1 := by
    have h := congrArg (fun M => φ (P⁻¹).val * M * φ P.val) he
    simpa only [Matrix.mul_one, ← _root_.map_mul, ← Units.val_mul, ← _root_.mul_assoc,
      inv_mul_cancel_left, inv_mul_cancel, _root_.one_mul, inv_mul_cancel_right, Units.val_one,
      _root_.map_one] using h
  exact (show φ swap.val ≠ 1 by dsimp only [φ]; decide) hw

private theorem normal_card (k : PlanarBravaisType) :
    (normal k).card = match k with
      | .oblique => 2
      | .primitiveRectangular | .centeredRectangular => 4
      | .square => 8
      | .hexagonal => 12 := by
  cases k <;> decide

private theorem normal_injective {k l : PlanarBravaisType}
    (h : Conjugate (fun A => A ∈ normal k) (fun A => A ∈ normal l)) : k = l := by
  have he : (normal k).card = (normal l).card := by
    obtain ⟨P, hp⟩ := h
    exact Finset.card_equiv (MulAut.conj P).toEquiv hp
  rw [normal_card, normal_card] at he
  cases k <;> cases l <;> try first | rfl | contradiction
  · exact (not_conjugate_rectangular h.symm).elim
  · exact (not_conjugate_rectangular h).elim

end PlanarBravaisType

namespace latticePointGroup

open PlanarBravaisType

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {M : Submodule ℤ W} [DiscreteTopology M] [IsZLattice ℝ M]
    {k l : PlanarBravaisType}

private theorem conjugate_normal (b : Module.Basis (Fin 2) ℤ L) (hk : HasPlanarBravaisType L k) :
    Conjugate (fun A => (GeneralLinearGroup.toLin' b A).toLinearEquiv ∈ (representation L).range)
      (fun A => A ∈ normal k) := by
  obtain ⟨d, hac, ht, hm⟩ := hk
  let G (c : Module.Basis (Fin 2) ℤ L) := gram ℝ (fun i => (c i : V))
  have ha : 0 < G d 0 0 := real_inner_self_pos.mpr fun h => d.ne_zero 0 (Subtype.ext h)
  have hs : G d 0 1 = G d 1 0 := real_inner_comm _ _
  obtain ⟨P, he⟩ := exists_gram_congruence_of_bases b d
  have hc : pull (G b) P = G d := he
  have h := conjugate_pull (G b) P
  rw [hc] at h
  refine (Conjugate.of_iff ?_).trans (h.trans (conjugate_reduced hs ha hac ht hm))
  exact mem_representation_range_toLin_iff_gram_congruence L b

/-- Two full planar lattices have the same Bravais type exactly when their
intrinsic point groups are integrally conjugate in arbitrary primitive bases.
This compares the actions on the lattices, not abstract groups, Gram isometry
classes or symmetries of a decorated motif. -/
theorem planarBravaisType_eq_iff_integral_conjugacy
    (b : Module.Basis (Fin 2) ℤ L) (c : Module.Basis (Fin 2) ℤ M)
    (hk : HasPlanarBravaisType L k) (hl : HasPlanarBravaisType M l) :
    k = l ↔ ∃ P : GL₂, ∀ A : GL₂,
      (GeneralLinearGroup.toLin' b A).toLinearEquiv ∈ (representation L).range ↔
      (GeneralLinearGroup.toLin' c (P * A * P⁻¹)).toLinearEquiv ∈ (representation M).range := by
  have hb := conjugate_normal b hk
  have hc := conjugate_normal c hl
  constructor
  · rintro rfl
    exact hb.trans hc.symm
  · intro h
    refine normal_injective (hb.symm.trans (Conjugate.trans ?_ hc))
    exact h

end latticePointGroup

end LeanCondensedMatter.Crystal
