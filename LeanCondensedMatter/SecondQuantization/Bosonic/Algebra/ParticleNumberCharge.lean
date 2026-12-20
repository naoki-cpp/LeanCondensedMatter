import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.SupportShift
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import Mathlib.Analysis.Complex.Norm

set_option linter.style.header false

/-!
# Bosonic particle-number charge and sector bounds

Creation raises the homogeneous degree by one. Annihilation lowers it by one
only on nonzero output; the vacuum is killed (Robinson, arXiv:1204.0712,
pp. 2–3). Here the degree is the total particle number, not a mode occupation.
A bare normal-ordered two-body vertex has a sharp falling-factorial bound in that degree.
It does not include a pair-counting prefactor from the interaction Hamiltonian.
-/

namespace SecondQuantization
namespace Bosonic

variable {Mode : Type*}

/-- **`annihilate i` carries particle-number charge `-1`**: it only ever connects a basis state
`m` to a basis state `n` with one fewer particle. -/
theorem carriesParticleNumberCharge_annihilate (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℤ)) (annihilate i) (-1) := by
  refine Finsupp.CarriesShift.of_single_smul (annihilate_basisState_eq i) ?_
  intro n hn
  have hi : n i ≠ 0 := fun h => hn (by simp [h])
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq]
  exact_mod_cast particleNumber_removeOccupation_of_pos hi

/-- **`create i` carries particle-number charge `+1`**: it only ever connects a basis state `m` to
a basis state `n` with one more particle. -/
theorem carriesParticleNumberCharge_create (i : Mode) :
    Finsupp.CarriesShift
      (fun n : Occupation Mode => (particleNumber n : ℤ)) (create i) 1 := by
  refine Finsupp.CarriesShift.of_single_smul (create_basisState_eq i) ?_
  intro n _
  simp only [particleNumber_createOccupation, Nat.cast_add, Nat.cast_one]

open Common

noncomputable section

/-- With all four legs in mode `i`, the bare quartic vertex is diagonal with eigenvalue
`nᵢ (nᵢ − 1)`, including zero and one particle in that mode. This is the `k = 2` case of
König–Hucht, arXiv:2008.11139, §2.3, (2.8)–(2.9); there is no unordered-pair factor here. -/
theorem quarticVertex_sameMode_basisState (i : Mode) (n : Occupation Mode) :
    fieldVertexOperator create annihilate NumberConservingVertexLabel.localLeg
        (⟨fun _ => i, fun _ => i⟩ : NumberConservingVertexLabel Mode 2) (basisState n) =
      ((n i : ℂ) * ((n i - 1 : ℕ) : ℂ)) • basisState n := by
  change create i (create i (annihilate i (annihilate i (basisState n)))) = _
  by_cases hn : n i = 0
  · simp [annihilate_basisState_of_zero hn, hn]
  by_cases hm : removeOccupation i n i = 0
  · rw [removeOccupation_apply_same] at hm
    simp only [annihilate_basisState_eq i n, map_smul,
      annihilate_basisState_of_zero (show removeOccupation i n i = 0 by simpa using hm),
      map_zero, smul_zero, hm, Nat.cast_zero, mul_zero, zero_smul]
  have restore (x : Occupation Mode) (hx : x i ≠ 0) :
      create i (basisState (removeOccupation i x)) =
        (Real.sqrt (x i : ℝ) : ℂ) • basisState x := by
    have h : ((x i - 1 : ℕ) : ℝ) + 1 = (x i : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx)
    rw [create_basisState_eq, createOccupation_removeOccupation_of_pos hx,
      removeOccupation_apply_same, h]
  have square (k : ℕ) :
      (Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ) = (k : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) k)
  simp only [annihilate_basisState_eq, map_smul, restore _ hm, restore _ hn,
    smul_smul, removeOccupation_apply_same]
  calc
    _ = (((Real.sqrt (n i : ℝ) : ℂ) * (Real.sqrt (n i : ℝ) : ℂ)) *
        ((Real.sqrt ((n i - 1 : ℕ) : ℝ) : ℂ) *
          (Real.sqrt ((n i - 1 : ℕ) : ℝ) : ℂ))) • basisState n := by
      congr 1
      ring
    _ = _ := by rw [square, square]

/-- A normal-ordered two-body vertex has every matrix coefficient bounded by
`N (N - 1)` on inputs of total occupation `N`. This is sharp when the four modes
coincide and all particles occupy that mode, by `quarticVertex_sameMode_basisState`.
For comparison, Lewin–Nam–Rougerie, arXiv:1410.0335, Eq. (2.7), use the
binomial convention `N.choose 2` for the trace of their two-body reduced density,
not the bare ordered-pair vertex. -/
theorem norm_matrixCoeff_quarticVertexOperator_le (q : NumberConservingVertexLabel Mode 2)
    (m n : Occupation Mode) :
    ‖Common.matrixCoeff (fieldVertexOperator create annihilate NumberConservingVertexLabel.localLeg q) m n‖ ≤
      (particleNumber n : ℝ) * ((particleNumber n - 1 : ℕ) : ℝ) := by
  classical
  let i := q.annihilationModes 0
  let j := q.annihilationModes 1
  let k := q.creationModes 1
  let l := q.creationModes 0
  let u := removeOccupation i n
  let v := removeOccupation j u
  let w := createOccupation k v
  let N := particleNumber n
  change _ ≤ (N : ℝ) * ((N - 1 : ℕ) : ℝ)
  change ‖(create l (create k (annihilate j (annihilate i (basisState n))))) m‖ ≤ _
  by_cases hi : n i = 0
  · rw [annihilate_basisState_of_zero hi]
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    positivity
  rw [annihilate_basisState_eq, map_smul]
  by_cases hj : u j = 0
  · rw [annihilate_basisState_of_zero hj]
    simp only [smul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    positivity
  have hu : particleNumber u + 1 = N := particleNumber_removeOccupation_of_pos hi
  have hv : particleNumber v + 1 = particleNumber u := particleNumber_removeOccupation_of_pos hj
  have hw : particleNumber w = particleNumber v + 1 := particleNumber_createOccupation k v
  have ha : (n i : ℝ) ≤ N := by exact_mod_cast occupation_le_particleNumber n i
  have hb : (u j : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show u j ≤ N - 1 from (occupation_le_particleNumber u j).trans (by omega))
  have hc : (v k : ℝ) + 1 ≤ ((N - 1 : ℕ) : ℝ) := by
    have := occupation_le_particleNumber v k
    exact_mod_cast (show v k + 1 ≤ N - 1 by omega)
  have hd : (w l : ℝ) + 1 ≤ N := by
    have := occupation_le_particleNumber w l
    exact_mod_cast (show w l + 1 ≤ N by omega)
  simp only [annihilate_basisState_eq, map_smul, create_basisState_eq, smul_smul,
    Finsupp.smul_apply, smul_eq_mul, basisState, Finsupp.single_apply]
  split
  · simp only [mul_one, mul_assoc, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      _ ≤ Real.sqrt N * (Real.sqrt ((N - 1 : ℕ) : ℝ) *
          (Real.sqrt ((N - 1 : ℕ) : ℝ) * Real.sqrt N)) := by
        apply mul_le_mul (Real.sqrt_le_sqrt ha) _ (by positivity) (by positivity)
        exact mul_le_mul (Real.sqrt_le_sqrt hb)
          (mul_le_mul (Real.sqrt_le_sqrt hc) (Real.sqrt_le_sqrt hd)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)
      _ = _ := by
        rw [← mul_assoc (Real.sqrt ((N - 1 : ℕ) : ℝ)), Real.mul_self_sqrt (by positivity),
          mul_left_comm, Real.mul_self_sqrt (by positivity), mul_comm]
  · rw [mul_zero, norm_zero]
    positivity


end
end Bosonic
end SecondQuantization
