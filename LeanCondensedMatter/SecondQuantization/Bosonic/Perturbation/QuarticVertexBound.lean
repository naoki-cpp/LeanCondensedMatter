import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FieldLabel
import Mathlib.Analysis.Complex.Norm

set_option linter.style.header false

/-!
# Total-particle-number bound for a bosonic quartic vertex

A product of two annihilation and two creation operators has matrix coefficients growing at most
quadratically with the total occupation number.  This file proves the uniform bound needed to put a
single quartic vertex into the convergence-aware free Gibbs domain.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- Explicit four-ladder composition, for coordinate calculations on a quartic vertex. -/
private theorem quarticVertexOperator_eq_comp
    (q : QuarticVertexLabel Mode) :
    fieldVertexOperator create annihilate quarticLocalLeg q =
      (create (q.creationModes 0)).comp
        ((create (q.creationModes 1)).comp ((annihilate (q.annihilationModes 1)).comp (annihilate (q.annihilationModes 0)))) := by
  simp [fieldVertexOperator, orderedOperatorProduct, quarticLocalLeg,
    NumberConservingVertexLabel.localLeg_two, List.ofFn_succ, Module.End.mul_eq_comp,
    Module.End.one_eq_id]

/-- A normal-ordered two-body vertex has every matrix coefficient bounded by
`N (N - 1)` on inputs of total occupation `N`. This is sharp when the four modes
coincide and all particles occupy that mode. Compare the falling factorial
in Lewin–Nam–Rougerie, arXiv:1410.0335, Appendix A, for repeated equal modes. -/
theorem norm_matrixCoeff_quarticVertexOperator_le (q : QuarticVertexLabel Mode)
    (m n : Occupation Mode) :
    ‖Common.matrixCoeff (fieldVertexOperator create annihilate quarticLocalLeg q) m n‖ ≤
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
  rw [quarticVertexOperator_eq_comp, Common.matrixCoeff, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply]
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
