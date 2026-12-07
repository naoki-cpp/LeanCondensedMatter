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


/-- Four square-root ladder factors bounded by the same nonnegative number have product bounded by
its square. -/
private theorem sqrt_four_mul_le_sq {a b c d R : ℝ}
    (hR0 : 0 ≤ R) (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R) (hd : d ≤ R) :
    Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d ≤ R ^ 2 := by
  calc
    Real.sqrt a * Real.sqrt b * Real.sqrt c * Real.sqrt d ≤
        Real.sqrt R * Real.sqrt R * Real.sqrt R * Real.sqrt R := by
      gcongr
    _ = R ^ 2 := by
      calc
        Real.sqrt R * Real.sqrt R * Real.sqrt R * Real.sqrt R =
            (Real.sqrt R ^ 2) ^ 2 := by ring
        _ = R ^ 2 := by rw [Real.sq_sqrt hR0]

/-- The diagonal coefficient of a single ordered bosonic quartic vertex is bounded uniformly by
`(N + 2)^2`, where `N` is the total occupation of the input basis state. -/
theorem norm_matrixCoeff_quarticVertexOperator_le (q : QuarticVertexLabel Mode)
    (n : Occupation Mode) :
    ‖Common.matrixCoeff (fieldVertexOperator create annihilate quarticLocalLeg q) n n‖ ≤
      ((particleNumber n : ℝ) + 2) ^ 2 := by
  classical
  by_cases h1 : n (q.annihilationModes 0) = 0
  · rw [Common.matrixCoeff]
    change ‖(fieldVertexOperator create annihilate quarticLocalLeg q (basisState n)) n‖ ≤ _
    simp only [quarticVertexOperator_eq_comp, LinearMap.comp_apply]
    rw [annihilate_basisState_of_zero h1]
    simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply, norm_zero]
    positivity
  · let n1 := removeOccupation (q.annihilationModes 0) n
    have hN1 : particleNumber n1 + 1 = particleNumber n := by
      simpa [n1] using particleNumber_removeOccupation_of_pos h1
    by_cases h2 : n1 (q.annihilationModes 1) = 0
    · rw [Common.matrixCoeff]
      change ‖(fieldVertexOperator create annihilate quarticLocalLeg q (basisState n)) n‖ ≤ _
      simp only [quarticVertexOperator_eq_comp, LinearMap.comp_apply]
      rw [annihilate_basisState_of_pos h1, map_smul]
      change ‖(create (q.creationModes 0)
        (create (q.creationModes 1) ((Real.sqrt (n (q.annihilationModes 0) : ℝ) : ℂ) •
          annihilate (q.annihilationModes 1) (basisState n1)))) n‖ ≤ _
      rw [annihilate_basisState_of_zero h2]
      simp only [smul_zero, map_zero, Finsupp.coe_zero, Pi.zero_apply, norm_zero]
      positivity
    · let n2 := removeOccupation (q.annihilationModes 1) n1
      let n3 := createOccupation (q.creationModes 1) n2
      let n4 := createOccupation (q.creationModes 0) n3
      have hN2 : particleNumber n2 + 1 = particleNumber n1 := by
        simpa [n2] using particleNumber_removeOccupation_of_pos h2
      have hN3 : particleNumber n3 = particleNumber n2 + 1 := by
        simp [n3]
      have ha1N : n (q.annihilationModes 0) ≤ particleNumber n := occupation_le_particleNumber n _
      have ha2N : n1 (q.annihilationModes 1) ≤ particleNumber n1 := occupation_le_particleNumber n1 _
      have hc2N : n2 (q.creationModes 1) ≤ particleNumber n2 := occupation_le_particleNumber n2 _
      have hc1N : n3 (q.creationModes 0) ≤ particleNumber n3 := occupation_le_particleNumber n3 _
      have ha1 : (n (q.annihilationModes 0) : ℝ) ≤ (particleNumber n : ℝ) + 2 := by
        exact_mod_cast (show n (q.annihilationModes 0) ≤ particleNumber n + 2 by omega)
      have ha2 : (n1 (q.annihilationModes 1) : ℝ) ≤ (particleNumber n : ℝ) + 2 := by
        exact_mod_cast (show n1 (q.annihilationModes 1) ≤ particleNumber n + 2 by omega)
      have hc2 : (n2 (q.creationModes 1) : ℝ) + 1 ≤ (particleNumber n : ℝ) + 2 := by
        exact_mod_cast (show n2 (q.creationModes 1) + 1 ≤ particleNumber n + 2 by omega)
      have hc1 : (n3 (q.creationModes 0) : ℝ) + 1 ≤ (particleNumber n : ℝ) + 2 := by
        exact_mod_cast (show n3 (q.creationModes 0) + 1 ≤ particleNumber n + 2 by omega)
      have hR0 : 0 ≤ (particleNumber n : ℝ) + 2 := by positivity
      have hsqrt := sqrt_four_mul_le_sq hR0 ha1 ha2 hc2 hc1
      let r : ℝ :=
        Real.sqrt (n (q.annihilationModes 0) : ℝ) *
          (Real.sqrt (n1 (q.annihilationModes 1) : ℝ) *
            (Real.sqrt (n2 (q.creationModes 1) + 1 : ℝ) *
              Real.sqrt (n3 (q.creationModes 0) + 1 : ℝ)))
      have hr0 : 0 ≤ r := by
        dsimp [r]
        positivity
      have hscalar :
          (Real.sqrt (n (q.annihilationModes 0) : ℝ) : ℂ) *
              ((Real.sqrt (n1 (q.annihilationModes 1) : ℝ) : ℂ) *
                ((Real.sqrt (n2 (q.creationModes 1) + 1 : ℝ) : ℂ) *
                  (Real.sqrt (n3 (q.creationModes 0) + 1 : ℝ) : ℂ))) = (r : ℂ) := by
        norm_cast
        simp [r]
      have haction : fieldVertexOperator create annihilate quarticLocalLeg q (basisState n) =
          (r : ℂ) • basisState n4 := by
        simp only [quarticVertexOperator_eq_comp, LinearMap.comp_apply]
        rw [annihilate_basisState_of_pos h1, map_smul]
        change create (q.creationModes 0)
          (create (q.creationModes 1) ((Real.sqrt (n (q.annihilationModes 0) : ℝ) : ℂ) •
            annihilate (q.annihilationModes 1) (basisState n1))) = _
        rw [annihilate_basisState_of_pos h2]
        simp only [map_smul]
        rw [create_basisState_eq]
        simp only [map_smul]
        rw [create_basisState_eq]
        simp only [smul_smul]
        change ((Real.sqrt (n (q.annihilationModes 0) : ℝ) : ℂ) *
            ((Real.sqrt (n1 (q.annihilationModes 1) : ℝ) : ℂ) *
              ((Real.sqrt (n2 (q.creationModes 1) + 1 : ℝ) : ℂ) *
                (Real.sqrt (n3 (q.creationModes 0) + 1 : ℝ) : ℂ)))) • basisState n4 = _
        rw [hscalar]
      rw [Common.matrixCoeff_eq_ite_of_basisState_smul haction]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
        calc
          r = Real.sqrt (n (q.annihilationModes 0) : ℝ) *
              Real.sqrt (n1 (q.annihilationModes 1) : ℝ) *
              Real.sqrt (n2 (q.creationModes 1) + 1 : ℝ) *
              Real.sqrt (n3 (q.creationModes 0) + 1 : ℝ) := by
                dsimp [r]
                ring
          _ ≤ ((particleNumber n : ℝ) + 2) ^ 2 := hsqrt
      · rw [norm_zero]
        positivity

end
end Bosonic
end SecondQuantization
