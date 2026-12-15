import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.PolynomialOccupationWeightSummable
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.FreeThermalField
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.ConvergenceAwareGibbs
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false
set_option linter.unusedFintypeInType false

/-!
# Free-Gibbs summability of arbitrary fixed-length free thermal products

A finite ordered product of bosonic creation and annihilation operators sends every occupation-basis
state either to zero or to one occupation-basis state multiplied by a product of square-root ladder
factors. During a list of length `L`, no mode occupation can rise by more than `L`.

The sector estimate `‖aᵢ† ψₙ‖ ≤ √(N+1) ‖ψₙ‖` (Robinson, arXiv:1204.0712, p. 4)
bounds each factor by `√(N+L)` independently of the number of modes. The shifted
polynomial Gibbs moments proved in `PolynomialOccupationWeightSummable` then make the diagonal Gibbs
numerator summable for every fixed finite list. This discharges the product-domain part of the
multi-point free-boson Wick/KMS boundary without any finite occupation-basis assumption.
-/

namespace SecondQuantization
namespace Bosonic

open Common

noncomputable section

variable {Mode : Type*}

/-- Apply a word of length at most `K` right to left. The particle number increases by
at most one at each step, so a common square-root bound suffices for both ladder kinds. -/
private theorem FreeThermalField.orderedProduct_basisState_bound_aux
    (fields : List (FreeThermalField Mode)) (n : Occupation Mode) (K : ℕ)
    (hK : fields.length ≤ K) :
    ∃ c : ℂ, ∃ m : Occupation Mode,
      orderedProduct fields (basisState n) = c • basisState m ∧
      particleNumber m ≤ particleNumber n + fields.length ∧
      ‖c‖ ≤ Real.sqrt ((particleNumber n + K : ℕ) : ℝ) ^ fields.length := by
  induction fields with
  | nil => exact ⟨1, n, by simp, by simp, by simp⟩
  | cons field fields ih =>
    rw [List.length_cons] at hK ⊢
    obtain ⟨c, m, haction, hm, hc⟩ := ih (by omega)
    rw [orderedProduct_cons, LinearMap.comp_apply, haction, map_smul]
    have step (x : ℝ) (hx : x ≤ ((particleNumber n + K : ℕ) : ℝ)) :
        ‖c * (Real.sqrt x : ℂ)‖ ≤
          Real.sqrt ((particleNumber n + K : ℕ) : ℝ) ^ (fields.length + 1) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_succ]
      exact mul_le_mul hc (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) (by positivity)
    cases field with
    | creation i =>
      rw [show operator (.creation i) = create i from rfl, create_basisState_eq, smul_smul]
      refine ⟨_, _, rfl, ?_, step _ ?_⟩
      · rw [particleNumber_createOccupation]; omega
      · have := occupation_le_particleNumber m i
        exact_mod_cast (show m i + 1 ≤ particleNumber n + K by omega)
    | annihilation i =>
      rw [show operator (.annihilation i) = annihilate i from rfl]
      by_cases hi : m i = 0
      · rw [annihilate_basisState_of_zero hi]
        exact ⟨0, m, by simp, by omega, by rw [norm_zero]; positivity⟩
      rw [annihilate_basisState_eq, smul_smul]
      refine ⟨_, _, rfl, ?_, step _ ?_⟩
      · have := particleNumber_removeOccupation_of_pos hi
        omega
      · have := occupation_le_particleNumber m i
        exact_mod_cast (show m i ≤ particleNumber n + K by omega)

/-- Every matrix coefficient of a fixed word of length `L` is bounded by
`√(N+L)^L`, where `N` counts particles of the input. The mode type may be infinite. -/
theorem FreeThermalField.norm_matrixCoeff_orderedProduct_le
    (fields : List (FreeThermalField Mode)) (m n : Occupation Mode) :
    ‖Common.matrixCoeff (orderedProduct fields) m n‖ ≤
      Real.sqrt ((particleNumber n + fields.length : ℕ) : ℝ) ^ fields.length := by
  classical
  obtain ⟨c, k, haction, _, hc⟩ :=
    orderedProduct_basisState_bound_aux fields n fields.length le_rfl
  rw [Common.matrixCoeff_eq_ite_of_basisState_smul haction]
  split
  · exact hc
  · rw [norm_zero]
    positivity

variable [Fintype Mode]

/-- Every finite ordered product of free bosonic thermal fields has a summable
grand-canonical Gibbs numerator under positive effective one-mode Boltzmann exponents. -/
theorem FreeThermalField.orderedProduct_mem_grandCanonicalGibbsDomain
    (ε : Mode → ℝ) (β μ : ℝ) (hpos : ∀ i, 0 < β * (ε i - μ))
    (fields : List (FreeThermalField Mode)) :
    FreeThermalField.orderedProduct fields ∈ grandCanonicalGibbsDomain ε β μ := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  change Summable (fun n : Occupation Mode =>
    Common.matrixCoeff ((imaginaryTimeEvolveFree ξ (-β)).comp
      (FreeThermalField.orderedProduct fields)) n n)
  have hmajorant := summable_shiftedParticleNumberPow_boltzmannWeight
    ξ β hpos fields.length fields.length
  apply hmajorant.of_norm_bounded
  intro n
  rw [show imaginaryTimeEvolveFree ξ (-β) =
      Common.diagonalEvolution (freeEigenvalue ξ) (-β) by rfl,
    ← Module.End.mul_eq_comp, Common.matrixCoeff_diagonalEvolution_comp, norm_mul, Complex.norm_exp]
  change boltzmannWeight ξ β n *
      ‖Common.matrixCoeff (FreeThermalField.orderedProduct fields) n n‖ ≤ _
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right
    ((FreeThermalField.norm_matrixCoeff_orderedProduct_le fields n n).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)) (Real.exp_nonneg _)
  apply Real.sqrt_le_self_iff.mpr
  rcases Nat.eq_zero_or_pos (particleNumber n + fields.length) with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast Nat.succ_le_of_lt h)

end
end Bosonic
end SecondQuantization
