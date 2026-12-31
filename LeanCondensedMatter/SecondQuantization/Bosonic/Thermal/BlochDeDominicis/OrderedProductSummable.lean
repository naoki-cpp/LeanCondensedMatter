import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.OccupationMoments
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.LadderProducts
import LeanCondensedMatter.SecondQuantization.Bosonic.Thermal.GrandCanonicalGibbs
import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.DiagonalEvolution

set_option linter.style.header false

/-!
# Free-Gibbs summability of arbitrary fixed-length free thermal products

A finite ordered product of bosonic creation and annihilation operators sends every occupation-basis
state either to zero or to one occupation-basis state multiplied by a product of square-root ladder
factors. During a list of length `L`, no mode occupation can rise by more than `L`.

The sector estimate `‖aᵢ† ψₙ‖ ≤ √(N+1) ‖ψₙ‖` (Robinson, arXiv:1204.0712, p. 4)
bounds each factor by `√(N+L)` independently of the number of modes. The shifted
polynomial Gibbs moments proved in `OccupationMoments` then make the diagonal Gibbs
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
private theorem orderedProduct_basisState_bound_aux
    (fields : List (Common.LadderLabel Mode)) (n : Occupation Mode) (K : ℕ)
    (hK : fields.length ≤ K) :
    ∃ c : ℂ, ∃ m : Occupation Mode,
      Common.ladderProduct create annihilate fields (basisState n) = c • basisState m ∧
      particleNumber m ≤ particleNumber n + fields.length ∧
      ‖c‖ ≤ Real.sqrt ((particleNumber n + K : ℕ) : ℝ) ^ fields.length := by
  have _hbound : (0 : ℝ) ≤ (particleNumber n : ℝ) + (K : ℝ) := by positivity
  induction fields with
  | nil => exact ⟨1, n, by simp, by simp, by simp⟩
  | cons field fields ih =>
    rw [List.length_cons] at hK ⊢
    obtain ⟨c, m, haction, hm, hc⟩ := ih (by omega)
    rw [orderedProduct_cons, LinearMap.comp_apply, haction, map_smul]
    have step (x : ℝ) (_hx₀ : 0 ≤ x) (hx : x ≤ ((particleNumber n + K : ℕ) : ℝ)) :
        ‖c * (Real.sqrt x : ℂ)‖ ≤
          Real.sqrt ((particleNumber n + K : ℕ) : ℝ) ^ (fields.length + 1) := by
      rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), pow_succ]
      exact mul_le_mul hc (Real.sqrt_le_sqrt hx) (Real.sqrt_nonneg _) (by positivity)
    cases field with
    | creation i =>
      rw [show (LadderLabel.creation i).ladderOperator create annihilate = create i from rfl, create_basisState_eq, smul_smul]
      refine ⟨_, _, rfl, ?_, step _ (by positivity) ?_⟩
      · rw [particleNumber_createOccupation]; omega
      · have := occupation_le_particleNumber m i
        exact_mod_cast (show m i + 1 ≤ particleNumber n + K by omega)
    | annihilation i =>
      rw [show (LadderLabel.annihilation i).ladderOperator create annihilate = annihilate i from rfl]
      by_cases hi : m i = 0
      · rw [annihilate_basisState_of_zero hi]
        exact ⟨0, m, by simp, by omega, by rw [norm_zero]; positivity⟩
      rw [annihilate_basisState_eq, smul_smul]
      refine ⟨_, _, rfl, ?_, step _ (by positivity) ?_⟩
      · have := particleNumber_removeOccupation_of_pos hi
        omega
      · have := occupation_le_particleNumber m i
        exact_mod_cast (show m i ≤ particleNumber n + K by omega)

/-- Every matrix coefficient of a fixed word of length `L` is bounded by
`√(N+L)^L`, where `N` counts particles of the input. The mode type may be infinite. -/
theorem norm_matrixCoeff_orderedProduct_le
    (fields : List (Common.LadderLabel Mode)) (m n : Occupation Mode) :
    ‖Common.matrixCoeff (Common.ladderProduct create annihilate fields) m n‖ ≤
      Real.sqrt ((particleNumber n + fields.length : ℕ) : ℝ) ^ fields.length := by
  classical
  obtain ⟨c, k, haction, _, hc⟩ :=
    orderedProduct_basisState_bound_aux fields n fields.length le_rfl
  rw [Common.matrixCoeff_eq_ite_of_basisState_smul haction]
  split
  · exact hc
  · rw [norm_zero]
    positivity

/-- Every finite ordered product of free bosonic thermal operators has a summable
grand-canonical Gibbs numerator whenever the free partition function converges. -/
theorem orderedProduct_mem_grandCanonicalGibbsDomain
    (ε : Mode → ℝ) (β μ : ℝ)
    (hs : QuantumTheory.EigenbasisGibbsSummable (freeEigenvalue (fun i => ε i - μ)) β)
    (fields : List (Common.LadderLabel Mode)) :
    Common.ladderProduct create annihilate fields ∈ grandCanonicalGibbsDomain ε β μ := by
  let ξ : Mode → ℝ := fun i => ε i - μ
  change Summable (fun n : Occupation Mode =>
    Common.matrixCoeff ((Common.diagonalEvolution (freeEigenvalue ξ) (-β)).comp
      (Common.ladderProduct create annihilate fields)) n n)
  have hmajorant := summable_shiftedParticleNumberPow_boltzmannWeight
    ξ β hs fields.length fields.length
  apply hmajorant.of_norm_bounded
  intro n
  rw [← Module.End.mul_eq_comp, Common.matrixCoeff_diagonalEvolution_comp, norm_mul, Complex.norm_exp]
  change boltzmannWeight ξ β n *
      ‖Common.matrixCoeff (Common.ladderProduct create annihilate fields) n n‖ ≤ _
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right
    ((norm_matrixCoeff_orderedProduct_le fields n n).trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ _)) (Real.exp_nonneg _)
  apply Real.sqrt_le_self_iff.mpr
  rcases Nat.eq_zero_or_pos (particleNumber n + fields.length) with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast Nat.succ_le_of_lt h)

end
end Bosonic
end SecondQuantization
