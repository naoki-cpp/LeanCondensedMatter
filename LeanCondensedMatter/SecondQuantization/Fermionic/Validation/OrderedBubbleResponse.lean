import LeanCondensedMatter.SecondQuantization.Common.ImaginaryTime.LadderProduct
import LeanCondensedMatter.SecondQuantization.Fermionic.Diagrammatics.BilinearObservable
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ParticleHoleBubble
import LeanCondensedMatter.Transport.FiniteConductivityTable
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Ordered two-level bubble and conductivity

For energies `(0,1)` at chemical potential zero and inverse temperature `log 2`, the two
Fermi weights are `1/2` and `1/3`. The off-diagonal Pauli observables `X,Y` give opposite
equal-time free connected coefficients. This tests the stable order of **composite**
insertions, not the elementary Grassmann cumulant in Salmhofer, §2.3, Eqs. (10)–(11).
The Wick evaluation uses the grand-canonical determinant of Schönhammer, Eq. (24).

The same spectral inputs have a nonzero fixed-rate conductivity difference under vertex
exchange, even when a supplied common contact cancels from that difference. The contact
is independent of the equal-energy thermal term (Watzenböck et al., Eqs. (30)–(32)).
No Peierls realization of these vertices/contact or DC limit is asserted.
-/

namespace SecondQuantization.Fermionic.Validation.OrderedBubbleResponse

open QuantumTheory.LinearResponse QuantumTheory.Transport

noncomputable section

/-- Two levels separated by one energy unit. -/
def energy (i : Fin 2) : ℝ :=
  if i = 0 then 0 else 1

/-- Off-diagonal real Pauli vertex, in the ordered energy basis. -/
def x (i j : Fin 2) : ℂ :=
  if i = j then 0 else 1

/-- Off-diagonal imaginary Pauli vertex, with upper-right entry `-i`. -/
def y (i j : Fin 2) : ℂ :=
  if i = j then 0 else if i = 0 then -Complex.I else Complex.I

private theorem occupation_eq (i : Fin 2) :
    Common.thermalOccupation .fermion energy (Real.log 2) i =
      if i = 0 then 1 / 2 else 1 / 3 := by
  have hd := (Common.thermalOccupation_den_ne_zero_iff .fermion (Real.log 2) (energy i)).mpr (by simp)
  unfold Common.thermalOccupation
  apply inv_eq_of_mul_eq_one_right
  fin_cases i <;>
    norm_num [energy, Common.Statistics.zetaInt_fermion,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]

/-- The signed elementary fourth cumulant vanishes for each of the elementary
strings contributing to these off-diagonal bilinears. The particle–hole cross contraction
can still contribute to the covariance of the two bilinears. -/
theorem elementaryFourPointCumulant_eq_zero
    (i j k l : Fin 2) :
    let ξ := fun k => energy k - 0
    let w := Common.finiteGibbsExpectation (fermionEnergy ξ) (Real.log 2)
    let a : ℝ × Common.LadderLabel (Fin 2) := ⟨0, .creation i⟩
    let b : ℝ × Common.LadderLabel (Fin 2) := ⟨0, .annihilation j⟩
    let c : ℝ × Common.LadderLabel (Fin 2) := ⟨0, .creation k⟩
    let d : ℝ × Common.LadderLabel (Fin 2) := ⟨0, .annihilation l⟩
    let T := evolvedLadderOperator energy
    w (T a * (T b * (T c * T d))) - w (T a * T b) * w (T c * T d) +
      w (T a * T c) * w (T b * T d) - w (T a * T d) * w (T b * T c) = 0 := by
  intro ξ w a b c d T
  have hcomm := qCommutator_evolvedLadderOperator energy a
  have he := Common.finiteGibbsExpectation_four_point (fermionEnergy ξ) (Real.log 2)
    (Common.LadderLabel.energyShift ξ a.2) (Common.Statistics.fermion.zetaInt : ℂ)
    _ _ _ (T a) (T b) (T c) (T d) (heisenbergEvolve_evolvedLadderOperator energy ξ (Real.log 2) a)
    (hcomm b) (hcomm c) (hcomm d) (by norm_num)
    (by simpa [Common.Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero (Common.LadderLabel.energyShift ξ a.2 * Real.log 2))
  simp only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, neg_one_mul] at he
  rw [show w (T a * (T b * (T c * T d))) =
    w (T a * T b) * w (T c * T d) - w (T a * T c) * w (T b * T d) +
      w (T a * T d) * w (T b * T c) by simpa only [sub_eq_add_neg, neg_mul] using he]
  ring

/-- The zero-coupling connected diagram coefficient records the displayed order at
coincident times. Neither ordering has an equal-energy particle–hole zero mode. -/
theorem constantCoeff_groupedSource_swap_and_zeroMode {r : ℕ}
    (g : Common.NumberConservingVertexLabel (Fin 2) r → ℂ) :
    let C := fun (A B : Fin 2 → Fin 2 → ℂ) =>
      PowerSeries.constantCoeff (weightedGroupedSourceCumulantSeries (E := 2)
        (fun k => energy k - 0) (Real.log 2) g pairedObservableExternalLabels
        (Common.pairedExternalTimes 0 0) observablePairPartition
        (fun p => A p.1.1 p.1.2 * B p.2.1 p.2.2))
    C x y = Complex.I / 6 ∧ C y x = -Complex.I / 6 ∧
      freeBilinearZeroModeCovariance energy (Real.log 2) 0 x y = 0 ∧
      freeBilinearZeroModeCovariance energy (Real.log 2) 0 y x = 0 := by
  have hβ : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  dsimp only
  constructor
  · rw [constantCoeff_weightedGroupedSourceCumulantSeries_pair_eq_gibbs energy (Real.log 2)
      0 0 0 hβ, ite_eq_right (lt_irrefl (0 : ℝ))]
    change connectedCorrelation _ _ _ = _
    rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum]
    simp only [sub_zero, occupation_eq]
    apply Complex.ext <;>
      norm_num [Fin.sum_univ_two, x, y, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  constructor
  · rw [constantCoeff_weightedGroupedSourceCumulantSeries_pair_eq_gibbs energy (Real.log 2)
      0 0 0 hβ, ite_eq_right (lt_irrefl (0 : ℝ))]
    change connectedCorrelation _ _ _ = _
    rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum]
    simp only [sub_zero, occupation_eq]
    apply Complex.ext <;>
      norm_num [Fin.sum_univ_two, x, y, Complex.div_re, Complex.div_im,
        Complex.normSq_apply]
  constructor <;> norm_num [freeBilinearZeroModeCovariance, Fin.sum_univ_two, energy, x, y]

/-- The two-level Lehmann inputs use the same Fermi weights and vertex order as the bubble. -/
def table (A B : Fin 2 → Fin 2 → ℂ) : FiniteLehmannTable (Fin 2) where
  energy := energy
  probability := Common.thermalOccupation .fermion energy (Real.log 2)
  matrixA := A
  matrixB := B

/-- At zero driving frequency but strictly positive unit switching, a fixed scalar
contact contributes the same term in each order, while the regular response changes sign. -/
theorem unitRate_conductivity_swap (contact : ℂ) :
    let vol : PositiveVolume := ⟨1, by norm_num⟩
    let σ := fun (A B : Fin 2 → Fin 2 → ℂ) =>
      finiteConductivityTableValue vol 1 0 1 (Or.inr one_ne_zero) ⟨table A B, contact⟩
    σ x y = -contact + 1 / 6 ∧ σ y x = -contact - 1 / 6 ∧ σ x y - σ y x = 1 / 3 := by
  have _hm : -1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have _hp : 1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hxy : finiteLehmannTableResponse 1 0 1 (table x y) = -(1 : ℂ) / 6 := by
    rw [finiteLehmannTableResponse_eq_complexEnergyResponse 1 0 1 _ one_ne_zero,
      finiteLehmannTableComplexEnergyResponse, Fintype.sum_prod_type]
    simp only [table, FiniteLehmannTable.transitionNumerator, occupation_eq]
    apply Complex.ext <;> norm_num [Fin.sum_univ_two, energy, x, y,
      Complex.simplePoleFinitePart_eq_div _ _ _hm, Complex.simplePoleFinitePart_eq_div _ _ _hp,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
  have hyx : finiteLehmannTableResponse 1 0 1 (table y x) = (1 : ℂ) / 6 := by
    rw [finiteLehmannTableResponse_eq_complexEnergyResponse 1 0 1 _ one_ne_zero,
      finiteLehmannTableComplexEnergyResponse, Fintype.sum_prod_type]
    simp only [table, FiniteLehmannTable.transitionNumerator, occupation_eq]
    apply Complex.ext <;> norm_num [Fin.sum_univ_two, energy, x, y,
      Complex.simplePoleFinitePart_eq_div _ _ _hm, Complex.simplePoleFinitePart_eq_div _ _ _hp,
      Complex.div_re, Complex.div_im, Complex.normSq_apply]
  intro vol σ
  have hnorm : finiteVolumeConductivityNormalization vol 0 1 (Or.inr one_ne_zero) = -1 := by
    simpa [adiabaticElectricFieldFactor, vol] using
      finiteVolumeConductivityNormalization_cancel_factor vol 0 1 (Or.inr one_ne_zero) (-1)
  norm_num [σ, finiteConductivityTableValue, hxy, hyx, finiteVolumeConductivityFromVectorPotential,
    hnorm]
  constructor

end
end SecondQuantization.Fermionic.Validation.OrderedBubbleResponse
