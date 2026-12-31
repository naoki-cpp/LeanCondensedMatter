import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.GrandCanonicalFreeGreenFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.ThermalContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.OperatorInsertion
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialIntegral
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

set_option linter.style.header false

/-!
# Free fermion particle-hole bubble

The fixed-order covariance of two number-conserving bilinears has a Fermi-Dirac
transition sum at all times. At strictly ordered times it is a signed two-Green
product; the opposite chemical-potential phases cancel.
-/

namespace SecondQuantization.Fermionic

open AlgebraicFock (occupationDgamma)

open QuantumTheory

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The elementary fermionic four-point cumulant vanishes for arbitrary ordered
ladder labels, including coincident times. -/
theorem grandCanonicalFourPointCumulant_eq_zero (ε : Mode → ℝ) (β μ : ℝ)
    (a b c d : ℝ × Common.LadderLabel Mode) :
    let w := Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - μ)) β
    let T := evolvedLadderOperator ε
    w (T a * (T b * (T c * T d))) - w (T a * T b) * w (T c * T d) +
      w (T a * T c) * w (T b * T d) - w (T a * T d) * w (T b * T c) = 0 := by
  intro w T
  let ξ := fun i => ε i - μ
  have h := Common.finiteGibbsExpectation_firstPair (m := 2) (fermionEnergy ξ) β
    (Common.LadderLabel.energyShift ξ a.2) (Common.Statistics.fermion.zetaInt : ℂ)
    (T a) (fun j => T (![b,c,d] j)) (fun j => evolvedLadderBracketCoeff ε a (![b,c,d] j))
    (heisenbergEvolve_evolvedLadderOperator ε ξ β a)
    (fun j => qCommutator_evolvedLadderOperator ε a (![b,c,d] j))
    (by norm_num [Common.Statistics.zetaInt_fermion])
    (by simpa [Common.Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero (Common.LadderLabel.energyShift ξ a.2 * β))
  rw [show w (T a * (T b * (T c * T d))) =
    w (T a * T b) * w (T c * T d) - w (T a * T c) * w (T b * T d) +
      w (T a * T d) * w (T b * T c) by
        simpa [Fin.sum_univ_succ, List.ofFn_succ, Fin.succAbove, Common.Statistics.zetaInt_fermion,
          sub_eq_add_neg, add_assoc, w, ξ] using h]
  ring

/-- The connected ordered product is the two oriented contractions joining the
bilinears. The operators stay in the displayed order for every pair of times. -/
private theorem connected_four_ladders_eq_mixed_contractions
    (ε : Mode → ℝ) (β μ : ℝ) (i j k l : Mode) (τ τ' : ℝ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
        ((evolvedLadderOperator ε ⟨τ, .creation i⟩ *
          evolvedLadderOperator ε ⟨τ, .annihilation j⟩) *
          (evolvedLadderOperator ε ⟨τ', .creation k⟩ *
            evolvedLadderOperator ε ⟨τ', .annihilation l⟩)) -
      Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
        (evolvedLadderOperator ε ⟨τ, .creation i⟩ *
          evolvedLadderOperator ε ⟨τ, .annihilation j⟩) *
      Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
        (evolvedLadderOperator ε ⟨τ', .creation k⟩ *
          evolvedLadderOperator ε ⟨τ', .annihilation l⟩) =
      grandCanonicalContraction ε β μ ⟨τ, .creation i⟩ ⟨τ', .annihilation l⟩ *
        grandCanonicalContraction ε β μ ⟨τ, .annihilation j⟩ ⟨τ', .creation k⟩ := by
  have h := grandCanonicalFourPointCumulant_eq_zero ε β μ ⟨τ, .creation i⟩
    ⟨τ, .annihilation j⟩ ⟨τ', .creation k⟩ ⟨τ', .annihilation l⟩
  have hcc : Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
      (evolvedLadderOperator ε ⟨τ, .creation i⟩ * evolvedLadderOperator ε ⟨τ', .creation k⟩) = 0 := by
    change grandCanonicalContraction ε β μ ⟨τ, .creation i⟩ ⟨τ', .creation k⟩ = 0
    simp [grandCanonicalContraction_eq_freeThermalPairValue, Common.freeThermalPairValue]
  rw [mul_assoc (evolvedLadderOperator ε ⟨τ, .creation i⟩)
    (evolvedLadderOperator ε ⟨τ, .annihilation j⟩) (_ * _)]
  apply sub_eq_zero.mp
  simpa only [hcc, zero_mul, add_zero] using! h

/-- Finite free-fermion connected Euclidean bubble for two arbitrary number-conserving
one-body observables at strictly ordered imaginary times. With the sign
convention `G = -⟨T c c†⟩`, the connected expectation is the negative of
the ordered two-Green contraction (the entrywise trace expansion).
Compare the gauge-invariant quasi-free determinant at k = 2 (Dierckx, Fannes
and Pogorzelska, arXiv:0709.1061, §4) after CAR reordering, and the bubble in
Chen and Zhang, Phys. Rev. Lett. 114, 126602 (2015), Supplemental Eqs. (S5)–(S6).
No interacting Wick factorization, equal-time identity, or frequency summation
is asserted. -/
theorem connectedCorrelation_bilinearObservableInsertion_eq_green_product_of_gt
    (ε : Mode → ℝ) (β μ : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    {τ τ' : ℝ} (h : τ' < τ) :
    connectedCorrelation
        (Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β)
        (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε τ' (occupationDgamma rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          (-(grandCanonicalFreeGreenFunction ε β μ j k τ τ' *
            grandCanonicalFreeGreenFunction ε β μ l i τ' τ)) := by
  rw [connectedCorrelation_occupationDgamma_eq_four_ladders]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [connected_four_ladders_eq_mixed_contractions]
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
      fermionEnergy (fun x => ε x - μ) := funext (Common.grandCanonicalEnergy_eq_shifted ε μ)
  have hg1 : grandCanonicalFreeGreenFunction ε β μ j k τ τ' =
      -grandCanonicalContraction ε β μ ⟨τ, .annihilation j⟩ ⟨τ', .creation k⟩ := by
    rw [grandCanonicalFreeGreenFunction, symmetricTimeOrderedInsertions,
      Common.symmetricTimeOrderedProduct_of_gt _ _ _ h, hE]
    rfl
  have hg2 : grandCanonicalFreeGreenFunction ε β μ l i τ' τ =
      grandCanonicalContraction ε β μ ⟨τ, .creation i⟩ ⟨τ', .annihilation l⟩ := by
    rw [grandCanonicalFreeGreenFunction, symmetricTimeOrderedInsertions,
      Common.symmetricTimeOrderedProduct_of_lt _ _ _ h, hE]
    simp only [map_smul, smul_eq_mul, neg_one_mul, neg_neg]
    rfl
  rw [hg1, hg2]
  ring

/-- The fixed-order connected covariance of two bilinears is a sum over occupied
initial and empty final modes. This uses the grand-canonical Wick determinant
(Schönhammer, arXiv:1707.05111, Eq. (24)) with one CAR reordering and the
bilinear evolution phase of Eq. (32). No time ordering is performed: at `τ = 0`
this is the actual operator product, not a product of midpoint Green functions. -/
theorem connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum
    (ε : Mode → ℝ) (β μ : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) (τ : ℝ) :
    connectedCorrelation
        (Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β)
        (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε 0 (occupationDgamma rightKernel)) =
      ∑ i : Mode, ∑ j : Mode, (leftKernel i j * rightKernel j i) *
        (((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
          (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
          Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ))) := by
  rw [connectedCorrelation_occupationDgamma_eq_four_ladders]
  simp only [connected_four_ladders_eq_mixed_contractions,
    grandCanonicalContraction_eq_freeThermalPairValue,
    Common.freeThermalPairValue, Common.LadderLabel.energyShift, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, Common.Statistics.zetaInt_fermion,
    Int.cast_neg, Int.cast_one, neg_one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp : Complex.exp (((τ * ε i : ℝ) : ℂ)) * Complex.exp (((τ * -ε j : ℝ) : ℂ)) =
      Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [mul_ite_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Fintype.sum_ite_eq]
  simp only [ite_zero_mul, mul_ite_zero, Fintype.sum_ite_eq, ← hp]
  ring

/-- A single free level at `ε = μ = 0) is a regression for two different meanings
of connectedness. The signed truncated four-point moment vanishes, but the two
unit-kernel number bilinears have connected expectation `1/4`: the diagonal
Fermi factor is `f(1-f)`, not zero. For `0 < τ` the displayed order is the
strict imaginary-time order. At `τ = 0` it is the fixed operator product, not
a product of midpoint Green functions. This is a free Gibbs state, not an
average over random impurities. -/
theorem oneMode_fourPointCumulant_zero_and_bilinearCovariance_eq_quarter (β τ : ℝ) :
    let ε : Fin 1 → ℝ := fun _ => 0
    let w := Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - 0)) β
    let a := evolvedLadderOperator ε ⟨τ, .creation 0⟩
    let b := evolvedLadderOperator ε ⟨τ, .annihilation 0⟩
    let c := evolvedLadderOperator ε ⟨0, .creation 0⟩
    let d := evolvedLadderOperator ε ⟨0, .annihilation 0⟩
    (w ((a * b) * (c * d)) - w (a * b) * w (c * d) + w (a * c) * w (b * d) -
        w (a * d) * w (b * c) = 0) ∧
      connectedCorrelation w (imaginaryTimeEvolve ε τ (occupationDgamma (fun _ _ => 1)))
        (imaginaryTimeEvolve ε 0 (occupationDgamma (fun _ _ => 1))) = (1 : ℂ) / 4 := by
  intro ε w a b c d
  constructor
  · rw [mul_assoc a b (c * d)]
    exact grandCanonicalFourPointCumulant_eq_zero ε β 0 ⟨τ, .creation 0⟩
      ⟨τ, .annihilation 0⟩ ⟨0, .creation 0⟩ ⟨0, .annihilation 0⟩
  · rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum]
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    have _hden := (Common.thermalOccupation_den_ne_zero_iff .fermion β (ε 0 - 0)).mpr (by simp)
    norm_num [ε, Common.thermalOccupation, Common.Statistics.zetaInt_fermion]

omit [LinearOrder Mode] [Fintype Mode] in
private theorem fermiDirac_pair_matsubara_numerator (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) :
    ((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
      (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
        (Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) - 1) =
      ((Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ) -
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ)) := by
  let f (k : Mode) : ℂ := Common.thermalOccupation .fermion (fun l => ε l - μ) β k
  let q (k : Mode) := Complex.exp ((β * (ε k - μ) : ℝ) : ℂ)
  have hcomp (k : Mode) : q k * f k = 1 - f k := by
    simpa only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one, neg_one_mul,
      ← sub_eq_add_neg] using
      Common.exp_mul_thermalOccupation .fermion (fun l => ε l - μ) β k (by simp)
  have he : Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) * q j = q i := by
    unfold q
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change f i * (1 - f j) * _ = f j - f i
  calc
    _ = (q i * f i) * f j - f i * (1 - f j) := by rw [← he, ← hcomp j]; ring
    _ = _ := by rw [hcomp i]; ring

/-- The equal-energy part of the connected free-fermion bubble. Wick subtraction leaves
the particle-hole weight `fᵢ (1 - fⱼ)`, not the covariance of a normalized one-particle
Gibbs table. The sum includes off-diagonal entries inside degenerate energy blocks. -/
noncomputable def freeBilinearZeroModeCovariance
    (ε : Mode → ℝ) (β μ : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) : ℂ :=
  let f (i : Mode) : ℂ := Common.thermalOccupation .fermion (fun k => ε k - μ) β i
  ∑ i, ∑ j, if ε i = ε j then
    (leftKernel i j * rightKernel j i) * (f i * (1 - f j)) else 0

omit [LinearOrder Mode] in
private theorem intervalIntegrable_fermiDirac_sum
    (ε : Mode → ℝ) (β μ ν : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    IntervalIntegrable (fun τ : ℝ => ∑ i : Mode, ∑ j : Mode,
      (leftKernel i j * rightKernel j i) *
        (((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
          (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
          Complex.exp ((((ε i - ε j : ℝ) : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))))
      MeasureTheory.volume 0 β := by
  apply Continuous.intervalIntegrable
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop

omit [LinearOrder Mode] in
/-- Scalar Fourier evaluation of the free transition sum, kept separate from
Fock operators so elaboration need not unfold the Gibbs functional. -/
private theorem integral_fermiDirac_sum_eq_response_add_zeroMode
    (ε : Mode → ℝ) (β μ ν : ℝ)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode,
      (leftKernel i j * rightKernel j i) *
        (((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
          (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
          Complex.exp ((((ε i - ε j : ℝ) : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ)))) =
      QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse
        { energy := ε
          probability := Common.thermalOccupation .fermion (fun k => ε k - μ) β
          matrixA := leftKernel
          matrixB := rightKernel } (Complex.I * (ν : ℂ)) +
        (if ν = 0 then (β : ℂ) else 0) * freeBilinearZeroModeCovariance ε β μ leftKernel rightKernel := by
  classical
  let f (i : Mode) : ℂ := (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ)
  let w (i j : Mode) := (leftKernel i j * rightKernel j i) * (f i * (1 - f j))
  let d (i j : Mode) := ε i - ε j
  let g (i j : Mode) (τ : ℝ) :=
    w i j * Complex.exp (((d i j : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))
  have hg (i j : Mode) : Continuous (g i j) := by unfold g; fun_prop
  have _hint := (continuous_finsetSum Finset.univ fun i _ =>
    continuous_finsetSum Finset.univ fun j _ => hg i j).intervalIntegrable 0 β (μ := MeasureTheory.volume)
  have _hraw := intervalIntegrable_fermiDirac_sum ε β μ ν leftKernel rightKernel
  refine Eq.trans (b := ∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode, g i j τ) ?_ ?_
  · apply intervalIntegral.integral_congr
    intro τ _
    simp only [g, w, f, d, mul_assoc]
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => hg i j).intervalIntegrable _ _),
    QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse,
    Fintype.sum_prod_type, freeBilinearZeroModeCovariance, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hg i j).intervalIntegrable _ _),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hw : w i j * (Complex.exp ((d i j : ℂ) * (β : ℂ)) - 1) =
      ((Common.thermalOccupation .fermion (fun k => ε k - μ) β j -
        Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℝ) : ℂ) *
          leftKernel i j * rightKernel j i := by
    have hbal : f i * (1 - f j) *
        (Complex.exp ((d i j : ℂ) * (β : ℂ)) - 1) = f j - f i :=
      fermiDirac_pair_matsubara_numerator ε β μ i j
    rw [show ((Common.thermalOccupation .fermion (fun k => ε k - μ) β j -
        Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℝ) : ℂ) = f j - f i by
      simp only [f, Complex.ofReal_sub], ← hbal]
    unfold w
    ring
  dsimp only [g]
  rw [integral_const_mul_periodic_complex_exp_mode β ν _ _ _ hphase hw]
  simp [d, sub_eq_zero, w, f, QuantumTheory.LinearResponse.FiniteLehmannTable.transitionNumerator]

/-- The finite-mode particle-hole correlation is integrable with any real
Fourier frequency, including the static mode and degenerate transitions. -/
theorem intervalIntegrable_exp_mul_connectedCorrelation
    (ε : Mode → ℝ) (β μ ν : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ) :
    IntervalIntegrable (fun τ => Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β)
        (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε 0 (occupationDgamma rightKernel)))
      MeasureTheory.volume 0 β := by
  simp_rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum
    ε β μ leftKernel rightKernel]
  apply Continuous.intervalIntegrable
  apply Continuous.mul (by fun_prop)
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => by fun_prop

/-- Every periodic bosonic Fourier mode of the connected free-fermion bubble gives the
complex-energy Lehmann response plus `β C` only at zero frequency. The static term is
the free bilinear specialization of Watzenböck et al., arXiv:2112.02903, Eqs. (30)–(31).
The physical Matsubara interval has `β > 0`; the fixed-order finite-mode identity
holds for the oriented integral for all real `β`. It is not a retarded boundary limit. -/
theorem integral_connectedCorrelation_bilinearObservableInsertion_eq_response_add_zeroMode
    (ε : Mode → ℝ) (β μ ν : ℝ)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β)
        (imaginaryTimeEvolve ε τ (occupationDgamma leftKernel))
        (imaginaryTimeEvolve ε 0 (occupationDgamma rightKernel))) =
      QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse
        { energy := ε
          probability := Common.thermalOccupation .fermion (fun k => ε k - μ) β
          matrixA := leftKernel
          matrixB := rightKernel } (Complex.I * (ν : ℂ)) +
        (if ν = 0 then (β : ℂ) else 0) * freeBilinearZeroModeCovariance ε β μ leftKernel rightKernel := by
  have _hint := intervalIntegrable_exp_mul_connectedCorrelation ε β μ ν leftKernel rightKernel
  have _hraw := intervalIntegrable_fermiDirac_sum ε β μ ν leftKernel rightKernel
  refine Eq.trans ?_ (integral_fermiDirac_sum_eq_response_add_zeroMode
    ε β μ ν hphase leftKernel rightKernel)
  apply intervalIntegral.integral_congr
  intro τ _
  dsimp only
  rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum
    ε β μ leftKernel rightKernel τ]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [add_mul, Complex.exp_add]
  ring

end SecondQuantization.Fermionic
