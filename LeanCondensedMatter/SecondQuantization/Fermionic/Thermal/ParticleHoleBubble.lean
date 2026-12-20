import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.GrandCanonicalFreeGreenFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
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

/-- The connected ordered product is the two oriented contractions joining the
bilinears. The operators stay in the displayed order for every pair of times. -/
private theorem connected_four_fields_eq_mixed_contractions
    (ε : Mode → ℝ) (β μ : ℝ) (i j k l : Mode) (τ τ' : ℝ) :
    Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
        ((externalFieldOperator ε τ (.creation i) *
          externalFieldOperator ε τ (.annihilation j)) *
          (externalFieldOperator ε τ' (.creation k) *
            externalFieldOperator ε τ' (.annihilation l))) -
      Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
        (externalFieldOperator ε τ (.creation i) *
          externalFieldOperator ε τ (.annihilation j)) *
      Common.finiteGibbsExpectation (fermionEnergy (fun x => ε x - μ)) β
        (externalFieldOperator ε τ' (.creation k) *
          externalFieldOperator ε τ' (.annihilation l)) =
      grandCanonicalTimedFieldPairContraction ε β μ ⟨τ, .creation i⟩ ⟨τ', .annihilation l⟩ *
        grandCanonicalTimedFieldPairContraction ε β μ ⟨τ, .annihilation j⟩ ⟨τ', .creation k⟩ := by
  let ξ : Mode → ℝ := fun x => ε x - μ
  let E := fermionEnergy ξ
  let w := Common.finiteGibbsExpectation E β
  let a : Common.TimedField Mode := ⟨τ, .creation i⟩
  let b : Common.TimedField Mode := ⟨τ, .annihilation j⟩
  let c : Common.TimedField Mode := ⟨τ', .creation k⟩
  let d : Common.TimedField Mode := ⟨τ', .annihilation l⟩
  let op := timedFieldOperator ε
  have hcomm := qCommutator_timedFieldOperator ε a
  have hw := Common.finiteGibbsExpectation_four_point E β
    (Common.FieldLabel.energyShift ξ a.label) (Common.Statistics.fermion.zetaInt : ℂ)
    _ _ _ (op a) (op b) (op c) (op d) (heisenbergEvolve_timedFieldOperator ε ξ β a)
    (hcomm b) (hcomm c) (hcomm d) (by norm_num)
    (by simpa [Common.Statistics.zetaInt_fermion] using
      Complex.one_add_exp_ofReal_ne_zero (Common.FieldLabel.energyShift ξ a.label * β))
  simp only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one] at hw
  have hcc : w (op a * op c) = 0 := by
    change grandCanonicalTimedFieldPairContraction ε β μ a c = 0
    simp [grandCanonicalTimedFieldPairContraction_eq_freeThermalPairValue,
      a, c, Common.freeThermalPairValue]
  change w ((op a * op b) * (op c * op d)) -
    w (op a * op b) * w (op c * op d) = _
  rw [mul_assoc (op a) (op b) (op c * op d)]
  change w (op a * (op b * (op c * op d))) - _ = _
  rw [show w (op a * (op b * (op c * op d))) =
      w (op a * op b) * w (op c * op d) +
        (-1 : ℂ) * w (op a * op c) * w (op b * op d) +
        w (op a * op d) * w (op b * op c) from hw,
    hcc]
  change _ = w (op a * op d) * w (op b * op c)
  ring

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
  rw [connectedCorrelation_occupationDgamma_eq_four_fields]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [connected_four_fields_eq_mixed_contractions]
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ =
      fermionEnergy (fun x => ε x - μ) := funext (Common.grandCanonicalEnergy_eq_shifted ε μ)
  have hg1 : grandCanonicalFreeGreenFunction ε β μ j k τ τ' =
      -grandCanonicalTimedFieldPairContraction ε β μ ⟨τ, .annihilation j⟩ ⟨τ', .creation k⟩ := by
    rw [grandCanonicalFreeGreenFunction, symmetricTimeOrderedExternalFields,
      Common.symmetricTimeOrderedProduct_of_gt _ _ _ h, hE]
    rfl
  have hg2 : grandCanonicalFreeGreenFunction ε β μ l i τ' τ =
      grandCanonicalTimedFieldPairContraction ε β μ ⟨τ, .creation i⟩ ⟨τ', .annihilation l⟩ := by
    rw [grandCanonicalFreeGreenFunction, symmetricTimeOrderedExternalFields,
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
  rw [connectedCorrelation_occupationDgamma_eq_four_fields]
  simp only [connected_four_fields_eq_mixed_contractions,
    grandCanonicalTimedFieldPairContraction_eq_freeThermalPairValue,
    Common.freeThermalPairValue, Common.FieldLabel.energyShift, zero_mul,
    Complex.ofReal_zero, Complex.exp_zero, mul_one, Common.Statistics.zetaInt_fermion,
    Int.cast_neg, Int.cast_one, neg_one_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hp : Complex.exp (((τ * ε i : ℝ) : ℂ)) * Complex.exp (((τ * -ε j : ℝ) : ℂ)) =
      Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · rw [ite_eq_left rfl, ite_eq_left rfl, ← hp]
      ring
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    simp [Ne.symm hk]
  · simp

/-- A single free level at `ε = μ = 0) is a regression for two different meanings
of connectedness. The signed truncated four-field moment vanishes, but the two
unit-kernel number bilinears have connected expectation `1/4`: the diagonal
Fermi factor is `f(1-f)`, not zero. For `0 < τ` the displayed order is the
strict imaginary-time order. At `τ = 0` it is the fixed operator product, not
a product of midpoint Green functions. This is a free Gibbs state, not an
average over random impurities. -/
theorem oneMode_fourFieldCumulant_zero_and_bilinearCovariance_eq_quarter (β τ : ℝ) :
    let ε : Fin 1 → ℝ := fun _ => 0
    let w := Common.finiteGibbsExpectation (fermionEnergy (fun i => ε i - 0)) β
    let a := externalFieldOperator ε τ (.creation 0)
    let b := externalFieldOperator ε τ (.annihilation 0)
    let c := externalFieldOperator ε 0 (.creation 0)
    let d := externalFieldOperator ε 0 (.annihilation 0)
    (w ((a * b) * (c * d)) - w (a * b) * w (c * d) + w (a * c) * w (b * d) -
        w (a * d) * w (b * c) = 0) ∧
      connectedCorrelation w (imaginaryTimeEvolve ε τ (occupationDgamma (fun _ _ => 1)))
        (imaginaryTimeEvolve ε 0 (occupationDgamma (fun _ _ => 1))) = (1 : ℂ) / 4 := by
  intro ε w a b c d
  constructor
  · have hcc : w (a * c) = 0 := by
      change grandCanonicalTimedFieldPairContraction ε β 0 ⟨τ, .creation 0⟩
        ⟨0, .creation 0⟩ = 0
      simp [grandCanonicalTimedFieldPairContraction_eq_freeThermalPairValue,
        Common.freeThermalPairValue]
    have hw := connected_four_fields_eq_mixed_contractions ε β 0 0 0 0 0 τ 0
    change w ((a * b) * (c * d)) - w (a * b) * w (c * d) = w (a * d) * w (b * c) at hw
    rw [hw, hcc, zero_mul, add_zero, sub_self]
  · rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum]
    norm_num [ε, Fin.sum_univ_one, Common.thermalOccupation, Common.Statistics.zetaInt_fermion]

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
  refine Eq.trans (b := ∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode, g i j τ) ?_ ?_
  · simp only [g, w, f, d, mul_assoc]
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
  unfold g
  rw [intervalIntegral.integral_const_mul,
    QuantumTheory.LinearResponse.integral_matsubara_mode β ν (d i j) hphase,
    mul_add]
  apply congrArg₂ (· + ·)
  swap
  · by_cases he : ε i = ε j
    · simp only [d, sub_eq_zero.mpr he, ite_eq_left he, ite_true, mul_one]
      exact mul_comm _ _
    · simp [d, sub_eq_zero, he]
  change w i j * ((Complex.exp ((d i j : ℂ) * (β : ℂ)) - 1) /
      ((d i j : ℂ) + Complex.I * (ν : ℂ))) =
      ((Common.thermalOccupation .fermion (fun k => ε k - μ) β j -
        Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℝ) : ℂ) *
          leftKernel i j * rightKernel j i / ((d i j : ℂ) + Complex.I * (ν : ℂ))
  rw [show ((Common.thermalOccupation .fermion (fun k => ε k - μ) β j -
      Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℝ) : ℂ) = f j - f i by
    simp only [f, Complex.ofReal_sub]]
  have hbal : f i * (1 - f j) *
      (Complex.exp ((d i j : ℂ) * (β : ℂ)) - 1) = f j - f i :=
    fermiDirac_pair_matsubara_numerator ε β μ i j
  unfold w
  rw [← hbal]
  ring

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
