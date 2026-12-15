import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField

set_option linter.style.header false

/-!
# Free fermion Green function with grand-canonical weights and H evolution

The grand-canonical finite-fermion Green function uses Gibbs weights of `H - μ N`
while its imaginary-time fields evolve under the physical Hamiltonian `H`.
Thus `G₀ᴴ` differs from the antiperiodic Matsubara propagator `G₀ᴷ` generated
by `K = H - μ N`: `G₀ᴴ(Δτ) = exp(-μ Δτ) G₀ᴷ(Δτ)`. See Sasagawa and Tanaka,
arXiv:1105.1423, Eqs. (14)–(15), (25), with the overall minus sign below.
The symmetric prescription `θ(0) = 1/2` is not a one-sided limit.
-/

namespace SecondQuantization
namespace Fermionic

open QuantumTheory

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The free grand-canonical Gibbs Green function
`G₀ᴴ,ᵢⱼ(τ, τ') = -Tr(ρβ,μ Tτ cᵢ(τ)cⱼ†(τ'))`. -/
noncomputable def grandCanonicalFreeGreenFunction (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  - Common.finiteGibbsExpectation
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
      (timeOrderedExternalFields ε (.annihilation i) (.creation j) τ τ')

/-! ## Closed forms of the free thermal Green function -/

/-- The free propagator in the H-picture is δᵢⱼ exp(−εᵢ Δτ) [fᵢ − θ(Δτ)]. -/
private theorem grandCanonicalFreeGreenFunction_eq
    (ε : Mode → ℝ) (β μ : ℝ) (i j : Mode) (τ τ' : ℝ) :
    grandCanonicalFreeGreenFunction ε β μ i j τ τ' =
      if i = j then
        Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
          ((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) -
            (if τ' < τ then 1 else if τ < τ' then 0 else (2 : ℂ)⁻¹))
      else 0 := by
  have hAC := grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i j
  have hCA := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ i j
  simp only [Common.finiteGibbsExpectation] at hAC hCA
  have hphase : Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) * Complex.exp ((τ' : ℂ) * (ε i : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [grandCanonicalFreeGreenFunction, timeOrderedExternalFields,
    externalFieldOperator_annihilation, externalFieldOperator_creation,
    imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create,
    Common.timeOrderedProduct, hphase]
  split_ifs <;> simp_all only [Common.finiteGibbsExpectation, Common.Statistics.zetaInt_fermion,
    Int.cast_neg, Int.cast_one, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
    map_smul, map_add, smul_eq_mul, ite_true, ite_false] <;> ring

/-- `G₀ᴴ,ᵢᵢ(τ, τ')` for `τ' < τ`. -/
theorem grandCanonicalFreeGreenFunction_of_gt_self (ε : Mode → ℝ) (β μ : ℝ) (i : Mode) {τ τ' : ℝ}
    (h : τ' < τ) :
    grandCanonicalFreeGreenFunction ε β μ i i τ τ' =
      - (Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
        (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ))) := by
  rw [grandCanonicalFreeGreenFunction_eq, ite_eq_left rfl, ite_eq_left h]
  ring

/-- `G₀ᴴ,ᵢᵢ(τ, τ')` for `τ < τ'`. -/
theorem grandCanonicalFreeGreenFunction_of_lt_self (ε : Mode → ℝ) (β μ : ℝ) (i : Mode) {τ τ' : ℝ}
    (h : τ < τ') :
    grandCanonicalFreeGreenFunction ε β μ i i τ τ' =
      Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
  rw [grandCanonicalFreeGreenFunction_eq, ite_eq_left rfl, ite_eq_right (not_lt_of_ge h.le),
    ite_eq_left h, sub_zero]

/-- `G₀ᴴ,ᵢᵢ(τ, τ)` with the symmetric equal-time convention `θ(0) = 1/2`. -/
theorem grandCanonicalFreeGreenFunction_self_time_self (ε : Mode → ℝ) (β μ : ℝ) (i : Mode) (τ : ℝ) :
    grandCanonicalFreeGreenFunction ε β μ i i τ τ =
      (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) - (2 : ℂ)⁻¹ := by
  simp [grandCanonicalFreeGreenFunction_eq]

/-- `G₀ᴴ,ᵢⱼ(τ, τ') = 0` for `i ≠ j`, at arbitrary imaginary times. -/
theorem grandCanonicalFreeGreenFunction_of_ne (ε : Mode → ℝ) (β μ : ℝ) {i j : Mode} (hij : i ≠ j)
    (τ τ' : ℝ) : grandCanonicalFreeGreenFunction ε β μ i j τ τ' = 0 := by
  rw [grandCanonicalFreeGreenFunction_eq, ite_eq_right hij]

/-- For strictly ordered times, the disconnected product of two creation-annihilation
vertices cancels the adjacent Wick pairing. The crossing pairing vanishes by number
conservation, leaving the two mixed contractions with the Green-function sign. -/
private theorem connected_four_fields_eq_green_product
    (ε : Mode → ℝ) (β μ : ℝ) (i j k l : Mode) {τ τ' : ℝ} (h : τ' < τ) :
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
      -(grandCanonicalFreeGreenFunction ε β μ j k τ τ' *
        grandCanonicalFreeGreenFunction ε β μ l i τ' τ) := by
  let ξ : Mode → ℝ := fun x => ε x - μ
  let E := fermionEnergy ξ
  let w := Common.finiteGibbsExpectation E β
  let a : Common.TimedField Mode := ⟨τ, .creation i⟩
  let b : Common.TimedField Mode := ⟨τ, .annihilation j⟩
  let c : Common.TimedField Mode := ⟨τ', .creation k⟩
  let d : Common.TimedField Mode := ⟨τ', .annihilation l⟩
  let op := timedFieldOperator ε
  have hE : Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ = E := by
    funext n
    exact Common.grandCanonicalEnergy_eq_shifted ε μ n
  have hcomm (x : Common.TimedField Mode) :
      op a * op x - (-1 : ℂ) • (op x * op a) =
        timedFieldCommutatorCoeff ε a x •
          (1 : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) := by
    simpa only [ScalarExchange.qCommutator_eq, Common.Statistics.zetaInt_fermion,
      Int.cast_neg, Int.cast_one, Module.End.one_eq_id] using
      qCommutator_timedFieldOperator ε a x
  have hw := Common.finiteGibbsExpectation_four_point E β
    (Common.FieldLabel.energyShift ξ a.label) (-1 : ℂ)
    (timedFieldCommutatorCoeff ε a b) (timedFieldCommutatorCoeff ε a c)
    (timedFieldCommutatorCoeff ε a d) (op a) (op b) (op c) (op d)
    (heisenbergEvolve_timedFieldOperator ε ξ β a)
    (hcomm b) (hcomm c) (hcomm d) (by norm_num)
    (by simpa only [neg_one_mul, sub_neg_eq_add] using
      Complex.one_add_exp_ofReal_ne_zero (Common.FieldLabel.energyShift ξ a.label * β))
  have hcc : w (op a * op c) = 0 := by
    change grandCanonicalTimedFieldPairContraction ε β μ a c = 0
    rw [grandCanonicalTimedFieldPairContraction_eq]
    have hz := grandCanonicalFiniteGibbsExpectation_pair ε β μ a.label c.label
    rw [hE] at hz
    change w ((bareExternalFieldOperator a.label).comp
      (bareExternalFieldOperator c.label)) = _ at hz
    change _ * _ * w ((bareExternalFieldOperator a.label).comp
      (bareExternalFieldOperator c.label)) = 0
    rw [hz]
    simp [a, c, Common.freeThermalPairValue]
  have hg1 : grandCanonicalFreeGreenFunction ε β μ j k τ τ' =
      -w (op b * op c) := by
    rw [grandCanonicalFreeGreenFunction, timeOrderedExternalFields,
      Common.timeOrderedProduct_of_gt _ _ _ h, hE]
    rfl
  have hg2 : grandCanonicalFreeGreenFunction ε β μ l i τ' τ =
      w (op a * op d) := by
    rw [grandCanonicalFreeGreenFunction, timeOrderedExternalFields,
      Common.timeOrderedProduct_of_lt _ _ _ h, hE]
    simp only [Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one,
      Common.finiteGibbsExpectation, map_smul, smul_eq_mul, neg_one_mul, neg_neg]
    rfl
  change w ((op a * op b) * (op c * op d)) -
    w (op a * op b) * w (op c * op d) = _
  rw [mul_assoc (op a) (op b) (op c * op d)]
  change w (op a * (op b * (op c * op d))) - _ = _
  rw [show w (op a * (op b * (op c * op d))) =
      w (op a * op b) * w (op c * op d) +
        (-1 : ℂ) * w (op a * op c) * w (op b * op d) +
        w (op a * op d) * w (op b * op c) from hw,
    hcc, hg1, hg2]
  ring

/-- Finite free-fermion connected Euclidean bubble for two arbitrary number-conserving
one-body observables at strictly ordered imaginary times. With the sign
convention `G = -⟨T c c†⟩`, the connected expectation is the negative of
the ordered two-Green contraction (the entrywise trace expansion).
This is the finite-mode version of Chen and Zhang, Phys. Rev. Lett. 114,
126602 (2015), Supplemental Material, Eqs. (S5)–(S6), with their Green-function
normalization translated to the convention used here.
No interacting Wick factorization, equal-time identity, or frequency summation
is asserted. -/
theorem connectedCorrelation_bilinearObservableInsertion_eq_green_product_of_gt
    (ε : Mode → ℝ) (β μ : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    {τ τ' : ℝ} (h : τ' < τ) :
    connectedCorrelation
        (Common.finiteGibbsExpectationLinearMap (fermionEnergy (fun x => ε x - μ)) β)
        (bilinearObservableInsertion ε τ leftKernel)
        (bilinearObservableInsertion ε τ' rightKernel) =
      ∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        (leftKernel i j * rightKernel k l) *
          (-(grandCanonicalFreeGreenFunction ε β μ j k τ τ' *
            grandCanonicalFreeGreenFunction ε β μ l i τ' τ)) := by
  rw [connectedCorrelation_bilinearObservableInsertion_eq_four_fields]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  exact congrArg (fun z : ℂ => (leftKernel i j * rightKernel k l) * z)
    (connected_four_fields_eq_green_product ε β μ i j k l h)

private theorem neg_diagonal_green_product (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) {τ : ℝ} (hτ : 0 < τ) :
    -(grandCanonicalFreeGreenFunction ε β μ j j τ 0 *
      grandCanonicalFreeGreenFunction ε β μ i i 0 τ) =
      ((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
        (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
        Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ)) := by
  rw [grandCanonicalFreeGreenFunction_of_gt_self ε β μ j hτ,
    grandCanonicalFreeGreenFunction_of_lt_self ε β μ i hτ]
  simp only [sub_zero, zero_sub, neg_neg, Complex.ofReal_neg]
  have hphase : Complex.exp (-(τ : ℂ) * (ε j : ℂ)) *
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) =
      Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hphase]
  ring

/-- Diagonal free propagators collapse the connected four-index bubble to the
one-particle transition sum with occupied initial and unoccupied final modes.
This identity is for positive imaginary-time difference; equal-time ordering
is not replaced by a one-sided limit. -/
theorem connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum
    (ε : Mode → ℝ) (β μ : ℝ) (leftKernel rightKernel : Mode → Mode → ℂ)
    {τ : ℝ} (hτ : 0 < τ) :
    connectedCorrelation
        (Common.finiteGibbsExpectationLinearMap (fermionEnergy (fun x => ε x - μ)) β)
        (bilinearObservableInsertion ε τ leftKernel)
        (bilinearObservableInsertion ε 0 rightKernel) =
      ∑ i : Mode, ∑ j : Mode, (leftKernel i j * rightKernel j i) *
        (((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
          (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
          Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ))) := by
  rw [connectedCorrelation_bilinearObservableInsertion_eq_green_product_of_gt
    ε β μ leftKernel rightKernel hτ]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · exact congrArg (fun z : ℂ => (leftKernel i j * rightKernel j i) * z)
        (neg_diagonal_green_product ε β μ i j hτ)
    · intro l _ hl
      rw [grandCanonicalFreeGreenFunction_of_ne ε β μ hl 0 τ]
      simp
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    rw [grandCanonicalFreeGreenFunction_of_ne ε β μ (Ne.symm hk) τ 0]
    simp
  · simp

omit [LinearOrder Mode] [Fintype Mode] in
private theorem fermiDirac_pair_matsubara_numerator (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) :
    ((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) *
      (1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ))) *
        (Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) - 1) =
      ((Common.thermalOccupation .fermion (fun k => ε k - μ) β j : ℂ) -
        (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ)) := by
  let f (k : Mode) : ℂ := Common.thermalOccupation .fermion (fun l => ε l - μ) β k
  let q (k : Mode) := Complex.exp ((β : ℂ) * ((ε k - μ : ℝ) : ℂ))
  have hcomp (k : Mode) : 1 - f k = q k * f k := by
    have hq : q k + 1 ≠ 0 := by
      simpa [q, Complex.ofReal_mul, add_comm] using
        Complex.one_add_exp_ofReal_ne_zero (β * (ε k - μ))
    have hk : (q k + 1) * f k = 1 := by
      simp only [f, Common.thermalOccupation, Common.Statistics.zetaInt_fermion,
        Int.cast_neg, Int.cast_one, sub_neg_eq_add, Complex.ofReal_inv, Complex.ofReal_add,
        Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_mul]
      exact mul_inv_cancel₀ hq
    rw [add_mul, one_mul] at hk
    exact sub_eq_of_eq_add hk.symm
  have he : Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) * q j = q i := by
    unfold q
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change f i * (1 - f j) * _ = f j - f i
  calc
    _ = (q i * f i) * f j - f i * (1 - f j) := by rw [← he, hcomp j]; ring
    _ = _ := by rw [← hcomp i]; ring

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
The opposite charged phases cancel. This is a finite-mode identity, not a retarded
boundary limit or a metallic RA-only approximation. -/
theorem integral_connectedCorrelation_bilinearObservableInsertion_eq_response_add_zeroMode
    (ε : Mode → ℝ) (β μ ν : ℝ) (hβ : 0 < β)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (Common.finiteGibbsExpectationLinearMap (fermionEnergy (fun x => ε x - μ)) β)
        (bilinearObservableInsertion ε τ leftKernel)
        (bilinearObservableInsertion ε 0 rightKernel)) =
      QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse
        { energy := ε
          probability := Common.thermalOccupation .fermion (fun k => ε k - μ) β
          matrixA := leftKernel
          matrixB := rightKernel } (Complex.I * (ν : ℂ)) +
        (if ν = 0 then (β : ℂ) else 0) * freeBilinearZeroModeCovariance ε β μ leftKernel rightKernel := by
  refine Eq.trans ?_ (integral_fermiDirac_sum_eq_response_add_zeroMode
    ε β μ ν hphase leftKernel rightKernel)
  apply intervalIntegral.integral_congr_Ioo_of_le hβ.le
  intro τ hτ
  dsimp only
  rw [connectedCorrelation_bilinearObservableInsertion_eq_fermiDirac_sum
    ε β μ leftKernel rightKernel hτ.1]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [add_mul, Complex.exp_add]
  ring

end Fermionic
end SecondQuantization
