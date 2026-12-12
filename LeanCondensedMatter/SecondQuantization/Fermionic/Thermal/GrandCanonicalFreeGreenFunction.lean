import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Matsubara
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import LeanCondensedMatter.QuantumTheory.Gibbs.Boltzmann
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField

set_option linter.style.header false

/-!
# Finite grand-canonical free Gibbs Green function

The grand-canonical finite-fermion Green function uses Gibbs weights of `H - μ N`
while its imaginary-time fields evolve under the physical Hamiltonian `H`.
The contractions use the explicit-μ finite Gibbs mean and are proven through
the finite/completed bounded-operator Gibbs bridge.
At equal times, `θ(0) = 1/2` gives a value distinct from both one-sided limits.
-/

namespace SecondQuantization
namespace Fermionic

open QuantumTheory

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The free grand-canonical Gibbs Green function
`G₀,ᵢⱼ(τ, τ') = -Tr(ρβ,μ Tτ cᵢ(τ)cⱼ†(τ'))`. -/
noncomputable def grandCanonicalFreeGreenFunction (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  - Common.finiteGibbsExpectation
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
      (timeOrderedExternalFields ε (.annihilation i) (.creation j) τ τ')

/-! ## Closed forms of the free thermal Green function -/

/-- `G₀,ᵢᵢ(τ, τ')` for `τ' < τ`. -/
theorem grandCanonicalFreeGreenFunction_of_gt_self (ε : Mode → ℝ) (β μ : ℝ) (i : Mode) {τ τ' : ℝ}
    (h : τ' < τ) :
    grandCanonicalFreeGreenFunction ε β μ i i τ τ' =
      - (Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
        (Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) / (Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1))) := by
  rw [grandCanonicalFreeGreenFunction]
  change -(Common.finiteGibbsExpectationLinearMap
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (timeOrderedExternalFields ε (.annihilation i) (.creation i) τ τ') = _
  have hAC := grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i i
  simp only [Common.finiteGibbsExpectation] at hAC
  rw [timeOrderedExternalFields, externalFieldOperator_annihilation,
    externalFieldOperator_creation, Common.timeOrderedProduct_of_gt _ _ _ h,
    imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create, Module.End.mul_eq_comp, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul,
    map_smul, smul_eq_mul,
    hAC, ite_true]
  rw [show Complex.exp (-(τ : ℂ) * (ε i : ℂ)) * Complex.exp ((τ' : ℂ) * (ε i : ℂ)) =
      Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]

/-- `G₀,ᵢᵢ(τ, τ')` for `τ < τ'`. -/
theorem grandCanonicalFreeGreenFunction_of_lt_self (ε : Mode → ℝ) (β μ : ℝ) (i : Mode) {τ τ' : ℝ}
    (h : τ < τ') :
    grandCanonicalFreeGreenFunction ε β μ i i τ τ' =
      Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
        (1 / (Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1)) := by
  rw [grandCanonicalFreeGreenFunction]
  change -(Common.finiteGibbsExpectationLinearMap
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (timeOrderedExternalFields ε (.annihilation i) (.creation i) τ τ') = _
  have hAC := grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i i
  simp only [Common.finiteGibbsExpectation] at hAC
  have hCA := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ i i
  simp only [Common.finiteGibbsExpectation] at hCA
  rw [timeOrderedExternalFields, externalFieldOperator_annihilation,
    externalFieldOperator_creation, Common.timeOrderedProduct_of_lt _ _ _ h, Common.Statistics.zetaInt_fermion,
    Int.cast_neg, Int.cast_one, neg_one_smul,
    map_neg, neg_neg,
    imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create, Module.End.mul_eq_comp, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul,
    map_smul, smul_eq_mul,
    hCA, ite_true]
  rw [show Complex.exp ((τ' : ℂ) * (ε i : ℂ)) * Complex.exp (-(τ : ℂ) * (ε i : ℂ)) =
      Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) by
    rw [← Complex.exp_add]; congr 1; push_cast; ring]

/-- `G₀,ᵢᵢ(τ, τ)` with the symmetric equal-time convention `θ(0) = 1/2`. -/
theorem grandCanonicalFreeGreenFunction_self_time_self (ε : Mode → ℝ) (β μ : ℝ) (i : Mode) (τ : ℝ) :
    grandCanonicalFreeGreenFunction ε β μ i i τ τ =
      1 / (Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1) - (2 : ℂ)⁻¹ := by
  rw [grandCanonicalFreeGreenFunction]
  change -(Common.finiteGibbsExpectationLinearMap
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (timeOrderedExternalFields ε (.annihilation i) (.creation i) τ τ) = _
  have hAC := grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i i
  simp only [Common.finiteGibbsExpectation] at hAC
  have hCA := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ i i
  simp only [Common.finiteGibbsExpectation] at hCA
  rw [timeOrderedExternalFields, externalFieldOperator_annihilation,
    externalFieldOperator_creation, Common.timeOrderedProduct_self_time, Common.Statistics.zetaInt_fermion,
    Int.cast_neg, Int.cast_one,
    imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create]
  simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← Complex.exp_add,
    show -(τ : ℂ) * (ε i : ℂ) + (τ : ℂ) * (ε i : ℂ) = 0 by ring,
    show (τ : ℂ) * (ε i : ℂ) + -(τ : ℂ) * (ε i : ℂ) = 0 by ring, Complex.exp_zero, one_smul]
  simp only [map_smul, map_add]
  rw [hAC, hCA]
  simp only [smul_eq_mul, one_mul, neg_mul]
  have hE : Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1 ≠ 0 := by
    simpa [Complex.ofReal_mul, add_comm] using
      (Complex.one_add_exp_ofReal_ne_zero (β * (ε i - μ)))
  simp only [ite_true]
  field_simp
  ring

/-- `G₀,ᵢⱼ(τ, τ') = 0` for `i ≠ j`, at arbitrary imaginary times. -/
theorem grandCanonicalFreeGreenFunction_of_ne (ε : Mode → ℝ) (β μ : ℝ) {i j : Mode} (hij : i ≠ j)
    (τ τ' : ℝ) : grandCanonicalFreeGreenFunction ε β μ i j τ τ' = 0 := by
  rw [grandCanonicalFreeGreenFunction]
  change -(Common.finiteGibbsExpectationLinearMap
    (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β)
    (timeOrderedExternalFields ε (.annihilation i) (.creation j) τ τ') = _
  have hAC := grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i j
  simp only [Common.finiteGibbsExpectation] at hAC
  have hCA := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ i j
  simp only [Common.finiteGibbsExpectation] at hCA
  unfold timeOrderedExternalFields Common.timeOrderedProduct
  rw [externalFieldOperator_annihilation, externalFieldOperator_creation,
    imaginaryTimeEvolve_annihilate, imaginaryTimeEvolve_create]
  split_ifs with hτ hτ'
  · simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, map_smul]
    rw [hAC, ite_eq_right hij]
    simp
  · simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, map_smul]
    rw [hCA, ite_eq_right hij]
    simp
  · simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, map_smul, map_add]
    rw [hAC, hCA]
    simp [hij]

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
    simp [a, c, Common.FieldLabel.exchangeValue]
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
      neg_one_smul, Common.finiteGibbsExpectation, map_neg, neg_neg]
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
one-body observables at strictly ordered imaginary times. With the canonical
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


omit [LinearOrder Mode] [Fintype Mode] in
private theorem ofReal_fermiDiracOccupation_shifted (ε : Mode → ℝ)
    (β μ : ℝ) (i : Mode) :
    (fermiDiracOccupation (fun k => ε k - μ) β i : ℂ) =
      (Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1)⁻¹ := by
  simp only [fermiDiracOccupation, Complex.ofReal_inv, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_mul]

omit [LinearOrder Mode] [Fintype Mode] in
private theorem one_sub_ofReal_fermiDiracOccupation_shifted (ε : Mode → ℝ)
    (β μ : ℝ) (i : Mode) :
    1 - (fermiDiracOccupation (fun k => ε k - μ) β i : ℂ) =
      Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) /
        (Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1) := by
  rw [ofReal_fermiDiracOccupation_shifted]
  have hn : Complex.exp ((β : ℂ) * ((ε i - μ : ℝ) : ℂ)) + 1 ≠ 0 := by
    simpa [Complex.ofReal_mul, add_comm] using
      Complex.one_add_exp_ofReal_ne_zero (β * (ε i - μ))
  apply (eq_div_iff hn).2
  rw [sub_mul, one_mul, inv_mul_cancel₀ hn, add_sub_cancel_right]

private theorem neg_diagonal_green_product (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) {τ : ℝ} (hτ : 0 < τ) :
    -(grandCanonicalFreeGreenFunction ε β μ j j τ 0 *
      grandCanonicalFreeGreenFunction ε β μ i i 0 τ) =
      ((fermiDiracOccupation (fun k => ε k - μ) β i : ℂ) *
        (1 - (fermiDiracOccupation (fun k => ε k - μ) β j : ℂ))) *
        Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ)) := by
  rw [grandCanonicalFreeGreenFunction_of_gt_self ε β μ j hτ,
    grandCanonicalFreeGreenFunction_of_lt_self ε β μ i hτ,
    ofReal_fermiDiracOccupation_shifted ε β μ i,
    one_sub_ofReal_fermiDiracOccupation_shifted ε β μ j]
  simp only [sub_zero, zero_sub, neg_neg, Complex.ofReal_neg]
  have hphase : Complex.exp (-(τ : ℂ) * (ε j : ℂ)) *
      Complex.exp ((τ : ℂ) * (ε i : ℂ)) =
      Complex.exp (((ε i - ε j : ℝ) : ℂ) * (τ : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [← hphase]
  simp only [one_div]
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
        (((fermiDiracOccupation (fun k => ε k - μ) β i : ℂ) *
          (1 - (fermiDiracOccupation (fun k => ε k - μ) β j : ℂ))) *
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
    ((fermiDiracOccupation (fun k => ε k - μ) β i : ℂ) *
      (1 - (fermiDiracOccupation (fun k => ε k - μ) β j : ℂ))) *
        (Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) - 1) =
      ((fermiDiracOccupation (fun k => ε k - μ) β j : ℂ) -
        (fermiDiracOccupation (fun k => ε k - μ) β i : ℂ)) := by
  let q (k : Mode) := Complex.exp ((β : ℂ) * ((ε k - μ : ℝ) : ℂ))
  have hq (k : Mode) : q k + 1 ≠ 0 := by
    simpa [q, Complex.ofReal_mul, add_comm] using
      Complex.one_add_exp_ofReal_ne_zero (β * (ε k - μ))
  have he : Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) * q j = q i := by
    unfold q
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [one_sub_ofReal_fermiDiracOccupation_shifted]
  simp only [ofReal_fermiDiracOccupation_shifted]
  change (q i + 1)⁻¹ * (q j / (q j + 1)) *
      (Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) - 1) =
      (q j + 1)⁻¹ - (q i + 1)⁻¹
  calc
    _ = (Complex.exp (((ε i - ε j : ℝ) : ℂ) * (β : ℂ)) * q j - q j) /
        ((q i + 1) * (q j + 1)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by
      rw [he, ← one_div (q j + 1), ← one_div (q i + 1),
        div_sub_div 1 1 (hq j) (hq i), mul_comm (q j + 1) (q i + 1)]
      congr 1
      ring

omit [LinearOrder Mode] in
/-- Scalar Fourier evaluation of the free transition sum, kept separate from
Fock operators so elaboration need not unfold the Gibbs functional. -/
private theorem integral_fermiDirac_sum_eq_complexEnergyResponse
    (ε : Mode → ℝ) (β μ ν : ℝ) (hν : ν ≠ 0)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    (∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode,
      (leftKernel i j * rightKernel j i) *
        (((fermiDiracOccupation (fun k => ε k - μ) β i : ℂ) *
          (1 - (fermiDiracOccupation (fun k => ε k - μ) β j : ℂ))) *
          Complex.exp ((((ε i - ε j : ℝ) : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ)))) =
      QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse
        { energy := ε
          probability := fermiDiracOccupation (fun k => ε k - μ) β
          matrixA := leftKernel
          matrixB := rightKernel } (Complex.I * (ν : ℂ)) := by
  classical
  let f (i : Mode) : ℂ := (fermiDiracOccupation (fun k => ε k - μ) β i : ℂ)
  let w (i j : Mode) := (leftKernel i j * rightKernel j i) * (f i * (1 - f j))
  let d (i j : Mode) := ε i - ε j
  let g (i j : Mode) (τ : ℝ) :=
    w i j * Complex.exp (((d i j : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ))
  have hg (i j : Mode) : Continuous (g i j) := by unfold g; fun_prop
  have hfun (τ : ℝ) : (∑ i : Mode, ∑ j : Mode,
      (leftKernel i j * rightKernel j i) *
        ((f i * (1 - f j)) *
          Complex.exp (((d i j : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ)))) =
      ∑ i : Mode, ∑ j : Mode, g i j τ := by
    simp only [g, w, mul_assoc]
  have heq : (∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode,
      (leftKernel i j * rightKernel j i) *
        ((f i * (1 - f j)) *
          Complex.exp (((d i j : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ)))) =
      ∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode, g i j τ :=
    intervalIntegral.integral_congr (fun τ _ => hfun τ)
  change (∫ τ in (0 : ℝ)..β, ∑ i : Mode, ∑ j : Mode,
      (leftKernel i j * rightKernel j i) *
        ((f i * (1 - f j)) *
          Complex.exp (((d i j : ℂ) + Complex.I * (ν : ℂ)) * (τ : ℂ)))) = _
  rw [heq, intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ fun j _ => hg i j).intervalIntegrable _ _),
    QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (hg i j).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [intervalIntegral.integral_const_mul,
    QuantumTheory.LinearResponse.integral_matsubara_mode β ν (d i j) hν hphase]
  change w i j * ((Complex.exp ((d i j : ℂ) * (β : ℂ)) - 1) /
      ((d i j : ℂ) + Complex.I * (ν : ℂ))) =
      ((fermiDiracOccupation (fun k => ε k - μ) β j -
        fermiDiracOccupation (fun k => ε k - μ) β i : ℝ) : ℂ) *
          leftKernel i j * rightKernel j i / ((d i j : ℂ) + Complex.I * (ν : ℂ))
  rw [show ((fermiDiracOccupation (fun k => ε k - μ) β j -
      fermiDiracOccupation (fun k => ε k - μ) β i : ℝ) : ℂ) = f j - f i by
    simp only [f, Complex.ofReal_sub]]
  have hbal : f i * (1 - f j) *
      (Complex.exp ((d i j : ℂ) * (β : ℂ)) - 1) = f j - f i :=
    fermiDirac_pair_matsubara_numerator ε β μ i j
  unfold w
  rw [← hbal]
  ring

/-- Positive bosonic Matsubara coefficient of the actual connected free-fermion
bilinear response, evaluated directly by integrating the imaginary-time bubble.
The resulting one-particle Lehmann table uses Fermi occupations (not normalized
one-particle Gibbs probabilities). The two oppositely oriented charged
propagators have cancelling chemical-potential phases. Endpoint values do not
affect the integral. No zero Matsubara mode, fermionic frequency-convolution
theorem, thermodynamic limit or metallic RA-only approximation is asserted. -/
theorem integral_connectedCorrelation_bilinearObservableInsertion_eq_complexEnergyResponse
    (ε : Mode → ℝ) (β μ : ℝ) (hβ : 0 < β) (n : ℕ) (hn : 0 < n)
    (leftKernel rightKernel : Mode → Mode → ℂ) :
    let ν := 2 * Real.pi * (n : ℝ) / β
    (∫ τ in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (τ : ℂ)) *
      connectedCorrelation
        (Common.finiteGibbsExpectationLinearMap (fermionEnergy (fun x => ε x - μ)) β)
        (bilinearObservableInsertion ε τ leftKernel)
        (bilinearObservableInsertion ε 0 rightKernel)) =
      QuantumTheory.LinearResponse.finiteLehmannTableComplexEnergyResponse
        { energy := ε
          probability := fermiDiracOccupation (fun k => ε k - μ) β
          matrixA := leftKernel
          matrixB := rightKernel } (Complex.I * (ν : ℂ)) := by
  dsimp only
  let ν := 2 * Real.pi * (n : ℝ) / β
  have hν : 0 < ν := div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (by exact_mod_cast hn)) hβ
  have hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = 1 :=
    QuantumTheory.LinearResponse.exp_bosonicMatsubaraEnergy_mul_beta β hβ.ne' n
  refine Eq.trans ?_ (integral_fermiDirac_sum_eq_complexEnergyResponse
    ε β μ ν hν.ne' hphase leftKernel rightKernel)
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
