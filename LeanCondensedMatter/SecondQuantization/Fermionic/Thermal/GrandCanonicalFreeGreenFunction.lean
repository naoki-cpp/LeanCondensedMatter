import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.BilinearObservable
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
      neg_one_smul, Common.finiteGibbsExpectation, map_neg, neg_neg] <;> rfl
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

end Fermionic
end SecondQuantization
