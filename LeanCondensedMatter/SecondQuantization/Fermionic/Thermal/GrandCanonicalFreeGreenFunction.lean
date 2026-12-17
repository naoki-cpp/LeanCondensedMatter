import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import LeanCondensedMatter.SecondQuantization.Common.Thermal.FiniteGibbsExpectationBridge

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

namespace SecondQuantization.Fermionic

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]

/-- The free grand-canonical Gibbs Green function
`G₀ᴴ,ᵢⱼ(τ, τ') = -Tr(ρβ,μ Tτ cᵢ(τ)cⱼ†(τ'))`. -/
noncomputable def grandCanonicalFreeGreenFunction (ε : Mode → ℝ) (β μ : ℝ)
    (i j : Mode) (τ τ' : ℝ) : ℂ :=
  - Common.finiteGibbsExpectation
      (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β
      (symmetricTimeOrderedExternalFields ε (.annihilation i) (.creation j) τ τ')

/-- The free propagator in the H-picture is δᵢⱼ exp(−εᵢ Δτ) [fᵢ − θ(Δτ)]. -/
theorem grandCanonicalFreeGreenFunction_eq
    (ε : Mode → ℝ) (β μ : ℝ) (i j : Mode) (τ τ' : ℝ) :
    grandCanonicalFreeGreenFunction ε β μ i j τ τ' =
      if i = j then
        Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
          ((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) -
            (if τ' < τ then 1 else if τ < τ' then 0 else (2 : ℂ)⁻¹))
      else 0 := by
  have hphase : Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) =
      Complex.exp (-(τ : ℂ) * (ε i : ℂ)) * Complex.exp ((τ' : ℂ) * (ε i : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [grandCanonicalFreeGreenFunction, symmetricTimeOrderedExternalFields,
    externalFieldOperator_eq_smul_bare, externalFieldOperator_eq_smul_bare, hphase]
  rcases lt_trichotomy τ τ' with h | rfl | h <;> first
  | rw [Common.symmetricTimeOrderedProduct_of_lt _ _ _ h, ite_eq_right h.not_gt, ite_eq_left h]
  | rw [Common.symmetricTimeOrderedProduct_of_gt _ _ _ h, ite_eq_left h]
  | simp only [Common.symmetricTimeOrderedProduct_self_time, lt_irrefl, ite_false]
  all_goals
    simp only [Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul, map_smul,
      map_add, smul_eq_mul, grandCanonicalFiniteGibbsExpectation_pair, Common.freeThermalPairValue,
      Common.FieldLabel.energyShift, mul_neg, Complex.ofReal_mul, Complex.ofReal_neg,
      Common.Statistics.zetaInt_fermion, Int.cast_neg, Int.cast_one]
    by_cases hij : i = j
    · subst j
      simp only [ite_true]
      generalize Common.thermalOccupation .fermion (fun k => ε k - μ) β i = f
      ring
    · simp [hij, Ne.symm hij]

/-- Crossing the thermal seam in the H-picture contributes the fermion sign
and the fugacity. The strict time inequalities exclude the symmetric equal-time
value; compare Sasagawa–Tanaka, arXiv:1105.1423, Eqs. (14)–(16), (25). -/
theorem grandCanonicalFreeGreenFunction_twistedAntiperiodic (ε : Mode → ℝ)
    (β μ : ℝ) (i j : Mode) (τ τ' : ℝ) (hpos : τ' < τ) (hcross : τ - β < τ') :
    grandCanonicalFreeGreenFunction ε β μ i j (τ - β) τ' =
      -Complex.exp ((β * μ : ℝ) : ℂ) * grandCanonicalFreeGreenFunction ε β μ i j τ τ' := by
  rw [grandCanonicalFreeGreenFunction_eq, grandCanonicalFreeGreenFunction_eq]
  by_cases hij : i = j
  · simp only [ite_eq_left hij, ite_eq_right hcross.not_gt, ite_eq_left hcross, ite_eq_left hpos, sub_zero]
    let x : ℝ := β * (ε i - μ)
    have hbalance :
        Complex.exp (x : ℂ) * (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) =
          1 - (Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) := by
      have hn : Real.exp x + 1 ≠ 0 := by positivity
      have hf : Real.exp x * (Real.exp x + 1)⁻¹ = 1 - (Real.exp x + 1)⁻¹ := by
        field_simp
        ring
      have hf' := congrArg (fun y : ℝ => (y : ℂ)) hf
      simpa [Common.thermalOccupation, Common.Statistics.zetaInt, x, sub_neg_eq_add, Complex.ofReal_exp] using hf'
    have hphase :
        -(τ - β - τ' : ℝ) * (ε i : ℂ) =
          -(τ - τ' : ℝ) * (ε i : ℂ) + (β * μ : ℝ) + (x : ℂ) := by
      dsimp [x]
      push_cast
      ring
    rw [hphase, Complex.exp_add, Complex.exp_add, mul_assoc _ (Complex.exp (x : ℂ)), hbalance]
    ring
  · simp [hij]

end SecondQuantization.Fermionic
