import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.TimedFieldContraction
import LeanCondensedMatter.SecondQuantization.Fermionic.ImaginaryTime.ExternalField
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
      (timeOrderedExternalFields ε (.annihilation i) (.creation j) τ τ')

/-- The free propagator in the H-picture is δᵢⱼ exp(−εᵢ Δτ) [fᵢ − θ(Δτ)]. -/
theorem grandCanonicalFreeGreenFunction_eq
    (ε : Mode → ℝ) (β μ : ℝ) (i j : Mode) (τ τ' : ℝ) :
    grandCanonicalFreeGreenFunction ε β μ i j τ τ' =
      if i = j then
        Complex.exp (-(τ - τ' : ℝ) * (ε i : ℂ)) *
          ((Common.thermalOccupation .fermion (fun k => ε k - μ) β i : ℂ) -
            (if τ' < τ then 1 else if τ < τ' then 0 else (2 : ℂ)⁻¹))
      else 0 := by
  have hAC := grandCanonicalFiniteGibbsExpectation_annihilate_comp_create ε β μ i j
  have hCA := grandCanonicalFiniteGibbsExpectation_create_comp_annihilate ε β μ i j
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
  split_ifs <;> simp_all only [Common.Statistics.zetaInt_fermion,
    Int.cast_neg, Int.cast_one, Module.End.mul_eq_comp, LinearMap.smul_comp, LinearMap.comp_smul,
    map_smul, map_add, smul_eq_mul, ite_true, ite_false] <;> ring

end SecondQuantization.Fermionic
