import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import Mathlib.Analysis.SpecialFunctions.Log.Summable

set_option linter.style.header false

/-!
# Infinite-mode fermionic grand-canonical Gibbs summability and partition product

For free fermions with diagonal dispersion, summability of the one-particle Gibbs weights
at `ε - μ` is equivalent to full occupation summability. Compare Dereziński,
*Introduction to Representations of the CCR and CAR*, §11 (95)–(96).
No sign condition on `β (εᵢ - μ)` or countability instance is needed.
-/

namespace SecondQuantization
namespace Fermionic

open QuantumTheory

noncomputable section

variable {Mode : Type*}

/-- The free occupation Boltzmann weight factors into the one-particle pure-point Boltzmann weights
of the occupied modes. -/
theorem eigenbasisBoltzmannWeight_fermionEnergy_eq_prod
    (ε : Mode → ℝ) (β : ℝ) (n : Occupation Mode) :
    eigenbasisBoltzmannWeight (fermionEnergy ε) β n =
      ∏ i ∈ n, eigenbasisBoltzmannWeight ε β i := by
  simp only [eigenbasisBoltzmannWeight, fermionEnergy_eq_sum, Finset.mul_sum, Real.exp_sum]

/-- Singletons recover necessity; the sum over all finite subsets gives sufficiency. -/
theorem grandCanonicalGibbsSummable_iff_mode
    (ε : Mode → ℝ) (β μ : ℝ) :
    EigenbasisGibbsSummable (Common.grandCanonicalEnergy (Config := Occupation Mode) ε μ) β ↔
      EigenbasisGibbsSummable (fun i => ε i - μ) β := by
  rw [Common.grandCanonicalGibbsSummable_iff_shifted]
  change EigenbasisGibbsSummable (fermionEnergy (fun i => ε i - μ)) β ↔ _
  simp only [EigenbasisGibbsSummable, eigenbasisBoltzmannWeight_fermionEnergy_eq_prod]
  constructor
  · intro h
    simpa only [Function.comp_def, Finset.prod_singleton] using
      h.comp_injective (Finset.singleton_injective (α := Mode))
  · exact fun h => (summable_finsetProd_of_summable_norm h).norm

/-- The full-Fock grand partition function of free fermions on arbitrary modes
factorizes into the infinite product of one-mode contributions at explicit `μ`.
The one-particle summability condition is required for the genuine Gibbs state. -/
theorem grandCanonicalPartitionFunction_eq_tprod_one_add
    (ε : Mode → ℝ) (β μ : ℝ)
    (hmode : EigenbasisGibbsSummable (fun i => ε i - μ) β) :
    have _hm := multipliable_one_add_of_summable_prod (summable_finsetProd_of_summable_norm hmode)
    Common.grandCanonicalPartitionFunction (Config := Occupation Mode) ε β μ
        ((grandCanonicalGibbsSummable_iff_mode ε β μ).mpr hmode) =
      ∏' i : Mode,
        (1 + eigenbasisBoltzmannWeight (fun j => ε j - μ) β i) := by
  intro hm
  rw [Common.grandCanonicalPartitionFunction_eq_shifted]
  have hs := (Common.grandCanonicalGibbsSummable_iff_shifted ε β μ).mp
    ((grandCanonicalGibbsSummable_iff_mode ε β μ).mpr hmode)
  change eigenbasisPartitionFunction (fermionEnergy (fun i => ε i - μ)) β hs = _
  simp only [eigenbasisPartitionFunction, eigenbasisBoltzmannWeight_fermionEnergy_eq_prod]
  exact (tprod_one_add
    (summable_finsetProd_of_summable_norm hmode)).symm

/-- On a finite mode type the grand partition function is the ordinary product of
the one-mode partition functions, as a specialization of the arbitrary-mode result. -/
theorem grandCanonicalPartitionFunction_eq_prod [Fintype Mode]
    (ε : Mode → ℝ) (β μ : ℝ) :
    Common.grandCanonicalPartitionFunction (Config := Occupation Mode) ε β μ =
      ∏ i, (1 + Real.exp (-β * (ε i - μ))) := by
  simpa only [tprod_fintype, eigenbasisBoltzmannWeight] using
    grandCanonicalPartitionFunction_eq_tprod_one_add ε β μ
      (eigenbasisGibbsSummable_of_finite (fun i => ε i - μ) β)

end
end Fermionic
end SecondQuantization
