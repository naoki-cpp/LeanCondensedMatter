import LeanCondensedMatter.SecondQuantization.Common.Thermal.PartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Thermal.Occupation
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral.BerryPointwise
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.TwoModeResponse
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Bastin.Interband
import LeanCondensedMatter.Models.MassiveDirac.Bastin.CleanLimit
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import LeanCondensedMatter.SecondQuantization.Fermionic.Thermal.Completed.BlochDeDominicis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-! # Pointwise full-Fock origin of the clean interband Hall density

At each physical momentum the two energy bands are two fermionic modes. Their four occupation
states supply the full-Fock Kubo response. Normalized diagonal states contribute through their
mean band occupations. Pure filled configurations and grand-canonical Gibbs probabilities use
this same response; the latter yield Fermi--Dirac occupations. This does not construct a global
infinite-volume density operator or interchange the pointwise limit with momentum integration.
The occupation difference of the two-band Hall expression is the one in
Qi, Wu and Zhang, arXiv:cond-mat/0505308, Eq. (4), not their gapped Bloch-torus integral (6).
-/

namespace QuantumTheory.Models.MassiveDirac


open QuantumTheory.TwoBand
open SecondQuantization.Fermionic.Transport
open ContinuousLinearMap
open scoped BigOperators

noncomputable section

private def modeBand (i : Fin 2) : TwoBand := if i = 0 then .lower else .upper

private def bandMode : TwoBand → Fin 2
  | .lower => 0
  | .upper => 1

/-- Current matrix in the pointwise Fock energy coordinates (lower mode first). -/
def pointwiseFockCurrentMatrix (direction : Fin 2) (e v m px py : ℝ)
    (hE : energy v m px py ≠ 0) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => inner ℂ ((pointwiseEigenbasisData v m px py hE).eigenbasis (modeBand i))
    (currentOperator direction e v
      ((pointwiseEigenbasisData v m px py hE).eigenbasis (modeBand j)))

/-- Antisymmetric four-state Fock Kubo response in a normalized occupation-diagonal state.
Mode `0` is the lower band and mode `1` is the upper band. Physical time evolution uses
the band energies and the supplied reduced Planck constant, independently of the state. -/
def pointwiseDiagonalFockHallResponse (probability : Finset (Fin 2) → ℝ)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1) (e v m px py hbar : ℝ)
    (hhbar : 0 < hbar) (eta : ℝ) (heta : 0 < eta)
    (hE : energy v m px py ≠ 0) : ℂ :=
  twoModeFockHallKuboResponse (fun i => bandEnergy (modeBand i) v m px py)
    probability
    (pointwiseFockCurrentMatrix 0 e v m px py hE)
    (pointwiseFockCurrentMatrix 1 e v m px py hE) hbar hhbar
    hpos hsum eta heta

/-- Response of one occupied-band configuration, including the vacuum and double occupation. -/
def pointwiseFockHallResponse (occupied : Finset TwoBand) (e v m px py hbar : ℝ)
    (hhbar : 0 < hbar) (eta : ℝ) (heta : 0 < eta) (hE : energy v m px py ≠ 0) : ℂ :=
  let modes := Finset.univ.filter (fun i => modeBand i ∈ occupied)
  pointwiseDiagonalFockHallResponse (fun n => if n = modes then 1 else 0)
    (by intro n; by_cases h : n = modes <;> simp [h])
    (by
      classical
      have h : Summable (fun n : Finset (Fin 2) => if n = modes then (1 : ℝ) else 0) :=
        Summable.of_finite
      simpa [tsum_fintype] using h.hasSum)
    e v m px py hbar hhbar eta heta hE

/-- Grand-canonical four-state response at inverse temperature `beta` and chemical potential
`mu`. The Gibbs generator determines the state, while physical band energies generate time. -/
def pointwiseGrandCanonicalFockHallResponse (beta mu e v m px py hbar : ℝ)
    (hhbar : 0 < hbar) (eta : ℝ) (heta : 0 < eta) (hE : energy v m px py ≠ 0) : ℂ :=
  let E := SecondQuantization.Common.grandCanonicalEnergy (Config := Finset (Fin 2))
    (fun i => bandEnergy (modeBand i) v m px py) mu
  pointwiseDiagonalFockHallResponse (eigenbasisGibbsProbability E beta)
    (eigenbasisGibbsProbability_nonneg E beta)
    (hasSum_eigenbasisGibbsProbability E beta (eigenbasisGibbsSummable_of_finite E beta))
    e v m px py hbar hhbar eta heta hE

private theorem modeEnergyGap_ne_zero (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    bandEnergy (modeBand 0) v m px py - bandEnergy (modeBand 1) v m px py ≠ 0 :=
  sub_ne_zero.mpr ((bandEnergy_injective v m px py hE).ne (by simp [modeBand]))

/-- Clean Hall coefficient per unit reduced Planck constant for a singly occupied band,
evaluated through the full-Fock transition coefficient of an isolated band. -/
def cleanBandFockHallDensity (band : TwoBand) (e v m px py : ℝ)
    (hE : energy v m px py ≠ 0) : ℝ :=
    twoModeFockHallCleanResponse (fun i => bandEnergy (modeBand i) v m px py)
      (fun n => if n = {bandMode band} then 1 else 0)
      (pointwiseFockCurrentMatrix 0 e v m px py hE)
      (pointwiseFockCurrentMatrix 1 e v m px py hE) 1 (modeEnergyGap_ne_zero v m px py hE)

/-- The clean response of any normalized diagonal state is weighted by its mean band
occupations. Double occupation contributes to both marginals, and cancels in their difference. -/
theorem tendsto_pointwiseDiagonalFockHallResponse_re
    (probability : Finset (Fin 2) → ℝ) (hpos : ∀ n, 0 ≤ probability n)
    (hsum : HasSum probability 1) (e v m px py hbar : ℝ) (hhbar : 0 < hbar)
    (hE : energy v m px py ≠ 0) :
    Filter.Tendsto (fun eta : Set.Ioi (0 : ℝ) =>
      (pointwiseDiagonalFockHallResponse probability hpos hsum e v m px py hbar hhbar eta.1 eta.2 hE).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (hbar * ∑ band : TwoBand,
        (probability {if band = .lower then 0 else 1} + probability {0, 1}) *
          cleanBandFockHallDensity band e v m px py hE)) := by
  classical
  have hgap := modeEnergyGap_ne_zero v m px py hE
  have h := tendsto_twoModeFockHallKuboResponse_re
    (fun i => bandEnergy (modeBand i) v m px py)
    probability
    (pointwiseFockCurrentMatrix 0 e v m px py hE)
    (pointwiseFockCurrentMatrix 1 e v m px py hE) hbar hhbar
    hpos hsum hgap
  have hvalue : twoModeFockHallCleanResponse
      (fun i => bandEnergy (modeBand i) v m px py) probability
      (pointwiseFockCurrentMatrix 0 e v m px py hE)
      (pointwiseFockCurrentMatrix 1 e v m px py hE) hbar hgap =
        hbar * ∑ band : TwoBand,
          (probability {if band = .lower then 0 else 1} + probability {0, 1}) *
            cleanBandFockHallDensity band e v m px py hE := by
    simp only [sum_band, bandMode, cleanBandFockHallDensity,
      twoModeFockHallCleanResponse, div_eq_mul_inv]
    generalize ((bandEnergy (modeBand 0) v m px py -
      bandEnergy (modeBand 1) v m px py) ^ 2)⁻¹ = z
    simp
    ring
  rw [hvalue] at h
  exact h

private theorem twoModeMarginal (p : Finset (Fin 2) → ℝ) (i : Fin 2) :
    (∑ n : Finset (Fin 2), if i ∈ n then p n else 0) = p {i} + p {0, 1} := by
  have h : (Finset.univ.filter fun n : Finset (Fin 2) => i ∈ n) = {{i}, {0, 1}} := by
    fin_cases i <;> decide
  have hi : ({i} : Finset (Fin 2)) ≠ {0, 1} := by fin_cases i <;> decide
  rw [← Finset.sum_filter, h, Finset.sum_pair hi]

private theorem twoModeGibbsMarginal (eps : Fin 2 → ℝ) (beta mu : ℝ) (i : Fin 2) :
    let E := SecondQuantization.Common.grandCanonicalEnergy (Config := Finset (Fin 2)) eps mu
    let p := eigenbasisGibbsProbability E beta
    p {i} + p {0, 1} =
      SecondQuantization.Common.thermalOccupation .fermion (fun j => eps j - mu) beta i := by
  simpa only [tsum_fintype, twoModeMarginal] using!
    (SecondQuantization.Fermionic.hasSum_grandCanonicalGibbsProbability_occupation
      eps beta mu (eigenbasisGibbsSummable_of_finite _ _) i).tsum_eq

/-- The Fermi weights and two independent vertices of one nondegenerate
clean momentum block, in the same band basis as the pointwise Fock response. -/
def pointwiseThermalLehmannTable (measured source : Fin 2)
    (beta mu e v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    QuantumTheory.LinearResponse.FiniteLehmannTable (Fin 2) :=
  let eps := fun i => bandEnergy (modeBand i) v m px py
  ⟨eps, SecondQuantization.Common.thermalOccupation .fermion (fun i => eps i - mu) beta,
    pointwiseFockCurrentMatrix measured e v m px py hE,
    pointwiseFockCurrentMatrix source e v m px py hE⟩

open QuantumTheory.LinearResponse in
/-- At positive switching rate the canonical two-band Lehmann table gives
the existing four-state pointwise Fock Hall response. -/
theorem pointwiseGrandCanonicalFockHallResponse_eq_lehmann
    (beta mu e v m px py hbar : ℝ) (hhbar : 0 < hbar)
    (eta : ℝ) (heta : 0 < eta) (hE : energy v m px py ≠ 0) :
    pointwiseGrandCanonicalFockHallResponse beta mu e v m px py hbar hhbar eta heta hE =
      (finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 eta
          (pointwiseThermalLehmannTable 0 1 beta mu e v m px py hE) -
        finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 eta
          (pointwiseThermalLehmannTable 1 0 beta mu e v m px py hE)) / (2 * (-(eta : ℂ))) := by
  classical
  let eps : Fin 2 → ℝ := fun i => bandEnergy (modeBand i) v m px py
  let E := SecondQuantization.Common.grandCanonicalEnergy (Config := Finset (Fin 2)) eps mu
  let p := eigenbasisGibbsProbability E beta
  let f := SecondQuantization.Common.thermalOccupation .fermion (fun i => eps i - mu) beta
  have hm (i : Fin 2) : p {i} + p {0, 1} = f i := twoModeGibbsMarginal eps beta mu i
  exact twoModeFockHallKuboResponse_eq_oneBodyTable eps p f (by linarith [hm 0, hm 1])
    _ _ hbar hhbar (eigenbasisGibbsProbability_nonneg E beta)
    (hasSum_eigenbasisGibbsProbability E beta (eigenbasisGibbsSummable_of_finite E beta))
    eta heta

/-- The normalized many-body Gibbs response yields Fermi--Dirac band occupations, without
normalizing them as one-particle probabilities. No global infinite-volume Gibbs state is used. -/
theorem tendsto_pointwiseGrandCanonicalFockHallResponse_re
    (beta mu e v m px py hbar : ℝ) (hhbar : 0 < hbar) (hE : energy v m px py ≠ 0) :
    Filter.Tendsto (fun eta : Set.Ioi (0 : ℝ) =>
      (pointwiseGrandCanonicalFockHallResponse beta mu e v m px py hbar hhbar eta.1 eta.2 hE).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (hbar * ∑ band : TwoBand,
        (Real.exp (beta * (bandEnergy band v m px py - mu)) + 1)⁻¹ *
          cleanBandFockHallDensity band e v m px py hE)) := by
  classical
  let eps : Fin 2 → ℝ := fun i => bandEnergy (modeBand i) v m px py
  let E := SecondQuantization.Common.grandCanonicalEnergy (Config := Finset (Fin 2)) eps mu
  let p := eigenbasisGibbsProbability E beta
  have hocc (i : Fin 2) : p {i} + p {0, 1} =
      (Real.exp (beta * (eps i - mu)) + 1)⁻¹ := by
    simpa [SecondQuantization.Common.thermalOccupation,
      SecondQuantization.Common.Statistics.zetaInt_fermion] using twoModeGibbsMarginal eps beta mu i
  have h := tendsto_pointwiseDiagonalFockHallResponse_re p
    (eigenbasisGibbsProbability_nonneg E beta)
    (hasSum_eigenbasisGibbsProbability E beta (eigenbasisGibbsSummable_of_finite E beta))
    e v m px py hbar hhbar hE
  simp_rw [hocc] at h
  simpa [eps, modeBand, sum_band, pointwiseGrandCanonicalFockHallResponse, p, E] using h

/-- A filled configuration is a special case of the normalized diagonal-state response. -/
theorem tendsto_pointwiseFockHallResponse_re
    (occupied : Finset TwoBand) (e v m px py hbar : ℝ) (hhbar : 0 < hbar)
    (hE : energy v m px py ≠ 0) :
    Filter.Tendsto (fun eta : Set.Ioi (0 : ℝ) =>
      (pointwiseFockHallResponse occupied e v m px py hbar hhbar eta.1 eta.2 hE).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (hbar * ∑ band ∈ occupied, cleanBandFockHallDensity band e v m px py hE)) := by
  classical
  let modes := Finset.univ.filter (fun i : Fin 2 => modeBand i ∈ occupied)
  let p : Finset (Fin 2) → ℝ := fun n => if n = modes then 1 else 0
  have hpos : ∀ n, 0 ≤ p n := by intro n; by_cases hn : n = modes <;> simp [p, hn]
  have hsum : HasSum p 1 := by
    have hp : Summable p := Summable.of_finite
    simpa [p, tsum_fintype] using hp.hasSum
  have h := tendsto_pointwiseDiagonalFockHallResponse_re p hpos hsum e v m px py hbar hhbar hE
  have hvalue : (∑ band : TwoBand,
      (p {if band = .lower then 0 else 1} + p {0, 1}) *
        cleanBandFockHallDensity band e v m px py hE) =
      ∑ band ∈ occupied, cleanBandFockHallDensity band e v m px py hE := by
    rw [← Finset.sum_ite_mem_eq occupied (fun band => cleanBandFockHallDensity band e v m px py hE)]
    refine Finset.sum_congr rfl fun band _ => ?_
    rw [← twoModeMarginal, ← Finset.sum_filter]
    dsimp only [p]
    rw [Finset.sum_ite_eq' _ modes (fun _ => (1 : ℝ))]
    have hmode : (if band = .lower then 0 else 1) ∈ modes ↔ band ∈ occupied := by
      unfold modes
      rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      cases band <;> rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmode, ite_mul, one_mul, zero_mul]
  rw [hvalue] at h
  exact h

/-- The current-matrix coefficient extracted from the full-Fock Kubo limit equals the
canonical negative charge-squared Berry curvature for the occupied band. -/
theorem cleanBandFockHallDensity_eq_neg_chargeSq_berryCurvature
    (band : TwoBand) (e v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    cleanBandFockHallDensity band e v m px py hE = -(e ^ 2 * berryCurvature band v m px py) := by
  let data := pointwiseEigenbasisData v m px py hE
  have hblock (mu nu : Fin 2) (source target : TwoBand) :
      Algebra.projectorBlockTrace (ContinuousLinearMap.finiteDimensionalOperatorTrace (H := DiracHilbert))
        (bandProjectorOperator target v m px py) (currentOperator mu e v)
        (bandProjectorOperator source v m px py) (currentOperator nu e v) =
        inner ℂ (data.eigenbasis target) (currentOperator mu e v (data.eigenbasis source)) *
          inner ℂ (data.eigenbasis source) (currentOperator nu e v (data.eigenbasis target)) := by
    rw [bandProjectorOperator_eq_rankOne_pointwiseEigenbasis target v m px py hE,
      bandProjectorOperator_eq_rankOne_pointwiseEigenbasis source v m px py hE]
    exact projectorBlockTrace_rankOne_self (data.eigenbasis target) (data.eigenbasis source)
      (currentOperator mu e v) (currentOperator nu e v)
  have hmat (mu nu : Fin 2) (i j : Fin 2) :
      pointwiseFockCurrentMatrix mu e v m px py hE i j *
        pointwiseFockCurrentMatrix nu e v m px py hE j i =
      bandCurrentBlockTrace mu nu (modeBand i) (modeBand j) e v m px py := by
    simpa only [pointwiseFockCurrentMatrix, data, bandCurrentBlockTrace] using
      (hblock mu nu (modeBand j) (modeBand i)).symm
  have hgap : interbandEnergyGap band v m px py ≠ 0 :=
    sub_ne_zero.mpr ((bandEnergy_injective v m px py hE).ne (ne_oppositeBand band))
  have hmode := modeEnergyGap_ne_zero v m px py hE
  rw [← bastinInterbandBlockDifference_im_div_gap_sq_eq_neg_chargeSq_berryCurvature
    band e v m px py hE]
  unfold cleanBandFockHallDensity twoModeFockHallCleanResponse
  apply (div_eq_div_iff (pow_ne_zero 2 hmode) (pow_ne_zero 2 hgap)).mpr
  cases band <;>
    simp [bandMode, modeBand, bastinInterbandBlockDifference, bandCurrentBlockTrace_swap,
      hmat, interbandEnergyGap, bandEnergy]
  ring_nf
  simp

private theorem twoPi_mul_cleanBandFockHallDensity_eq_bastin
    (e v m px py : ℝ) (hE : energy v m px py ≠ 0) (band : TwoBand) :
    (2 * Real.pi) * cleanBandFockHallDensity band e v m px py hE =
      cleanInterbandBastinPairLimitDensity band e v m px py := by
  rw [cleanBandFockHallDensity_eq_neg_chargeSq_berryCurvature]
  unfold cleanInterbandBastinPairLimitDensity
  ring

/-- Filling the two Fock modes below the Fermi energy gives the occupation-weighted clean
Bastin density used by the existing momentum integrals. The occupied configuration is one
normalized many-body state, including the vacuum and doubly occupied cases. -/
theorem tendsto_zeroTemperaturePointwiseFockHallResponse_re
    (e v m px py fermiEnergy hbar : ℝ) (hhbar : 0 < hbar)
    (hE : energy v m px py ≠ 0) :
    Filter.Tendsto (fun eta : Set.Ioi (0 : ℝ) => (2 * Real.pi / hbar) *
      (pointwiseFockHallResponse
        (Finset.univ.filter (fun band => bandEnergy band v m px py < fermiEnergy))
        e v m px py hbar hhbar eta.1 eta.2 hE).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (∑ band : TwoBand, zeroTemperatureOccupation fermiEnergy (bandEnergy band v m px py) *
        cleanInterbandBastinPairLimitDensity band e v m px py)) := by
  classical
  have h := tendsto_pointwiseFockHallResponse_re
    (Finset.univ.filter (fun band => bandEnergy band v m px py < fermiEnergy))
    e v m px py hbar hhbar hE
  have hscaled := (tendsto_const_nhds (x := 2 * Real.pi / hbar)).mul h
  simp only [← mul_assoc, div_mul_cancel₀ _ hhbar.ne'] at hscaled
  simpa [Finset.sum_filter, Finset.mul_sum, zeroTemperatureOccupation,
    ← twoPi_mul_cleanBandFockHallDensity_eq_bastin e v m px py hE, mul_assoc] using hscaled

/-- The grand-canonical many-body response gives the Fermi--Dirac weighted clean Bastin
density with the same physical normalization as the zero-temperature expression. This is a
pointwise clean-limit statement, not an interchange of temperature, momentum, and rate limits. -/
theorem tendsto_grandCanonicalPointwiseFockHallResponse_re
    (beta mu e v m px py hbar : ℝ) (hhbar : 0 < hbar)
    (hE : energy v m px py ≠ 0) :
    Filter.Tendsto (fun eta : Set.Ioi (0 : ℝ) => (2 * Real.pi / hbar) *
      (pointwiseGrandCanonicalFockHallResponse beta mu e v m px py hbar hhbar eta.1 eta.2 hE).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (∑ band : TwoBand,
        (Real.exp (beta * (bandEnergy band v m px py - mu)) + 1)⁻¹ *
          cleanInterbandBastinPairLimitDensity band e v m px py)) := by
  have h := tendsto_pointwiseGrandCanonicalFockHallResponse_re beta mu e v m px py hbar hhbar hE
  have hscaled := (tendsto_const_nhds (x := 2 * Real.pi / hbar)).mul h
  simp only [← mul_assoc, div_mul_cancel₀ _ hhbar.ne'] at hscaled
  simpa [Finset.mul_sum, ← twoPi_mul_cleanBandFockHallDensity_eq_bastin e v m px py hE, mul_assoc, mul_left_comm] using hscaled

end
end QuantumTheory.Models.MassiveDirac
