import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Models.MassiveDirac.Model.Berry.Occupation
import Mathlib.Topology.Algebra.Order.Field

set_option linter.style.header false

/-!
# Intrinsic Hall conductivity for the massive Dirac cone

For `|m| ≤ εF ≤ Λ`, the occupied Berry weight at energy cutoff `Λ` is
`m / (2 εF) - m / (2 Λ)`. Removing the cutoff and applying the 2D intrinsic Hall
prefactor `−e²/h` gives `σxy = −(e²/2h) m/εF`, as in
[Sinitsyn et al., Eqs. (57)–(58)](https://arxiv.org/pdf/cond-mat/0608682#page=9)
and [Ado et al., Eq. (12a)](https://arxiv.org/pdf/1504.03658#page=4).
The `xy` sign agrees with [Sinitsyn et al., Eq. (32)](https://arxiv.org/pdf/cond-mat/0608682#page=6).

The single-cone weight is not a lattice Chern number. At `m = εF = 0` the
vanishing density gives zero. The band crossing remains singular.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter

/-- The canonical zero-temperature occupation-derived finite-cutoff Berry weight converges to the
metallic continuum weight, including the massless endpoint. -/
theorem tendsto_zeroTemperatureOccupiedBerryWeightCutoff_atTop (m εF : ℝ)
    (hmF : |m| ≤ εF) :
    Tendsto (zeroTemperatureOccupiedBerryWeightCutoff m εF) atTop
      (nhds (metallicBerryWeightUV m εF)) := by
  have hUV : Tendsto (fun Λ : ℝ => m / (2 * Λ)) atTop (nhds 0) :=
    (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop m
  have hlim : Tendsto (metallicBerryWeightUV m) atTop (nhds 0) := by
    refine hUV.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
    simp [metallicBerryWeightUV, hΛ.ne']
  refine Tendsto.congr' ?_ (show Tendsto (fun Λ => metallicBerryWeightUV m εF - metallicBerryWeightUV m Λ)
    atTop (nhds (metallicBerryWeightUV m εF)) by simpa using tendsto_const_nhds.sub hlim)
  filter_upwards [eventually_ge_atTop εF] with Λ hFΛ
  exact (zeroTemperatureOccupiedBerryWeightCutoff_eq m εF Λ hmF hFΛ).symm

/-- Finite-cutoff intrinsic Hall conductivity obtained from the canonical zero-temperature
occupation-derived Berry weight. -/
def intrinsicHallConductivityCutoff (e hbar m εF : ℝ) (_hhbar : hbar ≠ 0) (Λ : ℝ) : ℝ :=
  -(e ^ 2 / planckConstantFromReduced hbar) *
    zeroTemperatureOccupiedBerryWeightCutoff m εF Λ

/-- Clean metallic intrinsic Hall conductivity after the UV cutoff is removed. -/
def intrinsicHallConductivity (e hbar m εF : ℝ) (_hhbar : hbar ≠ 0) : ℝ :=
  -(e ^ 2 / planckConstantFromReduced hbar) * metallicBerryWeightUV m εF

/-- The occupation-derived finite-cutoff Hall conductivity converges to the clean metallic intrinsic
response, including the massless endpoint. -/
theorem tendsto_intrinsicHallConductivityCutoff_atTop (e hbar m εF : ℝ)
    (hhbar : hbar ≠ 0) (hmF : |m| ≤ εF) :
    Tendsto (intrinsicHallConductivityCutoff e hbar m εF hhbar) atTop
      (nhds (intrinsicHallConductivity e hbar m εF hhbar)) := by
  unfold intrinsicHallConductivityCutoff intrinsicHallConductivity
  exact tendsto_const_nhds.mul
    (tendsto_zeroTemperatureOccupiedBerryWeightCutoff_atTop m εF hmF)

/-- At arbitrary chemical potential the UV limit uses the larger of the gap
edge and |μ|. This covers both carrier signs and the insulating interval. -/
theorem tendsto_intrinsicHallConductivityCutoff_at_chemicalPotential
    (e hbar m μ : ℝ) (hhbar : hbar ≠ 0) :
    Tendsto (intrinsicHallConductivityCutoff e hbar m μ hhbar) atTop
      (nhds (intrinsicHallConductivity e hbar m (max |m| |μ|) hhbar)) := by
  refine (tendsto_intrinsicHallConductivityCutoff_atTop e hbar m (max |m| |μ|)
    hhbar (le_max_left _ _)).congr' (Eventually.of_forall fun Λ => ?_)
  unfold intrinsicHallConductivityCutoff
  rw [zeroTemperatureOccupiedBerryWeightCutoff_eq_max m μ Λ]

/-- Massive-Dirac intrinsic AHE closed form,
`σxy^int = -(e²/2h) (m/εF)`, for nonzero Fermi energy. -/
theorem intrinsicHallConductivity_eq_massiveDirac (e hbar m εF : ℝ)
    (hhbar : hbar ≠ 0) (hF : εF ≠ 0) :
    intrinsicHallConductivity e hbar m εF hhbar =
      -(e ^ 2 / (2 * planckConstantFromReduced hbar)) * (m / εF) := by
  unfold intrinsicHallConductivity
  simp only [metallicBerryWeightUV, ite_eq_right hF, div_eq_mul_inv, mul_inv_rev]
  ring

end

end QuantumTheory.Models.MassiveDirac
