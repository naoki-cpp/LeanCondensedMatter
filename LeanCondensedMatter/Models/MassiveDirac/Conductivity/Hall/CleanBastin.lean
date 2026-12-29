import LeanCondensedMatter.Models.MassiveDirac.Bastin.CleanLimit
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.Intrinsic.Conductivity
import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Clean Bastin Hall conductivity for the massive Dirac benchmark

The Bastin analysis upstream produces an occupation-weighted clean pair integral without attaching
physical conductivity units. This file restores the canonical combined Bastin/Středa trace and
physical-momentum normalization together with the remaining angular factor `2π` of the radial
integral.

The resulting finite-cutoff quantity agrees with the independently normalized intrinsic Hall
conductivity, and its ultraviolet limit gives the clean metallic massive-Dirac benchmark.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

/-- Finite-cutoff Hall response obtained from the canonical occupation-weighted clean Bastin-pair
radial integral. The combined trace-and-momentum normalization attaches the trace factor and physical
momentum measure exactly once; only the radial reduction's angular `2π` remains explicit here. -/
def bastinCleanHallConductivityCutoff
    (e hbar m εF : ℝ) [NeZero hbar] (Λ : ℝ) : ℝ :=
  (2 * Real.pi * bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar)) *
    zeroTemperatureOccupiedCleanInterbandBastinPairCutoff e m εF Λ

/-- The canonical clean radial Bastin-pair integral has exactly the same finite-cutoff normalization
as the canonical occupation-derived intrinsic Hall conductivity. -/
theorem bastinCleanHallConductivityCutoff_eq_intrinsicHallConductivityCutoff
    (e hbar m εF Λ : ℝ) [NeZero hbar] (hhbar : hbar ≠ 0) :
    bastinCleanHallConductivityCutoff e hbar m εF Λ =
      intrinsicHallConductivityCutoff e hbar m εF hhbar Λ := by
  unfold bastinCleanHallConductivityCutoff
  rw [zeroTemperatureOccupiedCleanInterbandBastinPairCutoff_eq]
  have hnorm : -(e ^ 2 / planckConstantFromReduced hbar) =
      -(e ^ 2) * (hbar * fullAngleMomentumMeasurePrefactor hbar) := by
    rw [hbar_mul_fullAngleMomentumMeasurePrefactor hbar hhbar, planckConstantFromReduced, one_div, div_eq_mul_inv, neg_mul]
  rw [intrinsicHallConductivityCutoff, hnorm]
  unfold bastinStredaConductivityNormalization bastinStredaTraceConductivityPrefactor
    fullAngleMomentumMeasurePrefactor
  field_simp [Real.pi_ne_zero]

/-- Removing the common positive-energy cutoff from the integrated occupation-weighted clean Bastin-pair
profile reproduces the clean metallic intrinsic Hall conductivity. This uses the already-proved
cutoff limit; it is not a finite-broadening/momentum limit interchange. -/
theorem tendsto_bastinCleanHallConductivityCutoff_atTop
    (e hbar m εF : ℝ) [NeZero hbar] (hhbar : hbar ≠ 0) (hmF : |m| ≤ εF) :
    Tendsto (bastinCleanHallConductivityCutoff e hbar m εF) atTop
      (nhds (intrinsicHallConductivity e hbar m εF hhbar)) := by
  refine (tendsto_intrinsicHallConductivityCutoff_atTop e hbar m εF hhbar hmF).congr' ?_
  filter_upwards with Λ
  exact (bastinCleanHallConductivityCutoff_eq_intrinsicHallConductivityCutoff
    e hbar m εF Λ hhbar).symm

/-- Closed massive-Dirac benchmark reached by the integrated clean Bastin-pair profile,
`σxy = -(e²/2h) (m/εF)`, at nonzero Fermi energy. -/
theorem tendsto_bastinCleanHallConductivityCutoff_atTop_massiveDirac
    (e hbar m εF : ℝ) [NeZero hbar] (hhbar : hbar ≠ 0) (hmF : |m| ≤ εF) (hF : εF ≠ 0) :
    Tendsto (bastinCleanHallConductivityCutoff e hbar m εF) atTop
      (nhds (-(e ^ 2 / (2 * planckConstantFromReduced hbar)) * (m / εF))) := by
  rw [← intrinsicHallConductivity_eq_massiveDirac e hbar m εF hhbar hF]
  exact tendsto_bastinCleanHallConductivityCutoff_atTop e hbar m εF hhbar hmF

end

end QuantumTheory.Models.MassiveDirac
