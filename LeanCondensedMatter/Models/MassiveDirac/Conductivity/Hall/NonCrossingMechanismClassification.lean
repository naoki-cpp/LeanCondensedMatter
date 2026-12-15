import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Disorder.InPlaneLadder
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.Intrinsic.Conductivity
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.RegulatorBoundaryIntegral
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.Ladder.RegulatorBoundary
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.HallZeroBroadeningProvenance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Mechanism classification of the massive-Dirac non-crossing Hall result

This module connects the concrete ordered-`xy` ladder provenance isolated upstream to the Ado et al.
EPL 111, 37004 (2015), Eq. (12a-c) non-crossing decomposition (intrinsic, side-jump, and
non-crossing skew scattering)
([doi:10.1209/0295-5075/111/37004](https://doi.org/10.1209/0295-5075/111/37004)).
That paper is also the model-specific provenance for the crossed `X`/`Psi` correction, which is
separate from Eq. (12a-c) in the paper (see its Eqs. (17-18)). The theorem-level expressions below
remain the project's ordered finite-cutoff specialization. Mechanism names remain theorem-level:
no primitive side-jump or skew-scattering conductivity definitions are introduced.

The intrinsic/side-jump/skew taxonomy follows Nagaosa et al., *Rev. Mod. Phys.* **82**, 1539–1592
(2010), [doi:10.1103/RevModPhys.82.1539](https://doi.org/10.1103/RevModPhys.82.1539), while the
closed expressions classified below remain those of Ado et al.

After physical conductivity normalization, the two concrete weak-disorder provenance terms do not
map one-to-one to mechanisms. Instead, with `P₀` the `r_y Γ_x` contribution and `P₁` the
`r_x Γ_y` contribution,

```text
P₀ = intrinsic + 3/4 · side-jump-type,
P₁ = 1/4 · side-jump-type + non-crossing-skew-type.
```

Thus the side-jump-type contribution is distributed across both ladder provenance terms. The
`nonCrossingSkewType` contribution is specifically the paper's Eq. (12c), denoted
`σ_xy^(ss-nc)`, rather than all skew scattering from Gaussian disorder: crossed Gaussian `X/Ψ`
diagrams also contribute to skew scattering at leading order. The paper's rung in Eq. (9) is `Gᴬ σₓ Gᴿ`; the repository uses
`Gᴿ Γ Gᴬ` with the opposite current dressed in the ordered trace of Eq. (2).
The weights `3/4` and `1/4` above are the algebraic partition for this choice of
provenance, not additional diagram fractions asserted in Eq. (12).
Crossed `X/Ψ` diagrams and non-Gaussian `C3` skew scattering remain outside this module.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter QuantumTheory.Transport

/-- Physical conductivity normalization of the two concrete ordered-`xy` rung/solved provenance
terms. Component `0` remains the `r_y Γ_x` contribution and component `1` remains the
`r_x Γ_y` contribution. -/
theorem tendsto_finiteCutoffContinuumBornDysonOrderedXYRungSolvedProvenanceConductivity_disorder_zero
    (e v m probeEnergy hbar pMax : ℝ)
    (hvelocity : v ≠ 0) (hhbar : 0 < hbar)
    (hmetal : |m| < probeEnergy)
    (hcutoff : probeEnergy ^ 2 - m ^ 2 < v ^ 2 * pMax ^ 2) :
    Tendsto
      (fun disorderStrength : ℝ =>
        let q : ℂ := (((-e : ℝ) : ℂ)) * (((v : ℝ) : ℂ))
        let pref : ℂ :=
          (weightedMomentumMeasurePrefactor disorderStrength hbar : ℂ)
        let solved := finiteCutoffContinuumBornDysonLadderSolvedVectorZeroBroadeningBoundary
          v m probeEnergy disorderStrength hbar pMax
        let rung := finiteCutoffContinuumBornDysonCurrentRungVectorZeroBroadeningBoundary
          v m probeEnergy disorderStrength hbar pMax
        let normalization : ℂ := ((bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ) : ℂ)
        inPlaneCoefficientVector
          (normalization * ((-2 : ℂ) * q ^ 2 * pref⁻¹ * (rung 1 * solved 0)))
          (normalization * ((-2 : ℂ) * q ^ 2 * pref⁻¹ * (rung 0 * solved 1))))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (inPlaneCoefficientVector
          (((-e ^ 2 * probeEnergy * m /
            (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2)) : ℝ) : ℂ))
          (((-e ^ 2 * probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)))) := by
  have hhbarNe : hbar ≠ 0 := ne_of_gt hhbar
  have hraw :=
    tendsto_finiteCutoffContinuumBornDysonOrderedXYRungSolvedProvenance_disorder_zero
      e v m probeEnergy hbar pMax hvelocity hhbarNe hmetal hcutoff
  let normalization : ℂ := ((bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ) : ℂ)
  have hprobe : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by positivity
  have hnormalized := hraw.const_smul normalization
  have htarget :
      normalization •
          inPlaneCoefficientVector
            (((-8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m /
              (probeEnergy ^ 2 + 3 * m ^ 2) : ℝ) : ℂ))
            (((-8 * Real.pi ^ 2 * e ^ 2 * probeEnergy * m *
              (probeEnergy ^ 2 - m ^ 2) /
              (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2 : ℝ) : ℂ)) =
        inPlaneCoefficientVector
          (((-e ^ 2 * probeEnergy * m /
            (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2)) : ℝ) : ℂ))
          (((-e ^ 2 * probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) := by
    funext i
    fin_cases i <;>
      simp [normalization, inPlaneCoefficientVector, bastinStredaConductivityNormalization,
        bastinStredaTraceConductivityPrefactor, momentumMeasurePrefactor] <;>
      field_simp [hhbarNe, hden, Real.pi_ne_zero] <;> ring
  rw [htarget] at hnormalized
  simpa [inPlaneCoefficientVector, normalization] using hnormalized

/-- The physically normalized concrete provenance vector partitions the Ado Eq. (12) mechanisms
from I. A. Ado et al., *EPL* **111**, 37004 (2015),
[doi:10.1209/0295-5075/111/37004](https://doi.org/10.1209/0295-5075/111/37004).
The paper's Eqs. (12a-c) are the intrinsic, side-jump, and non-crossing-skew components; the
theorem below algebraically partitions the weak-disorder limit of the ordered finite-cutoff
ladder provenance. This does not derive separate microscopic side-jump collision or
skew-scattering kernels.
The side-jump-type term is shared between the two provenance components rather than attached to only
one of them. The `sideJumpType` and `nonCrossingSkewType` names are local to this theorem statement and
do not create primitive mechanism APIs. -/
theorem orderedXYRungSolvedProvenanceConductivityLimit_eq_intrinsic_sideJumpType_nonCrossingSkewType_partition
    (e hbar m probeEnergy : ℝ) (hhbar : hbar ≠ 0) (hprobe : probeEnergy ≠ 0) :
    let sideJumpType : ℝ :=
      -(e ^ 2 / planckConstantFromReduced hbar) *
        (2 * m * (probeEnergy ^ 2 - m ^ 2) /
          (probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2)))
    let nonCrossingSkewType : ℝ :=
      -(e ^ 2 / planckConstantFromReduced hbar) *
        (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))
    inPlaneCoefficientVector
        (((-e ^ 2 * probeEnergy * m /
          (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2)) : ℝ) : ℂ))
        (((-e ^ 2 * probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
          (Real.pi * hbar * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)) =
      inPlaneCoefficientVector
        (((intrinsicHallConductivity e hbar m probeEnergy +
          (3 / 4 : ℝ) * sideJumpType : ℝ) : ℂ))
        ((((1 / 4 : ℝ) * sideJumpType + nonCrossingSkewType : ℝ) : ℂ)) := by
  dsimp
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by positivity
  rw [intrinsicHallConductivity_eq_massiveDirac]
  unfold planckConstantFromReduced
  congr 1 <;> norm_cast <;> field_simp [hhbar, hprobe, hden, Real.pi_ne_zero] <;> ring

end

end QuantumTheory.Models.MassiveDirac
