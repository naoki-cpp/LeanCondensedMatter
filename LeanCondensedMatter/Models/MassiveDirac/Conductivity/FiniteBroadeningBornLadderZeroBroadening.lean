import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.ZeroBroadeningIntegral
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.Radial
import LeanCondensedMatter.Models.MassiveDirac.TransportDomain

set_option linter.style.header false

/-!
# Fixed-cutoff Born–Dyson surface conductivity at zero broadening

The longitudinal and ordered xy momentum integrals share a physical normalization.
Planar isotropy supplies the other entries before the Hall projection. The limit
holds at fixed positive disorder under the stated renormalization and ladder bounds.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open Filter QuantumTheory.Transport

/-- The finite-broadening dressed Středa conductivity tensor has the planar-isotropic
component structure proved by the angular and radial response identities. -/
theorem surfaceTensor_isPlanarIsotropic
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    (surfaceTensor e v m probeEnergy broadening disorderStrength hbar pMax
      hbroadening hdisorder hpMax).IsPlanarIsotropic := by
  constructor
  · simp [surfaceTensor,
      momentumIntegral_yy_eq_xx]
  · simp [surfaceTensor,
      momentumIntegral_yx_eq_neg_xy]

/-- Zero-width RA surface tensor. Both independent entries include the momentum measure. -/
def surfaceBoundary (e v m probeEnergy disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hW : disorderStrength ≠ 0) : ConductivityTensor (Fin 2) where
  component :=
    let c : ℂ := (bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ)
    let row := momentumBoundary e v m probeEnergy disorderStrength hbar pMax hW
    !![c * row.1, c * row.2; -(c * row.2), c * row.1]

/-- All four components converge as η → 0⁺ at fixed disorder and cutoff. -/
theorem tendsto_surfaceTensor_component (i j : Fin 2) (e : ℝ) (r : FixedCutoffMetallicBornRegime)
    (hrenorm : finiteCutoffContinuumBornBoundaryRealRenormalization
      r.v r.m r.probeEnergy r.disorderStrength r.hbar r.pMax < 1)
    (hdet : finiteCutoffContinuumBornDysonLadderDeterminantZeroBroadeningBoundary
      r.v r.m r.probeEnergy r.disorderStrength r.hbar r.pMax ≠ 0) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (surfaceTensor e r.v r.m r.probeEnergy η.1 r.disorderStrength r.hbar r.pMax
        (show 0 < η.1 from η.2).ne' r.disorder_pos.le r.pMax.property).component i j)
      atBot
      (nhds ((surfaceBoundary e r.v r.m r.probeEnergy r.disorderStrength r.hbar r.pMax r.disorder_pos.ne').component
        i j)) := by
  let c : ℂ := (bastinStredaConductivityNormalization r.hbar (momentumMeasurePrefactor r.hbar) : ℝ)
  have row := tendsto_momentumIntegral e r hrenorm hdet
  have hxx := row.fst_nhds.const_mul c
  have hxy := row.snd_nhds.const_mul c
  have iso (η : Set.Ioi (0 : ℝ)) := surfaceTensor_isPlanarIsotropic
    e r.v r.m r.probeEnergy η.1 r.disorderStrength r.hbar r.pMax
    (show 0 < η.1 from η.2).ne' r.disorder_pos.le r.pMax.property
  fin_cases i <;> fin_cases j
  · exact hxx
  · exact hxy
  · exact hxy.neg.congr' (.of_forall fun η => (iso η).2.symm)
  · exact hxx.congr' (.of_forall fun η => (iso η).1.symm)

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
