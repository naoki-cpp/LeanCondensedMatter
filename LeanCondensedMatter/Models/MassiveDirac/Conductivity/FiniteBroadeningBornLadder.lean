import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.RadialIntegrand

set_option linter.style.header false

/-!
# Finite-broadening Born-Dyson Středa conductivity tensor

This module is the physical-normalization boundary for the finite-cutoff finite-`η` massive-Dirac
Středa surface response with measured-current and source directions indexed by `Fin 2`. The
upstream Středa layer owns the pair-indexed pointwise trace and polar momentum integration; this layer
attaches the common static Bastin/Středa conductivity prefactor and physical two-dimensional
momentum-measure normalization exactly once and packages the ordered components in the canonical
`ConductivityTensor (Fin 2)` representation.

The regulated disk integral uses nonnegative disorder strength and cutoff; ladder regularity is a separate condition for interpreting
the solved vertex coefficients as the physical fixed point. No disorder, broadening, ultraviolet,
thermodynamic, or simultaneous limit is taken, and the candidate is not identified with an exact
disorder average.
-/

namespace QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson

noncomputable section

open QuantumTheory.Transport

/-- Physically normalized finite-cutoff finite-`η` Středa surface conductivity tensor. The upstream
angle integral already supplies the angular measure, so the combined Středa conductivity
normalization is attached without an additional `2π` factor. -/
def surfaceTensor
    (e v m probeEnergy broadening disorderStrength hbar pMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    ConductivityTensor (Fin 2) where
  component := fun measured source =>
    ((bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℝ) : ℂ) *
      momentumIntegral
        measured source e v m probeEnergy broadening disorderStrength hbar pMax
        hbroadening hdisorder hpMax

end

end QuantumTheory.Models.MassiveDirac.FiniteCutoffBornDyson
