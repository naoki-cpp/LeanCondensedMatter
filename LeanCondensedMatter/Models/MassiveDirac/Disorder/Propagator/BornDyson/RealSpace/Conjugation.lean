import LeanCondensedMatter.Transport.Analysis.RadialFourier
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.RealSpace.ScalarGreenFunction
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Propagator.BornDyson.DysonShift
import Mathlib.Analysis.Calculus.Deriv.Star

set_option linter.style.header false

/-!
# Conjugation of the radial Born–Dyson scalar Green function

At finite broadening and cutoff, the advanced and retarded denominators
are conjugates. The radial Fourier transform preserves this relation,
as does differentiation in the real radial coordinate.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport
open scoped ComplexConjugate

/-- The advanced scalar Green function is exactly the complex conjugate
of its retarded partner at every finite cutoff. In particular this statement
includes the momentum measure and the cutoff-dependent self-energy at the
*same* cutoff, rather than freezing spectral parameters. -/
theorem finiteCutoffBornDysonScalarGreenFunction_conj
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    conj (finiteCutoffBornDysonScalarGreenFunction
      .retarded v m probeEnergy broadening disorderStrength hbar pMax radius) =
    finiteCutoffBornDysonScalarGreenFunction
      .advanced v m probeEnergy broadening disorderStrength hbar pMax radius := by
  have _hD (s : SpectralSide) (p : ℝ) := finiteCutoffContinuumBornDysonDenominator_ne_zero
    s v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening hdisorder hpMax
  simp only [finiteCutoffBornDysonScalarGreenFunction, bornDysonScalarGreenFunction,
    dite_eq_left hbroadening, dite_eq_left hdisorder, dite_eq_left hpMax]
  apply radialFourierTransform_conj
  intro p
  rw [Complex.conj_inv]
  have hden := star_finiteCutoffContinuumBornDysonDenominator
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax hbroadening
  change conj (finiteCutoffContinuumBornDysonDenominator
    .retarded v m p 0 probeEnergy broadening disorderStrength hbar pMax) =
    finiteCutoffContinuumBornDysonDenominator
      .advanced v m p 0 probeEnergy broadening disorderStrength hbar pMax at hden
  rw [hden]

/-- The advanced and retarded scalar radial derivatives are also conjugate.
The domain variable is real, so conjugation is a linear operation over the
domain field: this is *not* complex differentiation of a nonholomorphic
conjugate function. -/
theorem finiteCutoffBornDysonScalarGreenFunction_deriv_conj
    (v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax radius : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    deriv (fun r : ℝ =>
      finiteCutoffBornDysonScalarGreenFunction
        .advanced v m probeEnergy broadening disorderStrength hbar pMax r) radius =
    conj (deriv (fun r : ℝ =>
      finiteCutoffBornDysonScalarGreenFunction
        .retarded v m probeEnergy broadening disorderStrength hbar pMax r) radius) := by
  have hfun :
      (fun r : ℝ =>
        finiteCutoffBornDysonScalarGreenFunction
          .advanced v m probeEnergy broadening disorderStrength hbar pMax r) =
      (fun r : ℝ => star (finiteCutoffBornDysonScalarGreenFunction
          .retarded v m probeEnergy broadening disorderStrength hbar pMax r)) := by
    funext r
    exact (finiteCutoffBornDysonScalarGreenFunction_conj
      v m probeEnergy broadening disorderStrength hbar pMax r hbroadening hdisorder hpMax).symm
  have hd := differentiableAt_finiteCutoffBornDysonScalarGreenFunction
    .retarded v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  rw [hfun]
  exact hd.hasDerivAt.star.deriv


/-- The radial Pauli-x retarded/advanced Green components are
**anti**-conjugates at the *same signed real-space radius*.
The minus sign is the parity of the first Fourier harmonic.
This is an exact physical Born-Dyson identity at finite regulator. -/
theorem finiteCutoffContinuumBornDysonRadialGreenPauli_x_conj_eq_neg_advanced
    (v m probeEnergy broadening disorderStrength hbar pMax radius : ℝ)
    [NeZero hbar] (hbroadening : broadening ≠ 0)
    (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    conj (finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .x
      .retarded v m probeEnergy broadening disorderStrength hbar pMax radius) =
      -finiteCutoffContinuumBornDysonRadialGreenPauliCoefficient .x
        .advanced v m probeEnergy broadening disorderStrength hbar pMax radius := by
  have _hd (s : SpectralSide) := differentiableAt_finiteCutoffBornDysonScalarGreenFunction
    s v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax
  have hx s := (bornDysonRadialGreenCoefficients_eq_scalarGreenFunction
    s v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax).2.2
  rw [hx .retarded, hx .advanced]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  rw [← finiteCutoffBornDysonScalarGreenFunction_deriv_conj
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
  ring

end

end QuantumTheory.Models.MassiveDirac
