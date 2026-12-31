import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.ExplicitMoments
import LeanCondensedMatter.Models.MassiveDirac.Streda.GaussianCrossed.MasslessX

set_option linter.style.header false

/-!
# Physically normalized Gaussian crossed Hall contribution

For the regulated counterpart of [Ado et al., Eqs. (13)–(15)](https://arxiv.org/pdf/1504.03658#page=4),
the upstream Fourier blocks already contain `d²p/(2πℏ)²`, and the real-space integral
already carries both disorder correlators. Restore only the two charge-current factors
`(e v)²` and the trace prefactor `ℏ/(2π)`. Neither the leading-order current replacement
in Eq. (14) nor the clean propagator in Eq. (15) is a finite-regulator identity.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport

/-- Physically normalized finite-cutoff finite-broadening ordered-`xy` Gaussian crossed
conductivity contribution.

The two crossed current blocks are built from dimensionless Pauli current vertices upstream, so the
physical current scale contributes `(e v)²`. Their Fourier transforms already contain the physical
momentum measure, hence only `bastinStredaTraceConductivityPrefactor` is attached here. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
    (diagram : GaussianCrossedDiagram)
    (e v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) : ℂ :=
  (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
    finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral
      diagram v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax

/-- The physically normalized crossed Hall contribution reduces to the radial
antisymmetric source-pair trace at finite momentum and real-space cutoffs.
The existing Fourier measures remain inside the radial trace tensor, while
the two disorder correlators and the trace-only Bastin prefactor occur once.
This does not evaluate the radial integral or assert a regulator limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    (diagram : GaussianCrossedDiagram)
    (e v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        diagram e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
                diagram v m probeEnergy broadening disorderStrength hbar pMax
                radius 0 1 -
              finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
                diagram v m probeEnergy broadening disorderStrength hbar pMax
                radius 1 0) / 2) := by
  unfold finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
    finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_eq_radial_antisymmetric_trace_of_regulated
    diagram v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  ring

private theorem intervalIntegrable_crossedXGeneratorRadialAmplitude
    (v m μ η g ℏ P R : ℝ) [NeZero ℏ] (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude
        v m μ η g ℏ P r hη hg hP) MeasureTheory.volume 0 R := by
  apply (intervalIntegrable_gaussianCrossed_antisymmetric .x v m μ η g ℏ P R hη hg hP).congr
  intro r _
  dsimp only
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_generator_amplitude
    v m μ η g ℏ P r (NeZero.ne ℏ) hη hg hP, mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0)]

private theorem intervalIntegrable_crossedXRetardedGeneratorRadialAmplitude
    (v m μ η g ℏ P R : ℝ) [NeZero ℏ] (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedXRetardedGeneratorRadialAmplitude
        v m μ η g ℏ P r hη hg hP) MeasureTheory.volume 0 R := by
  simp_rw [← fun r => finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude_eq_retarded
    v m μ η g ℏ P r hη hg hP]
  exact intervalIntegrable_crossedXGeneratorRadialAmplitude v m μ η g ℏ P R hη hg hP

private theorem intervalIntegrable_crossedXFourierMomentKernel
    (v m μ η g ℏ P R : ℝ) [NeZero ℏ] (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedXFourierMomentKernel
        v m μ η g ℏ P r hη hg hP) MeasureTheory.volume 0 R := by
  simp_rw [← fun r => finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_explicit_k0_k1_k2_moments
    v m μ η g ℏ P r hη hg hP]
  exact intervalIntegrable_gaussianCrossed_antisymmetric .x v m μ η g ℏ P R hη hg hP

private theorem intervalIntegrable_crossedPsiFourierMomentKernel
    (v m μ η g ℏ P R : ℝ) [NeZero ℏ] (hη : η ≠ 0) (hg : 0 ≤ g) (hP : 0 ≤ P) :
    IntervalIntegrable (fun r : ℝ => (r : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedPsiFourierMomentKernel
        v m μ η g ℏ P r hη hg hP) MeasureTheory.volume 0 R := by
  simp_rw [← fun r => finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_explicit_k0_k1_k2_moments
    v m μ η g ℏ P r hη hg hP]
  exact intervalIntegrable_gaussianCrossed_antisymmetric .psi v m μ η g ℏ P R hη hg hP

/-- The regulated physical X Hall conductivity is the radial integral of the
three independent transverse-current Pauli minors. The retarded/advanced
Green blocks retain their signed radial arguments, and each Fourier block
already carries its own physical momentum measure. No regulator limit or
closed X value is asserted. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_transverse_radial_integral
    (e v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let kernel (radius : ℝ) := (radius : ℂ) *
        (let Jx := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            0 v m probeEnergy broadening disorderStrength hbar pMax radius
         let Jy := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            1 v m probeEnergy broadening disorderStrength hbar pMax radius
         let GR := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
            .retarded v m probeEnergy broadening disorderStrength hbar pMax (-radius)
         let GA := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
            .advanced v m probeEnergy broadening disorderStrength hbar pMax (-radius)
         let a := InternalSpace.pauliScalarCoefficient Jx
         let b := InternalSpace.pauliScalarCoefficient GR
         let c := InternalSpace.pauliScalarCoefficient Jy
         let d := InternalSpace.pauliScalarCoefficient GA
         let u := InternalSpace.pauliVectorCoefficient Jx
         let vr := InternalSpace.pauliVectorCoefficient GR
         let w := InternalSpace.pauliVectorCoefficient Jy
         let va := InternalSpace.pauliVectorCoefficient GA
         2 * Complex.I *
           ((a * w .y - c * u .y) * (vr .x * va .z - vr .z * va .x) +
             (b * va .z - d * vr .z) * (w .y * u .x + (u .y) ^ 2) +
             (d * vr .x - b * va .x) * (w .y * u .z - u .y * w .z)))
    have heq (radius : ℝ) : (radius : ℂ) *
        ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
            .x v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
          finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
            .x v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2) =
        kernel radius := by
      rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_transverse_minors
        v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
      dsimp only [kernel]
      ring
    have _hi : IntervalIntegrable kernel MeasureTheory.volume 0 rMax :=
      (intervalIntegrable_gaussianCrossed_antisymmetric .x v m probeEnergy broadening
        disorderStrength hbar pMax rMax hbroadening hdisorder hpMax).congr (fun r _ => heq r)
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax, kernel radius := by
  intro kernel heq hi
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    .x e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  refine congrArg (fun z : ℂ => _ * z) ?_
  exact intervalIntegral.integral_congr fun r _ => heq r

/-- The physically normalized finite-regulator X conductivity, after
eliminating all three retarded/advanced Green Pauli minors in favor of
the **two common scalar Green generators and their first derivatives**.
This keeps the crossed-current Pauli channels, both Born impurity
correlators, the real-space Jacobian, and exactly the original
trace-only Bastin/current normalization.

This is an exact finite-momentum/finite-radius/finite-broadening
evaluation *boundary*. The final radial integral is not evaluated here. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_generator_radial_integral
    (e v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude (_hbar_ne := ⟨hhbar⟩)
              v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax := by
  letI : NeZero hbar := ⟨hhbar⟩
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    .x e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  refine congrArg (fun z : ℂ => _ * z) ?_
  apply intervalIntegral.integral_congr
  intro radius _
  dsimp only
  rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_generator_amplitude
    v m probeEnergy broadening disorderStrength hbar pMax radius
    hhbar hbroadening hdisorder hpMax]
  ring

/-- At *any finite regulator* the physically normalized Gaussian crossed
X Hall conductivity vanishes at zero Dirac mass, even for positive Born
scalar disorder strength. The proof uses the actual Born-Dyson effective
mass and two current-Pauli zero-mass selection rules, rather than the
weak-disorder closed Ado benchmark.

This exact massless statement is not an evaluation of the massive-metal
X integral or its ultraviolet/broadening limits. -/
@[simp] theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_zero_mass
    (e v probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
      .x e v 0 probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax = 0 := by
  letI : NeZero hbar := ⟨hhbar⟩
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_generator_radial_integral
    e v 0 probeEnergy broadening disorderStrength hbar pMax rMax
    hhbar hbroadening hdisorder hpMax]
  have hzero : (fun radius : ℝ => (radius : ℂ) *
      finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude
        v 0 probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax) =
      fun _ => 0 := by
    funext radius
    rw [finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude_zero_mass,
      mul_zero]
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

/-- The complete, physically normalized finite-regulator X Hall
conductivity is a radial integral depending on **one causal scalar
Born-Dyson Fourier generator and its real-space derivative**, together
with the explicitly retained effective spectral centers and crossed
current blocks. The advanced generator is its complex conjugate.

This is the precise real-space boundary immediately preceding any
Hankel/Bessel representation; neither the UV limit nor the radial
integral is evaluated. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_retardedGenerator_radial_integral
    (e v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hhbar : hbar ≠ 0)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            finiteCutoffContinuumBornDysonGaussianCrossedXRetardedGeneratorRadialAmplitude (_hbar_ne := ⟨hhbar⟩)
              v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax := by
  letI : NeZero hbar := ⟨hhbar⟩
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_generator_radial_integral
    e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hhbar hbroadening hdisorder hpMax]
  simp_rw [fun radius => finiteCutoffContinuumBornDysonGaussianCrossedXGeneratorRadialAmplitude_eq_retarded
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]

/-- The regulated physical X Hall radial integrand is expressed solely in the
canonical K0/K1/K2 momentum moments, with the remaining retarded/advanced
Green scalar and z coefficients, transverse source-x current, and diagonal
source-y current all expanded. The signed Green radius and one Fourier
measure per real-space block remain explicit. No real-space integration or
regulator limit is asserted. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_x_eq_explicit_k0_k1_k2_moments_integral
    (e v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            (finiteCutoffContinuumBornDysonGaussianCrossedXFourierMomentKernel
              v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax) := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    .x e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  simp_rw [fun radius => finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_x_antisymmetric_eq_explicit_k0_k1_k2_moments
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]

/-- The regulated physical Psi Hall contribution is the finite-radius integral
of its transverse-current-reduced antisymmetric Pauli amplitude and its
complex-conjugate partner. This is a substitution into the canonical
diagram-indexed conductivity boundary, not a claim of Psi cancellation or
of convergence after removing either cutoff. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_eq_transverse_radial_integral
    (e v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let kernel (radius : ℝ) := (radius : ℂ) *
        (let Jx := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            0 v m probeEnergy broadening disorderStrength hbar pMax radius
         let Jy := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            1 v m probeEnergy broadening disorderStrength hbar pMax radius
         let GR := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
            .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
         let a := InternalSpace.pauliScalarCoefficient Jx
         let b := InternalSpace.pauliScalarCoefficient GR
         let c := InternalSpace.pauliScalarCoefficient Jy
         let gx := InternalSpace.pauliVectorCoefficient GR .x
         let gz := InternalSpace.pauliVectorCoefficient GR .z
         let u := InternalSpace.pauliVectorCoefficient Jx
         let w := InternalSpace.pauliVectorCoefficient Jy
         let amplitude := 8 * Complex.I * gz *
            (gx * (a * w .y - c * u .y) -
              b * ((u .y) ^ 2 + u .x * w .y))
         (amplitude + (starRingEnd ℂ) amplitude) / 2)
    have heq (radius : ℝ) : (radius : ℂ) *
        ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
            .psi v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
          finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
            .psi v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2) =
        kernel radius := by
      rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_transverse_minors
        v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
    have _hi : IntervalIntegrable kernel MeasureTheory.volume 0 rMax :=
      (intervalIntegrable_gaussianCrossed_antisymmetric .psi v m probeEnergy broadening
        disorderStrength hbar pMax rMax hbroadening hdisorder hpMax).congr (fun r _ => heq r)
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax, kernel radius := by
  intro kernel heq hi
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  refine congrArg (fun z : ℂ => _ * z) ?_
  exact intervalIntegral.integral_congr fun r _ => heq r

/-- The physically normalized regulated Psi crossed Hall conductivity is
the radial integral of a *real-valued* minor kernel. In contrast to the
conjugate-symmetrized amplitude representation, the integrand uses only
the real and imaginary parts of two independent scalar products.
No cancellation, radial integration, or cutoff/broadening limit is asserted. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_eq_real_minor_radial_integral
    (e v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    let kernel (radius : ℝ) := (radius : ℂ) *
        (let Jx := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            0 v m probeEnergy broadening disorderStrength hbar pMax radius
         let Jy := finiteCutoffContinuumBornDysonGaussianCrossedRadialRealSpaceCurrentBlock
            1 v m probeEnergy broadening disorderStrength hbar pMax radius
         let GR := finiteCutoffContinuumBornDysonRadialRealSpaceGreenMatrix
            .retarded v m probeEnergy broadening disorderStrength hbar pMax radius
         let a := InternalSpace.pauliScalarCoefficient Jx
         let b := InternalSpace.pauliScalarCoefficient GR
         let c := InternalSpace.pauliScalarCoefficient Jy
         let gx := InternalSpace.pauliVectorCoefficient GR .x
         let gz := InternalSpace.pauliVectorCoefficient GR .z
         let u := InternalSpace.pauliVectorCoefficient Jx
         let w := InternalSpace.pauliVectorCoefficient Jy
         let minor := gx * (a * w .y - c * u .y) -
           b * ((u .y) ^ 2 + u .x * w .y)
         ((-8 * (gz.re * minor.im + gz.im * minor.re) : ℝ) : ℂ))
    have heq (radius : ℝ) : (radius : ℂ) *
        ((finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
            .psi v m probeEnergy broadening disorderStrength hbar pMax radius 0 1 -
          finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor
            .psi v m probeEnergy broadening disorderStrength hbar pMax radius 1 0) / 2) =
        kernel radius := by
      rw [finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_real_minor
        v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]
    have _hi : IntervalIntegrable kernel MeasureTheory.volume 0 rMax :=
      (intervalIntegrable_gaussianCrossed_antisymmetric .psi v m probeEnergy broadening
        disorderStrength hbar pMax rMax hbroadening hdisorder hpMax).congr (fun r _ => heq r)
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax, kernel radius := by
  intro kernel heq hi
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  refine congrArg (fun z : ℂ => _ * z) ?_
  exact intervalIntegral.integral_congr fun r _ => heq r

/-- The finite-regulator physical Psi Hall integrand is expressed entirely in
K0/K1/K2 radial momentum moments, including the retarded Green scalar/z
coefficients and source-x transverse current coefficient.
Each Fourier block retains its physical momentum measure. This is an exact
reduction, not a real-space radial evaluation or any regulator limit. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_eq_explicit_k0_k1_k2_moments_integral
    (e v m probeEnergy broadening disorderStrength hbar : ℝ) [_hbar_ne : NeZero hbar] (pMax rMax : ℝ)
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength)
    (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      (((bastinStredaTraceConductivityPrefactor hbar * (e * v) ^ 2 : ℝ) : ℂ)) *
        (((disorderStrength ^ 2 : ℝ) : ℂ)) * (((2 * Real.pi : ℝ) : ℂ)) *
        ∫ radius in (0 : ℝ)..rMax,
          (radius : ℂ) *
            (finiteCutoffContinuumBornDysonGaussianCrossedPsiFourierMomentKernel
              v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax) := by
  rw [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_eq_radial_antisymmetric_trace
    .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax
    hbroadening hdisorder hpMax]
  simp_rw [fun radius => finiteCutoffContinuumBornDysonGaussianCrossedRadialTraceTensor_psi_antisymmetric_eq_explicit_k0_k1_k2_moments
    v m probeEnergy broadening disorderStrength hbar pMax radius hbroadening hdisorder hpMax]

/-- The physically normalized finite-cutoff finite-broadening Gaussian crossed correction.

The two leading crossed topologies remain indexed upstream, but their physical response is exposed
through one additive boundary here. This keeps the `X` / `Psi` decomposition available for later
evaluation while giving downstream Hall consumers one object for the complete Gaussian crossed
correction. No crossed topology is absorbed into the non-crossing ladder by this definition. -/
noncomputable def finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal
    (e v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) : ℂ :=
  ∑ diagram : GaussianCrossedDiagram,
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
      diagram e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax

/-- The total regulated crossed correction is exactly the sum of its `X` and `Psi` topology
contributions. -/
theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal_eq_x_add_psi
    (e v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal
        e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax =
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .x e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax +
      finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
        .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax := by
  exact sum_gaussianCrossedDiagram _

/-- The regulated crossed conductivity vanishes identically when the Gaussian disorder strength is
zero because the two explicit crossed disorder correlators supply a factor `disorderStrength²`. -/
@[simp] theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_zero_disorder
    (diagram : GaussianCrossedDiagram)
    (e v m probeEnergy broadening hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hpMax : 0 ≤ pMax) :
  finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
      diagram e v m probeEnergy broadening 0 hbar pMax rMax hbroadening le_rfl hpMax = 0 := by
  simp [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity,
    finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral]

/-- The total regulated crossed correction vanishes at zero Gaussian disorder strength. -/
@[simp] theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal_zero_disorder
    (e v m probeEnergy broadening hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hpMax : 0 ≤ pMax) :
    finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal
      e v m probeEnergy broadening 0 hbar pMax rMax hbroadening le_rfl hpMax = 0 := by
  simp [finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivityTotal]

/-- The regulated `Psi` conductivity remains real because its trace-level Hermitian-conjugate
partner is included upstream and the remaining physical normalization is real. -/
@[simp] theorem finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity_psi_im
    (e v m probeEnergy broadening disorderStrength hbar pMax rMax : ℝ) [NeZero hbar]
    (hbroadening : broadening ≠ 0) (hdisorder : 0 ≤ disorderStrength) (hpMax : 0 ≤ pMax) :
    (finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
      .psi e v m probeEnergy broadening disorderStrength hbar pMax rMax hbroadening hdisorder hpMax).im = 0 := by
  unfold finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity
    finiteCutoffContinuumBornDysonGaussianCrossedWeightedRealSpaceIntegral
  simp only [Complex.mul_im, finiteCutoffContinuumBornDysonGaussianCrossedRealSpaceIntegral_psi_im,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero]

end

end QuantumTheory.Models.MassiveDirac
