import LeanCondensedMatter.QuantumTheory.PlanckConstant
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.RadialMoments
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.NonCrossingDecomposition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Gaussian crossed Hall benchmark identities

These closed-form algebraic identities express the Ado et al., EPL 111, 37004
(2015) massive-Dirac Hall benchmark in terms of its non-crossing, crossed X,
and intrinsic/side-jump/skew parts. They are independent of the finite-cutoff
regulated X/Psi real-space integrals and do not prove any regulator limit.

**Source notation caveat:** in the arXiv v3 PDF of Ado et al., Eq. (18)
appears without the factor `m` in the skew numerator. The expression below
is the one *algebraically implied* by the preceding Eq. (12c) and Eq. (17),
including that factor. It is odd under reversal of the Dirac mass, as
expected for the Hall response. This module therefore does not assert
literal transcription of the displayed Eq. (18) as printed.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport BesselSecondKind BesselRadialMoments
open MeasureTheory
open scoped Interval

/-- The exact closed-form crossed correction required to turn the proved non-crossing Ado result
into the full Gaussian-disorder Ado benchmark.

This is an algebraic *target identity*, not an evaluation of either crossed trace integral:
the finite-regulator `X` and `Psi` kernels still require their own analytical limits. The
correction on the left is the required sum of those contributions after taking those limits.
In particular, the statement does not assert `Psi = 0` or identify an unevaluated crossed
integral with this expression. -/
theorem nonCrossingHallConductivity_add_gaussianCrossedTarget_eq_gaussianBenchmark
    (e hbar m probeEnergy : ℝ) :
    nonCrossingHallConductivity e hbar m probeEnergy +
        (4 * e ^ 2 / planckConstantFromReduced hbar) *
          (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) =
      -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  unfold nonCrossingHallConductivity
  ring


/-- The full Gaussian skew-scattering benchmark **inferred from** Ado et al., EPL 111,
37004 (2015), Eqs. (12c) and (17): the non-crossing skew term plus the crossed X target.
The derived numerator contains `m`; see the source-notation caveat above. The Psi contribution vanishes
only at the evaluated massive-Dirac benchmark level.

This is an algebraic identity between the quoted closed expressions.
In particular, it does **not** establish that the regulated X/Psi
real-space integrals converge to those expressions. -/
theorem adoEq18SkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    (e hbar m probeEnergy : ℝ) (hprobe : probeEnergy ≠ 0) :
    (e ^ 2 / planckConstantFromReduced hbar) *
        (m * (probeEnergy ^ 2 - m ^ 2) * (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) =
      -(e ^ 2 / planckConstantFromReduced hbar) *
          (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) +
        (4 * e ^ 2 / planckConstantFromReduced hbar) *
          (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  have hden : probeEnergy ^ 2 + 3 * m ^ 2 ≠ 0 := by
    have hsq : 0 < probeEnergy ^ 2 := sq_pos_of_ne_zero hprobe
    nlinarith [sq_nonneg m]
  field_simp [hprobe, hden]
  ring

/-- In the strict metallic regime with nonzero mass and charge, adding the
closed X target reverses the sign of the non-crossing skew benchmark
(Ado et al., Fig. 4 and Eqs. (12c), (17)). This statement concerns skew
scattering, not the total Hall conductivity or a regulated integral. -/
theorem adoNonCrossingSkew_mul_fullSkew_neg
    (e hbar m probeEnergy : ℝ) (he : e ≠ 0) (hhbar : 0 < hbar)
    (hm : m ≠ 0) (hmetal : |m| < probeEnergy) :
    let nonCrossing := -(e ^ 2 / planckConstantFromReduced hbar) *
      (3 * m * (probeEnergy ^ 2 - m ^ 2) ^ 2 /
        (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))
    let crossed := (4 * e ^ 2 / planckConstantFromReduced hbar) *
      (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)
    nonCrossing * (nonCrossing + crossed) < 0 := by
  have hp : 0 < probeEnergy := lt_of_le_of_lt (abs_nonneg m) hmetal
  have hgap : 0 < probeEnergy ^ 2 - m ^ 2 := by nlinarith [sq_abs m, abs_nonneg m]
  dsimp only
  rw [← adoEq18SkewBenchmark_eq_nonCrossingSkew_add_crossedTarget e hbar m probeEnergy hp.ne']
  unfold planckConstantFromReduced
  field_simp
  rw [mul_zero, neg_lt_zero]
  positivity

/-- The full Gaussian-disorder Hall *benchmark* is the Ado intrinsic
Eq. (12a) plus side-jump Eq. (12b) plus full skew Eq. (18) sum.

This combines algebraic benchmark identities, not the unproved
regulated-X/Psi-integral evaluation or an independent microscopic
side-jump scattering derivation. -/
theorem intrinsic_sideJumpType_adoEq18SkewBenchmark_sum_eq_gaussianBenchmark
    (e hbar m probeEnergy : ℝ) (hhbar : hbar ≠ 0)
    (hprobe : probeEnergy ≠ 0) :
    intrinsicHallConductivity e hbar m probeEnergy +
        (-(e ^ 2 / planckConstantFromReduced hbar) *
          (2 * m * (probeEnergy ^ 2 - m ^ 2) /
            (probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2)))) +
        (e ^ 2 / planckConstantFromReduced hbar) *
          (m * (probeEnergy ^ 2 - m ^ 2) *
            (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
            (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) =
      -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) := by
  rw [adoEq18SkewBenchmark_eq_nonCrossingSkew_add_crossedTarget
    e hbar m probeEnergy hprobe]
  rw [← nonCrossingHallConductivity_add_gaussianCrossedTarget_eq_gaussianBenchmark]
  rw [nonCrossingHallConductivity_eq_ado_eq12_sum e hbar m probeEnergy hhbar hprobe]
  exact (add_assoc _ _ _).symm

/-- The full Gaussian Hall benchmark is odd under mass reversal.

Unlike a bare transcription of the displayed arXiv-v3 Eq. (18), the
reconstructed mechanism sum obeys the expected mass-reversal parity. -/
theorem gaussianHallBenchmark_neg_mass
    (e hbar m probeEnergy : ℝ) :
    -(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * (-m) ^ 3 /
          (probeEnergy ^ 2 + 3 * (-m) ^ 2) ^ 2) =
      - (-(8 * e ^ 2 / planckConstantFromReduced hbar) *
        (probeEnergy * m ^ 3 /
          (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2)) := by
  ring

/-- The corrected skew-scattering benchmark inferred from Eqs. (12c) and (17)
is odd under mass reversal. -/
theorem adoEq18SkewBenchmark_neg_mass
    (e hbar m probeEnergy : ℝ) :
    (e ^ 2 / planckConstantFromReduced hbar) *
        ((-m) * (probeEnergy ^ 2 - (-m) ^ 2) *
          (5 * probeEnergy ^ 2 + 3 * (-m) ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * (-m) ^ 2) ^ 2)) =
      - ((e ^ 2 / planckConstantFromReduced hbar) *
        (m * (probeEnergy ^ 2 - m ^ 2) *
          (5 * probeEnergy ^ 2 + 3 * m ^ 2) /
          (2 * probeEnergy * (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2))) := by
  ring


/-- The **reference Bessel integral** underlying Ado et al. Eq. (16a)
reproduces the closed crossed-X benchmark Eq. (17).

This consumes the formally proved J₁²/r moment and requires only the
*explicit* first/second-kind Bessel Wronskian relation. It does **not**
assert that the model's cutoff-dependent Born-Dyson crossed-X integral
has this Bessel representation, or justify its regulator limits. Those
physical bridge theorems are separate obligations. -/
theorem adoCrossedXBesselReference_tendsto_benchmark
    (Y0 Y1 : ℝ → ℂ) (hW : RealWronskianCondition Y0 Y1)
    (e hbar m probeEnergy : ℝ) :
    Filter.Tendsto
      (fun R : ℝ =>
        (((Real.pi : ℝ) : ℂ)) *
          (((4 * e ^ 2 / planckConstantFromReduced hbar) *
            (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
              (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) *
          (∫ r in (0 : ℝ)..R,
            Complex.besselJ 1 (r : ℂ) ^ 2 *
              (Complex.besselJ 1 (r : ℂ) * Y0 r -
                Complex.besselJ 0 (r : ℂ) * Y1 r)))
      Filter.atTop (nhds
        ((((4 * e ^ 2 / planckConstantFromReduced hbar) *
            (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
              (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ))) := by
  let factor : ℂ :=
    (((4 * e ^ 2 / planckConstantFromReduced hbar) *
      (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
        (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ)
  have hpiReal : Real.pi * (1 / Real.pi) = 1 := by
    field_simp [Real.pi_ne_zero]
  have hpi : (((Real.pi : ℝ) : ℂ)) * (((1 / Real.pi : ℝ) : ℂ)) = 1 := by
    exact_mod_cast hpiReal
  have hfactor :
      (((Real.pi : ℝ) : ℂ)) * factor * (((1 / Real.pi : ℝ) : ℂ)) =
        factor := by
    calc
      _ = factor * ((((Real.pi : ℝ) : ℂ)) * (((1 / Real.pi : ℝ) : ℂ))) := by ring
      _ = factor := by rw [hpi]; ring
  have hlimit :=
    (tendsto_integral_wronskianBesselIntegrand_one_div_pi Y0 Y1 hW).const_mul
      ((((Real.pi : ℝ) : ℂ)) * factor)
  change Filter.Tendsto
    (fun R : ℝ => (((Real.pi : ℝ) : ℂ)) * factor *
      (∫ r in (0 : ℝ)..R,
        Complex.besselJ 1 (r : ℂ) ^ 2 *
          (Complex.besselJ 1 (r : ℂ) * Y0 r -
            Complex.besselJ 0 (r : ℂ) * Y1 r)))
    Filter.atTop (nhds factor)
  simpa only [hfactor] using hlimit


/-- The finite-radius Ado X **reference** Bessel integral for the
concrete, everywhere-convergent DLMF Y₀/Y₁ series has the closed
endpoint expression, with no abstract Wronskian premise.

This is a reference moment theorem. It makes no claim about the
finite-cutoff physical Born-Dyson Green/current blocks. -/
theorem adoCrossedXConcreteBesselReference_integral_eq_endpoints (R : ℝ) :
    (∫ r in (0 : ℝ)..R,
      Complex.besselJ 1 (r : ℂ) ^ 2 *
        (Complex.besselJ 1 (r : ℂ) * besselY0Series (r : ℂ) -
          Complex.besselJ 0 (r : ℂ) * besselY1Series (r : ℂ))) =
      (((2 / Real.pi : ℝ) : ℂ)) *
        ((1 - (Complex.besselJ 0 (R : ℂ) ^ 2 +
            Complex.besselJ 1 (R : ℂ) ^ 2)) / 2) := by
  exact integral_wronskianBesselIntegrand_eq_endpoints
    (fun r : ℝ => besselY0Series (r : ℂ))
    (fun r : ℝ => besselY1Series (r : ℂ))
    realWronskianCondition_concreteSeries R

/-- The Ado crossed-X **reference** Eq. (17) benchmark for Mathlib J
and the concrete convergent Y₀/Y₁ series. Their analytic Wronskian supplies
the required special-function identity.

The benchmark is independent of the regulated physical crossed conductivity
`finiteCutoffContinuumBornDysonGaussianCrossedOrderedXYConductivity .x`.
Identifying the two requires a separate theorem on the current block and
UV/real-space cutoff, broadening, and disorder limits. -/
theorem adoCrossedXConcreteBesselReference_tendsto_benchmark
    (e hbar m probeEnergy : ℝ) :
    Filter.Tendsto
      (fun R : ℝ =>
        (((Real.pi : ℝ) : ℂ)) *
          (((4 * e ^ 2 / planckConstantFromReduced hbar) *
            (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
              (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ) *
          (∫ r in (0 : ℝ)..R,
            Complex.besselJ 1 (r : ℂ) ^ 2 *
              (Complex.besselJ 1 (r : ℂ) * besselY0Series (r : ℂ) -
                Complex.besselJ 0 (r : ℂ) * besselY1Series (r : ℂ))))
      Filter.atTop (nhds
        ((((4 * e ^ 2 / planckConstantFromReduced hbar) *
            (probeEnergy * m * (probeEnergy ^ 2 - m ^ 2) /
              (probeEnergy ^ 2 + 3 * m ^ 2) ^ 2) : ℝ) : ℂ))) := by
  exact adoCrossedXBesselReference_tendsto_benchmark
    (fun r : ℝ => besselY0Series (r : ℂ))
    (fun r : ℝ => besselY1Series (r : ℂ))
    realWronskianCondition_concreteSeries e hbar m probeEnergy

end

end QuantumTheory.Models.MassiveDirac
