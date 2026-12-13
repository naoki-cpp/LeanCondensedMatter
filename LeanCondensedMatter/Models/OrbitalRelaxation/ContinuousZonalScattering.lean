import LeanCondensedMatter.Models.OrbitalRelaxation.SphereMoments
import LeanCondensedMatter.Models.OrbitalRelaxation.OctahedralScattering
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Continuous polar-angle scattering integrals

For a fixed incoming north-pole direction, a rotation-invariant differential
scattering rate has the form `W(cos θ)`. The normalized spherical-coordinate
measure reduces to `dμ / 2`, where `μ = cos θ ∈ [-1, 1]`.
We prove this change of variables against the already formalized 2D sphere
average and then derive the Legendre-weighted polar collision rates.

These theorems address the *zonal integral at a reference direction*. They
do not establish the all-directions Funk–Hecke eigenfunction theorem or an
SO(3)-equivariant scattering operator, nor do they derive a microscopic
second-order kinetic closure.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open SphericalMoments

open MeasureTheory
open scoped Interval

/-- Normalized polar-angle integral after `μ = cos θ`. -/
noncomputable def polarCosineAverage (f : ℝ → ℝ) : ℝ :=
  (∫ μ in (-1 : ℝ)..1, f μ) / 2

/-- The polar-angle reduction is genuinely the existing normalized continuous
spherical-coordinate average, for continuous functions of `k_z`. -/
theorem sphericalAverage_zonal (f : ℝ → ℝ) (hf : Continuous f) :
    sphericalAverage 1 (fun k => f (k 2)) = polarCosineAverage f := by
  unfold sphericalAverage polarCosineAverage
  have hφ (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        f ((sphericalMomentum 1 θ φ) 2)) =
        (2 * Real.pi) * f (Real.cos θ) := by
    simp [sphericalMomentum, intervalIntegral.integral_const]
  simp_rw [hφ]
  have hpoint (θ : ℝ) :
      ((2 * Real.pi) * f (Real.cos θ)) * Real.sin θ =
        (-2 * Real.pi) * (f (Real.cos θ) * (-Real.sin θ)) := by ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_const_mul]
  have hsubst :
      (∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * (-Real.sin θ)) =
        ∫ μ in (1 : ℝ)..(-1), f μ := by
    have hs := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi)
      (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := f)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn) hf
    simpa only [Function.comp_apply, Real.cos_zero, Real.cos_pi] using hs
  rw [hsubst, intervalIntegral.integral_symm]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Legendre-weighted continuous degree-two loss rate at the north pole.
The integral is normalized by `1/(4π)` in the original sphere chart. -/
noncomputable def continuousDegreeTwoRate (W : ℝ → ℝ) : ℝ :=
  polarCosineAverage (fun μ => W μ * (1 - legendreP2 μ))

/-- Continuous degree-one (transport) rate at the same reference pole. -/
noncomputable def continuousMomentumRate (W : ℝ → ℝ) : ℝ :=
  polarCosineAverage (fun μ => W μ * (1 - μ))

/-- Gain-minus-loss operator on zonal observables evaluated at the reference
incoming direction `+e_z`. This is not yet an operator on *all* incoming
directions. -/
noncomputable def continuousZonalCollisionAtNorth (W f : ℝ → ℝ) : ℝ :=
  polarCosineAverage (fun μ => W μ * (f μ - f 1))

/-- At the reference pole, the degree-two Legendre profile loses amplitude
with the explicitly integrated degree-two rate, for any kernel `W`. -/
theorem continuousZonalCollisionAtNorth_P2 (W : ℝ → ℝ) :
    continuousZonalCollisionAtNorth W legendreP2 =
      -continuousDegreeTwoRate W := by
  unfold continuousZonalCollisionAtNorth continuousDegreeTwoRate
  have hp : legendreP2 1 = 1 := by norm_num [legendreP2]
  rw [hp]
  have hpoint (μ : ℝ) :
      W μ * (legendreP2 μ - 1) =
        -(W μ * (1 - legendreP2 μ)) := by ring
  simp_rw [hpoint]
  unfold polarCosineAverage
  rw [intervalIntegral.integral_neg]
  ring

/-- The same degree-two loss rate is a genuine continuous spherical-coordinate
integral, rather than the six-direction cubature. -/
theorem continuousDegreeTwoRate_eq_sphericalAverage (W : ℝ → ℝ)
    (hW : Continuous W) :
    continuousDegreeTwoRate W =
      sphericalAverage 1 (fun q => W (q 2) * (1 - legendreP2 (q 2))) := by
  have hP : Continuous legendreP2 := by
    change Continuous (fun μ : ℝ => (3 * μ ^ 2 - 1) / 2)
    fun_prop
  unfold continuousDegreeTwoRate
  symm
  exact sphericalAverage_zonal
    (fun μ : ℝ => W μ * (1 - legendreP2 μ))
    (hW.mul (continuous_const.sub hP))

/-- For the angular-rate interpretation of the factor in Sohn, Lee & Lee,
PRL 132, 246301 (2024), Eq. (4), the ratio is independent of scattering
strength at fixed profile. Physical kernels use positive scaling and rates;
the algebraic identity only needs a nonzero scale. -/
theorem scatteringRatio_zonal_scale (W : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0) :
    scatteringRatio (continuousMomentumRate (fun μ => s * W μ))
      (continuousDegreeTwoRate (fun μ => s * W μ)) =
    scatteringRatio (continuousMomentumRate W) (continuousDegreeTwoRate W) := by
  simp only [scatteringRatio_eq, continuousMomentumRate, continuousDegreeTwoRate,
    polarCosineAverage, mul_assoc, intervalIntegral.integral_const_mul, mul_div_assoc s _ 2]
  exact mul_div_mul_left _ _ hs

/-- Inversion-even zonal profile, nonconstant for `c ≠ 0`. -/
def quadraticZonalKernel (a c μ : ℝ) : ℝ := a + c * μ ^ 2

theorem quadraticZonalKernel_nonneg (a c μ : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 ≤ quadraticZonalKernel a c μ := by
  unfold quadraticZonalKernel
  positivity

/-- The degree-one transport rate samples a different angular moment
than the degree-two rate, even for an inversion-symmetric profile. -/
theorem quadraticZonal_momentumRate (a c : ℝ) :
    continuousMomentumRate (quadraticZonalKernel a c) = a + c / 3 := by
  have hp (μ : ℝ) : quadraticZonalKernel a c μ * (1 - μ) =
      (a + c * μ ^ 2) - (a * μ + c * μ ^ 3) := by
    unfold quadraticZonalKernel
    ring
  unfold continuousMomentumRate polarCosineAverage
  simp_rw [hp]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow,
    intervalIntegral.integral_const_mul a (fun x : ℝ => x), integral_id]
  ring

/-- Exact Legendre `l=2` rate for the continuous scattering
cross-section `W(μ)=a+cμ²`. -/
theorem quadraticZonal_degreeTwoRate (a c : ℝ) :
    continuousDegreeTwoRate (quadraticZonalKernel a c) = a + c / 5 := by
  have hp (μ : ℝ) :
      quadraticZonalKernel a c μ * (1 - legendreP2 μ) =
        (3 * a / 2) + (3 * (c - a) / 2) * μ ^ 2 -
          (3 * c / 2) * μ ^ 4 := by
    unfold quadraticZonalKernel legendreP2
    ring
  unfold continuousDegreeTwoRate polarCosineAverage
  simp_rw [hp]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
  ring

theorem quadraticZonal_degreeTwoRate_pos (a c : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) :
    0 < continuousDegreeTwoRate (quadraticZonalKernel a c) := by
  rw [quadraticZonal_degreeTwoRate]
  positivity

/-- For nonnegative coefficients, the pure quadratic and constant profiles
give the lower and upper bounds, respectively, on `τₘ / τ₂`. -/
theorem quadraticZonal_scatteringRatio_mem_Icc (a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < a + c) :
    scatteringRatio (continuousMomentumRate (quadraticZonalKernel a c))
      (continuousDegreeTwoRate (quadraticZonalKernel a c)) ∈ Set.Icc (3 / 5 : ℝ) 1 := by
  have h₁ : 0 < a + c / 3 := by linarith
  rw [scatteringRatio_eq, quadraticZonal_momentumRate, quadraticZonal_degreeTwoRate,
    Set.mem_Icc, le_div_iff₀ h₁, div_le_iff₀ h₁]
  constructor <;> linarith

end QuantumTheory.Models.OrbitalRelaxation
