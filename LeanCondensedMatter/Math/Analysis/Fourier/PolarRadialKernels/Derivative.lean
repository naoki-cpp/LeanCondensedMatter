import LeanCondensedMatter.Math.Analysis.Fourier.PolarRadialKernels.Core
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Differentiation of finite-cutoff radial Fourier integrals

The first-harmonic angular kernel is uniformly bounded by the angular
integration interval. This permits differentiation with respect to a signed
radial parameter through a **finite** radial integral for any
continuous complex radial weight. The interval endpoint and the Fourier scale are
arbitrary real parameters; no improper integral is differentiated.

The angular recurrences are the unnormalized Fourier versions of the standard
Bessel recurrences and derivative identities (NIST DLMF §10.6,
https://dlmf.nist.gov/10.6). The differentiation and estimates below use the
angular-integral identities directly, without depending on the Bessel series.
-/

namespace PolarRadialKernels

noncomputable section

open MeasureTheory
open scoped Interval

/-- A unit-bounded angular integrand has full-period integral norm at most `2π`. -/
private theorem norm_fullAngleIntegral_le (f : ℝ → ℂ)
    (hf : ∀ θ, ‖f θ‖ ≤ 1) :
    ‖∫ θ in (0 : ℝ)..(2 * Real.pi), f θ‖ ≤ 2 * Real.pi := by
  simpa only [one_mul, sub_zero,
    abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le)] using
    intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 2 * Real.pi) (C := (1 : ℝ))
      (f := f) (fun θ _ => hf θ)

/-- The zeroth full-angle Fourier harmonic has norm at most the
length `2π` of the angular interval, uniformly in the real argument.
This bound is used to control absolutely convergent spectral resolvent
*differences*, without any real-argument Bessel asymptotics. -/
theorem polarFourierZerothAngularKernel_norm_le (z : ℝ) :
    ‖polarFourierZerothAngularKernel z‖ ≤ 2 * Real.pi := by
  exact norm_fullAngleIntegral_le (polarFourierRadialPhase z)
    (fun θ => le_of_eq (norm_polarFourierRadialPhase z θ))

/-- The first angular Fourier harmonic is uniformly bounded by the
length of the full angular interval, independently of its argument. -/
theorem polarFourierFirstCosineAngularKernel_norm_le (z : ℝ) :
    ‖polarFourierFirstCosineAngularKernel z‖ ≤ 2 * Real.pi := by
  unfold polarFourierFirstCosineAngularKernel
  apply norm_fullAngleIntegral_le
  intro θ
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_polarFourierRadialPhase, one_mul]
  exact Real.abs_cos_le_one θ

/-- Differentiation of a continuously weighted, scaled kernel on a finite interval,
when its derivative is continuous and uniformly bounded. -/
private theorem hasDerivAt_integral_scaled_kernel
    (weight K K' : ℝ → ℂ) (hweight : Continuous weight)
    (hK' : Continuous K')
    (hderivK : ∀ z, HasDerivAt K (K' z) z)
    (C : ℝ) (hboundK : ∀ z, ‖K' z‖ ≤ C)
    (pMax scale radius : ℝ) :
    HasDerivAt
      (fun r : ℝ => ∫ p in (0 : ℝ)..pMax, weight p * K (p * r / scale))
      (∫ p in (0 : ℝ)..pMax,
        weight p * (((p / scale : ℝ) : ℂ) * K' (p * radius / scale))) radius := by
  let F : ℝ → ℝ → ℂ := fun r p => weight p * K (p * r / scale)
  let F' : ℝ → ℝ → ℂ := fun r p =>
    weight p * (((p / scale : ℝ) : ℂ) * K' (p * r / scale))
  let bound : ℝ → ℝ := fun p => (‖weight p‖ * |p / scale|) * C
  have hderiv (r p : ℝ) :
      HasDerivAt (fun t : ℝ => F t p) (F' r p) r := by
    have harg : HasDerivAt (fun t : ℝ => p * t / scale) (p / scale) r :=
      (hasDerivAt_const_mul (x := r) p).div_const scale
    have hchain : HasDerivAt (fun t : ℝ => K (p * t / scale))
        ((p / scale) • K' (p * r / scale)) r :=
      HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (F := ℂ)
        (g₁ := K) (h := fun t : ℝ => p * t / scale) r
        (hderivK (p * r / scale)) harg
    rw [Complex.real_smul] at hchain
    exact HasDerivAt.const_mul (𝕜 := ℝ) (𝔸 := ℂ)
      (d := fun t : ℝ => K (p * t / scale)) (weight p) hchain
  have hcontArg (r : ℝ) : Continuous (fun p : ℝ => p * r / scale) := by
    fun_prop
  have hcontRatio : Continuous (fun p : ℝ => p / scale) := by fun_prop
  have hK : Continuous K :=
    continuous_iff_continuousAt.mpr fun z => (hderivK z).continuousAt
  have hcont (r : ℝ) : Continuous (F r) := by
    dsimp [F]
    exact hweight.mul (hK.comp (hcontArg r))
  have hcont' (r : ℝ) : Continuous (F' r) := by
    dsimp [F']
    exact hweight.mul
      ((Complex.continuous_ofReal.comp hcontRatio).mul (hK'.comp (hcontArg r)))
  have hbound (r p : ℝ) : ‖F' r p‖ ≤ bound p := by
    dsimp [F', bound]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hboundK _) (by positivity)
  have hboundCont : Continuous bound := by
    dsimp [bound]
    exact (hweight.norm.mul hcontRatio.abs).mul continuous_const
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound)
    (s := Set.univ) (x₀ := radius) (a := (0 : ℝ)) (b := pMax)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun r => (hcont r).aestronglyMeasurable)
    ((hcont radius).intervalIntegrable _ _)
    ((hcont' radius).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p _ r _ => hbound r p)
    (hboundCont.intervalIntegrable _ _)
    (Filter.Eventually.of_forall fun p _ r _ => hderiv r p)).2

/-- The finite-cutoff zeroth-harmonic integral is differentiable in the
real-space radius. The derivative is exactly its first cosine harmonic,
including the scale factor. In particular, this
theorem does not interchange a derivative with an improper integral. -/
theorem hasDerivAt_integral_polarFourierZerothAngularKernel
    (weight : ℝ → ℂ) (hweight : Continuous weight)
    (pMax scale radius : ℝ) :
    HasDerivAt
      (fun r : ℝ => ∫ p in (0 : ℝ)..pMax,
        weight p * polarFourierZerothAngularKernel (p * r / scale))
      (∫ p in (0 : ℝ)..pMax,
        weight p * (Complex.I * ((p / scale : ℝ) : ℂ) *
          polarFourierFirstCosineAngularKernel (p * radius / scale)))
      radius := by
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    hasDerivAt_integral_scaled_kernel weight polarFourierZerothAngularKernel
      (fun z => Complex.I * polarFourierFirstCosineAngularKernel z) hweight
      (continuous_const.mul continuous_polarFourierFirstCosineAngularKernel)
      polarFourierZerothAngularKernel_hasDerivAt (2 * Real.pi)
      (fun z => by
        simpa only [norm_mul, Complex.norm_I, one_mul] using
          polarFourierFirstCosineAngularKernel_norm_le z)
      pMax scale radius

/-- The second cosine harmonic is uniformly bounded on the real Fourier
axis. This also controls a second derivative of a finite radial Fourier
transform, without a Bessel asymptotic expansion. -/
theorem polarFourierSecondCosineAngularKernel_norm_le (z : ℝ) :
    ‖polarFourierSecondCosineAngularKernel z‖ ≤ 2 * Real.pi := by
  unfold polarFourierSecondCosineAngularKernel
  apply norm_fullAngleIntegral_le
  intro θ
  have hreal : |Real.cos θ ^ 2 - Real.sin θ ^ 2| ≤ 1 := by
    simpa only [Real.cos_add, pow_two] using Real.abs_cos_le_one (θ + θ)
  have hcast :
      (((Real.cos θ : ℝ) : ℂ) ^ 2) - (((Real.sin θ : ℝ) : ℂ) ^ 2) =
        ((Real.cos θ ^ 2 - Real.sin θ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [norm_mul, norm_polarFourierRadialPhase, one_mul, hcast,
    Complex.norm_real, Real.norm_eq_abs]
  exact hreal

/-- A second finite-cutoff radial Fourier derivative. Unlike the first
derivative, the derivative of K1 contains *both* the isotropic K0 and
traceless K2 angular harmonics. No improper-integral differentiation or
nonzero-radius assumption is used. -/
theorem hasDerivAt_integral_polarFourierFirstCosineAngularKernel
    (weight : ℝ → ℂ) (hweight : Continuous weight)
    (pMax scale radius : ℝ) :
    HasDerivAt
      (fun r : ℝ => ∫ p in (0 : ℝ)..pMax,
        weight p * polarFourierFirstCosineAngularKernel (p * r / scale))
      (∫ p in (0 : ℝ)..pMax,
        weight p * (((p / scale : ℝ) : ℂ) *
          ((Complex.I / 2) *
            (polarFourierZerothAngularKernel (p * radius / scale) +
              polarFourierSecondCosineAngularKernel (p * radius / scale)))))
      radius := by
  have hboundAngle (z : ℝ) :
      ‖(Complex.I / 2) *
          (polarFourierZerothAngularKernel z +
            polarFourierSecondCosineAngularKernel z)‖ ≤ 2 * Real.pi := by
    calc
      _ = (1 / 2 : ℝ) *
          ‖polarFourierZerothAngularKernel z +
            polarFourierSecondCosineAngularKernel z‖ := by
          simp [Complex.norm_I]
      _ ≤ (1 / 2 : ℝ) *
          (‖polarFourierZerothAngularKernel z‖ +
            ‖polarFourierSecondCosineAngularKernel z‖) := by
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * (2 * Real.pi + 2 * Real.pi) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (polarFourierZerothAngularKernel_norm_le z)
              (polarFourierSecondCosineAngularKernel_norm_le z)) (by norm_num)
      _ = 2 * Real.pi := by ring
  exact hasDerivAt_integral_scaled_kernel weight polarFourierFirstCosineAngularKernel
    (fun z => (Complex.I / 2) *
      (polarFourierZerothAngularKernel z + polarFourierSecondCosineAngularKernel z))
    hweight
    (continuous_const.mul (continuous_polarFourierZerothAngularKernel.add
      continuous_polarFourierSecondCosineAngularKernel))
    polarFourierFirstCosineAngularKernel_hasDerivAt (2 * Real.pi) hboundAngle
    pMax scale radius

/-- The second radial derivative of a finite zeroth-harmonic integral with any continuous
complex radial weight and constant prefactor. -/
theorem hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel
    (weight : ℝ → ℂ) (hweight : Continuous weight)
    (prefactor : ℂ) (pMax scale radius : ℝ) :
    HasDerivAt
      (deriv (fun r : ℝ => prefactor * ∫ p in (0 : ℝ)..pMax,
        weight p * polarFourierZerothAngularKernel (p * r / scale)))
      (prefactor * ∫ p in (0 : ℝ)..pMax,
        (weight p * (Complex.I * ((p / scale : ℝ) : ℂ))) *
          (((p / scale : ℝ) : ℂ) *
            ((Complex.I / 2) *
              (polarFourierZerothAngularKernel (p * radius / scale) +
                polarFourierSecondCosineAngularKernel (p * radius / scale)))))
      radius := by
  let w : ℝ → ℂ := fun p => weight p * (Complex.I * ((p / scale : ℝ) : ℂ))
  have hw : Continuous w := hweight.mul
    (continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop)))
  have h := (hasDerivAt_integral_polarFourierFirstCosineAngularKernel
    w hw pMax scale radius).const_mul prefactor
  convert h using 1
  funext r
  rw [((hasDerivAt_integral_polarFourierZerothAngularKernel
    weight hweight pMax scale r).const_mul prefactor).deriv]
  congr 1
  apply intervalIntegral.integral_congr
  intro p _
  dsimp [w]
  ring

-- Keep the polynomial normalization independent of the analytic kernels.
private theorem tracelessHessian_scalar (s r p q w k0 k1 k2 : ℂ)
    (hrat : s * q = p)
    (hrec : 2 * k1 = Complex.I * (r * q) * (k0 - k2)) :
    s ^ 2 * (r * ((w * (Complex.I * q)) *
      (q * ((Complex.I / 2) * (k0 + k2)))) - w * (Complex.I * q * k1)) =
      -r * p ^ 2 * k2 * w := by
  have hk1val : k1 = (Complex.I * r * q * (k0 - k2)) / 2 := by
    linear_combination (1 / 2 : ℂ) * hrec
  have hrat2 : s ^ 2 * q ^ 2 = p ^ 2 := by
    calc
      _ = (s * q) ^ 2 := by ring
      _ = _ := by rw [hrat]
  rw [hk1val]
  calc
    _ = s ^ 2 * (-r * q ^ 2 * k2 * w) := by
      ring_nf
      simp only [Complex.I_sq]
      ring
    _ = -r * (s ^ 2 * q ^ 2) * k2 * w := by ring
    _ = _ := by rw [hrat2]

/-- The signed-radius traceless Hessian of a finite radial Fourier integral is its second
cosine harmonic, for any continuous complex weight. No nonzero-radius assumption is needed. -/
theorem prefactor_integral_polarFourierZerothAngularKernel_tracelessHessian
    (weight : ℝ → ℂ) (hweight : Continuous weight)
    (prefactor : ℂ) (pMax scale radius : ℝ) (hscale : scale ≠ 0) :
    (scale : ℂ) ^ 2 *
      ((radius : ℂ) *
          deriv (deriv (fun r : ℝ => prefactor * ∫ p in (0 : ℝ)..pMax,
            weight p * polarFourierZerothAngularKernel (p * r / scale))) radius -
        deriv (fun r : ℝ => prefactor * ∫ p in (0 : ℝ)..pMax,
          weight p * polarFourierZerothAngularKernel (p * r / scale)) radius) =
      -(radius : ℂ) * prefactor * ∫ p in (0 : ℝ)..pMax,
        (p : ℂ) ^ 2 * polarFourierSecondCosineAngularKernel (p * radius / scale) * weight p := by
  let ratio : ℝ → ℂ := fun p => ((p / scale : ℝ) : ℂ)
  let k0 : ℝ → ℂ := fun p => polarFourierZerothAngularKernel (p * radius / scale)
  let k1 : ℝ → ℂ := fun p => polarFourierFirstCosineAngularKernel (p * radius / scale)
  let k2 : ℝ → ℂ := fun p => polarFourierSecondCosineAngularKernel (p * radius / scale)
  let first : ℝ → ℂ := fun p => weight p * (Complex.I * ratio p * k1 p)
  let second : ℝ → ℂ := fun p =>
    (weight p * (Complex.I * ratio p)) *
      (ratio p * ((Complex.I / 2) * (k0 p + k2 p)))
  have hratio : Continuous ratio := Complex.continuous_ofReal.comp (by fun_prop)
  have hk0 : Continuous k0 := continuous_polarFourierZerothAngularKernel.comp (by fun_prop)
  have hk1 : Continuous k1 := continuous_polarFourierFirstCosineAngularKernel.comp (by fun_prop)
  have hk2 : Continuous k2 := continuous_polarFourierSecondCosineAngularKernel.comp (by fun_prop)
  have hfirst : Continuous first :=
    hweight.mul ((continuous_const.mul hratio).mul hk1)
  have hsecond : Continuous second :=
    (hweight.mul (continuous_const.mul hratio)).mul
      (hratio.mul (continuous_const.mul (hk0.add hk2)))
  have h1 :
      deriv (fun r : ℝ => prefactor * ∫ p in (0 : ℝ)..pMax,
        weight p * polarFourierZerothAngularKernel (p * r / scale)) radius =
        prefactor * ∫ p in (0 : ℝ)..pMax, first p :=
    ((hasDerivAt_integral_polarFourierZerothAngularKernel
      weight hweight pMax scale radius).const_mul prefactor).deriv
  have h2 :
      deriv (deriv (fun r : ℝ => prefactor * ∫ p in (0 : ℝ)..pMax,
        weight p * polarFourierZerothAngularKernel (p * r / scale))) radius =
        prefactor * ∫ p in (0 : ℝ)..pMax, second p :=
    (hasDerivAt_deriv_prefactor_integral_polarFourierZerothAngularKernel
      weight hweight prefactor pMax scale radius).deriv
  have hcombine :
      (radius : ℂ) * (∫ p in (0 : ℝ)..pMax, second p) -
          ∫ p in (0 : ℝ)..pMax, first p =
        ∫ p in (0 : ℝ)..pMax, (radius : ℂ) * second p - first p := by
    rw [← intervalIntegral.integral_const_mul]
    exact (intervalIntegral.integral_sub
      ((continuous_const.mul hsecond).intervalIntegrable 0 pMax)
      (hfirst.intervalIntegrable 0 pMax)).symm
  have hpoint (p : ℝ) :
      (scale : ℂ) ^ 2 * ((radius : ℂ) * second p - first p) =
        -(radius : ℂ) * (p : ℂ) ^ 2 * k2 p * weight p := by
    have hrat : (scale : ℂ) * ratio p = (p : ℂ) := by
      dsimp [ratio]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hscale]
    have hz : ((p * radius / scale : ℝ) : ℂ) = (radius : ℂ) * ratio p := by
      dsimp [ratio]
      push_cast
      ring
    have hrec := polarFourierFirstCosineAngularKernel_two_mul_eq_zeroth_sub_second
      (p * radius / scale)
    rw [hz] at hrec
    change 2 * k1 p = Complex.I * ((radius : ℂ) * ratio p) * (k0 p - k2 p) at hrec
    exact tracelessHessian_scalar (scale : ℂ) (radius : ℂ) (p : ℂ)
      (ratio p) (weight p) (k0 p) (k1 p) (k2 p) hrat hrec
  rw [h1, h2]
  calc
    _ = prefactor * ((scale : ℂ) ^ 2 *
        ((radius : ℂ) * (∫ p in (0 : ℝ)..pMax, second p) -
          ∫ p in (0 : ℝ)..pMax, first p)) := by ring
    _ = prefactor * ((scale : ℂ) ^ 2 *
          ∫ p in (0 : ℝ)..pMax, (radius : ℂ) * second p - first p) := by rw [hcombine]
    _ = prefactor * ∫ p in (0 : ℝ)..pMax,
          (scale : ℂ) ^ 2 * ((radius : ℂ) * second p - first p) := by
          rw [intervalIntegral.integral_const_mul]
    _ = prefactor * ∫ p in (0 : ℝ)..pMax,
          -(radius : ℂ) * (p : ℂ) ^ 2 * k2 p * weight p := by
          exact congrArg (fun z : ℂ => prefactor * z)
            (intervalIntegral.integral_congr (a := 0) (b := pMax)
              (f := fun p => (scale : ℂ) ^ 2 * ((radius : ℂ) * second p - first p))
              (g := fun p => -(radius : ℂ) * (p : ℂ) ^ 2 * k2 p * weight p)
              (fun p _ => hpoint p))
    _ = _ := by
      simp only [mul_assoc]
      rw [intervalIntegral.integral_const_mul]
      dsimp [k2]
      ring

end

end PolarRadialKernels
