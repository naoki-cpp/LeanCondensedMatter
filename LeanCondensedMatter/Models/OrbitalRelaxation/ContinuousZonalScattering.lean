import LeanCondensedMatter.Math.Geometry.AngularKernel
import LeanCondensedMatter.Math.Geometry.SphericalMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Continuous angular collision modes

An orthogonal incoming frame reduces the zonal scattering integral to latitude
moments and the polar integral `dμ / 2`, with `μ = cos θ`. These give the
coordinate and traceless quadratic modes, not a general spherical-harmonic
decomposition or a microscopic kinetic closure.

Integral identities use totalized integrals. A physical loss rate requires an
integrable nonnegative angular density.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open SphericalMoments AngularKernel

open MeasureTheory
open scoped Interval

/-- Normalized polar-angle integral after `μ = cos θ`. -/
noncomputable def polarCosineAverage (f : ℝ → ℝ) : ℝ :=
  (∫ μ in (-1 : ℝ)..1, f μ) / 2

/-- The polar-angle reduction is genuinely the existing normalized continuous
spherical-coordinate average for functions of `k_z`. -/
theorem sphericalAverage_zonal (f : ℝ → ℝ) :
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
    have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos
      (a := (0 : ℝ)) (b := Real.pi)
      (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := f)
      Real.continuous_cos.continuousOn (fun θ _ => Real.hasDerivAt_cos θ)
      (fun θ hθ => neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc (by
        rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
        exact Set.Ioo_subset_Icc_self hθ)))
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
incoming direction `+e_z`, in the single polar variable. -/
noncomputable def continuousZonalCollisionAtNorth (W f : ℝ → ℝ) : ℝ :=
  polarCosineAverage (fun μ => W μ * (f μ - f 1))

/-- At the reference pole, the degree-two Legendre profile loses amplitude
with the explicitly integrated degree-two rate, for any kernel `W`. -/
theorem continuousZonalCollisionAtNorth_P2 (W : ℝ → ℝ) :
    continuousZonalCollisionAtNorth W legendreP2 =
      -continuousDegreeTwoRate W := by
  unfold continuousZonalCollisionAtNorth continuousDegreeTwoRate
  have hp : legendreP2 1 = 1 := by norm_num [legendreP2]
  simp_rw [hp, ← neg_sub (1 : ℝ) (legendreP2 _), mul_neg]
  unfold polarCosineAverage
  rw [intervalIntegral.integral_neg, neg_div]

/-- The same degree-two loss rate is a genuine continuous spherical-coordinate
integral, rather than the six-direction cubature. -/
theorem continuousDegreeTwoRate_eq_sphericalAverage (W : ℝ → ℝ) :
    continuousDegreeTwoRate W =
      sphericalAverage 1 (fun q => W (q 2) * (1 - legendreP2 (q 2))) := by
  exact (sphericalAverage_zonal (fun μ => W μ * (1 - legendreP2 μ))).symm

open Matrix

/-- Elastic, isotropic gain minus loss (Sohn, Lee & Lee, PRL 132, 246301 (2024),
Eq. (3), supplemental Sec. I). The orthogonal frame `R` sends the pole to the
incoming direction `p = R.col 2`; outgoing directions are `q = R k`. Here `W`
is a rate density relative to normalized solid angle, not an absolute cross section. -/
noncomputable def continuousCollision (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  sphericalAverage 1 fun k =>
    W (R.1.col 2 ⬝ᵥ (R.1 *ᵥ k)) * (f (R.1 *ᵥ k) - f (R.1.col 2))

private theorem continuousCollision_eq (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (f : (Fin 3 → ℝ) → ℝ) (P : ℝ → ℝ)
    (hφ : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (R.1 *ᵥ sphericalMomentum 1 θ φ) - f (R.1.col 2)) =
        2 * Real.pi * (P (Real.cos θ) - 1) * f (R.1.col 2)) :
    continuousCollision W R f =
      -polarCosineAverage (fun μ => W μ * (1 - P μ)) * f (R.1.col 2) := by
  have hp (k : Fin 3 → ℝ) : R.1.col 2 ⬝ᵥ (R.1 *ᵥ k) = k 2 := by
    change (R.1ᵀ *ᵥ (R.1 *ᵥ k)) 2 = k 2
    rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2, one_mulVec]
  have hz (θ φ : ℝ) : sphericalMomentum 1 θ φ 2 = Real.cos θ := by
    simp [sphericalMomentum]
  calc
    _ = sphericalAverage 1 (fun k => -(W (k 2) * (1 - P (k 2))) * f (R.1.col 2)) := by
      unfold continuousCollision sphericalAverage
      apply congrArg (fun a : ℝ => a / (4 * Real.pi))
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [hp, hz]
      rw [intervalIntegral.integral_const_mul, hφ, intervalIntegral.integral_const]
      simp only [smul_eq_mul, sub_zero]
      ring
    _ = _ := by
      rw [sphericalAverage_zonal (fun μ => -(W μ * (1 - P μ)) * f (R.1.col 2))]
      unfold polarCosineAverage
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_neg]
      ring

private theorem continuous_latitude (R : orthogonalGroup (Fin 3) ℝ) (θ : ℝ) (i : Fin 3) :
    Continuous fun φ => (R.1 *ᵥ sphericalMomentum 1 θ φ) i := by
  simp only [mulVec, dotProduct, Fin.sum_univ_three]
  change Continuous fun φ => R.1 i 0 * (1 * Real.sin θ * Real.cos φ) +
    R.1 i 1 * (1 * Real.sin θ * Real.sin φ) + R.1 i 2 * (1 * Real.cos θ)
  fun_prop

/-- The degree-one mode loses momentum at rate `I₁`, independently of the transverse frame. -/
theorem continuousCollision_coordinate (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (i : Fin 3) :
    continuousCollision W R (fun q => q i) = -continuousMomentumRate W * R.1 i 2 := by
  refine continuousCollision_eq W R (fun q => q i) id ?_
  intro θ
  rw [intervalIntegral.integral_sub ((continuous_latitude R θ i).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [mulVec, integral_dotProduct_sphericalMomentum, col_apply,
    id_eq, sub_zero, smul_eq_mul]
  ring

/-- All traceless second moments, including off-diagonal components, lose amplitude
at the same Legendre rate `I₂` in any incoming frame. -/
theorem continuousCollision_quadrupole (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (i j : Fin 3) :
    continuousCollision W R (quadrupoleMode id i j) =
      -continuousDegreeTwoRate W * quadrupoleMode id i j (R.1.col 2) := by
  refine continuousCollision_eq W R _ legendreP2 ?_
  intro θ
  have hR : R.1 i ⬝ᵥ R.1 j = if i = j then 1 else 0 := by
    change (R.1 * R.1ᵀ) i j = _
    rw [(mem_orthogonalGroup_iff (Fin 3) ℝ).mp R.2, Matrix.one_apply]
  simp only [quadrupoleMode, id_eq, sub_sub_sub_cancel_right]
  rw [intervalIntegral.integral_sub
    (f := fun φ => (R.1 *ᵥ sphericalMomentum 1 θ φ) i * (R.1 *ᵥ sphericalMomentum 1 θ φ) j)
    (((continuous_latitude R θ i).mul (continuous_latitude R θ j)).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [mulVec, integral_dotProduct_sphericalMomentum_mul, hR, col_apply,
    sub_zero, smul_eq_mul, legendreP2]
  split_ifs <;> ring

/-- A nonnegative integrable density with nonzero support in the open scattering
interval produces two strictly positive rates. Neither endpoint can saturate the
angular rate ratio; singular measures concentrated at the poles are not densities. -/
theorem continuousRates_pos_and_degreeTwoRate_lt (W : ℝ → ℝ)
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hs : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    0 < continuousMomentumRate W ∧ 0 < continuousDegreeTwoRate W ∧
      continuousDegreeTwoRate W < 3 * continuousMomentumRate W := by
  have pos (f : ℝ → ℝ) (hf : Continuous f)
      (hp : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 < f μ) :
      0 < polarCosineAverage (fun μ => W μ * f μ) := by
    have h : 0 ≤ᵐ[volume.restrict (Ι (-1 : ℝ) 1)] fun μ => W μ * f μ := by
      rw [Filter.EventuallyLE, Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with μ hμ using mul_nonneg (hn μ hμ) (hp μ hμ).le
    apply div_pos _ (by norm_num : (0 : ℝ) < 2)
    refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' h
      (hint.mul_continuousOn hf.continuousOn)).mpr ⟨by norm_num, hs.trans_le (measure_mono ?_)⟩
    rintro μ ⟨hμ, hi⟩
    exact ⟨mul_ne_zero hμ (hp μ hi).ne', Set.Ioo_subset_Ioc_self hi⟩
  have h₂ : 0 < continuousDegreeTwoRate W :=
    pos (fun μ => 1 - legendreP2 μ) (by unfold legendreP2; fun_prop) fun μ hμ => by
      unfold legendreP2
      nlinarith [mul_pos (sub_pos.mpr hμ.1) (sub_pos.mpr hμ.2)]
  have gap := pos (fun μ => 3 * (1 - μ) - (1 - legendreP2 μ))
    (by unfold legendreP2; fun_prop) fun μ hμ => by
      unfold legendreP2
      nlinarith [sq_pos_of_pos (sub_pos.mpr hμ.2)]
  have bound : continuousDegreeTwoRate W < 3 * continuousMomentumRate W := by
    have h (μ : ℝ) : W μ * (3 * (1 - μ) - (1 - legendreP2 μ)) =
        3 * (W μ * (1 - μ)) - W μ * (1 - legendreP2 μ) := by ring
    unfold polarCosineAverage at gap
    simp_rw [h] at gap
    rw [intervalIntegral.integral_sub
      ((hint.mul_continuousOn (g := fun μ => 1 - μ) (by fun_prop)).const_mul 3)
      (hint.mul_continuousOn (g := fun μ => 1 - legendreP2 μ)
        (by unfold legendreP2; fun_prop)), intervalIntegral.integral_const_mul] at gap
    unfold continuousDegreeTwoRate continuousMomentumRate polarCosineAverage
    linarith
  exact ⟨by linarith, h₂, bound⟩

/-- A nonnegative density with positive support in the open scattering interval
has a well-defined rate ratio strictly between zero and three. -/
theorem continuousRates_pos_and_angularRateRatio_mem_Ioo (W : ℝ → ℝ)
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hs : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1)) :
    0 < continuousMomentumRate W ∧ 0 < continuousDegreeTwoRate W ∧
      angularRateRatio (continuousMomentumRate W) (continuousDegreeTwoRate W)
        (continuousRates_pos_and_degreeTwoRate_lt W hint hn hs).1.ne' ∈ Set.Ioo 0 3 := by
  obtain ⟨h₁, h₂, bound⟩ := continuousRates_pos_and_degreeTwoRate_lt W hint hn hs
  exact ⟨h₁, h₂, div_pos h₂ h₁, (div_lt_iff₀ h₁).mpr bound⟩

theorem continuousMomentumRate_scale (W : ℝ → ℝ) (s : ℝ) :
    continuousMomentumRate (fun μ => s * W μ) = s * continuousMomentumRate W := by
  simp only [continuousMomentumRate, polarCosineAverage, mul_assoc,
    intervalIntegral.integral_const_mul, mul_div_assoc s _ 2]

theorem continuousDegreeTwoRate_scale (W : ℝ → ℝ) (s : ℝ) :
    continuousDegreeTwoRate (fun μ => s * W μ) = s * continuousDegreeTwoRate W := by
  simp only [continuousDegreeTwoRate, polarCosineAverage, mul_assoc,
    intervalIntegral.integral_const_mul, mul_div_assoc s _ 2]

/-- For the angular-rate interpretation of the factor in Sohn, Lee & Lee,
PRL 132, 246301 (2024), Eq. (4), the ratio is independent of scattering
strength at fixed profile. Physical kernels use positive scaling and rates;
the algebraic identity requires nonzero scale and momentum rate. -/
theorem angularRateRatio_zonal_scale (W : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (hW : continuousMomentumRate W ≠ 0) :
    let hscaled : continuousMomentumRate (fun μ => s * W μ) ≠ 0 := by
      rw [continuousMomentumRate_scale]
      exact mul_ne_zero hs hW
    angularRateRatio (continuousMomentumRate (fun μ => s * W μ))
      (continuousDegreeTwoRate (fun μ => s * W μ)) hscaled =
    angularRateRatio (continuousMomentumRate W) (continuousDegreeTwoRate W) hW := by
  intro hscaled
  unfold angularRateRatio
  rw [continuousMomentumRate_scale, continuousDegreeTwoRate_scale, mul_div_mul_left _ _ hs]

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

theorem quadraticZonal_momentumRate_pos (a c : ℝ)
    (ha : 0 ≤ a) (h : 0 < a + c) :
    0 < continuousMomentumRate (quadraticZonalKernel a c) := by
  rw [quadraticZonal_momentumRate]
  linarith

/-- For nonnegative coefficients, the pure quadratic and constant profiles
give the lower and upper bounds, respectively, on `τₘ / τ₂`. -/
theorem quadraticZonal_angularRateRatio_mem_Icc (a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < a + c) :
    angularRateRatio (continuousMomentumRate (quadraticZonalKernel a c))
      (continuousDegreeTwoRate (quadraticZonalKernel a c))
      (quadraticZonal_momentumRate_pos a c ha h).ne' ∈ Set.Icc (3 / 5 : ℝ) 1 := by
  have hpos := quadraticZonal_momentumRate_pos a c ha h
  have h₁ : 0 < a + c / 3 := by rwa [quadraticZonal_momentumRate] at hpos
  rw [angularRateRatio, quadraticZonal_momentumRate, quadraticZonal_degreeTwoRate,
    Set.mem_Icc, le_div_iff₀ h₁, div_le_iff₀ h₁]
  constructor <;> linarith

end QuantumTheory.Models.OrbitalRelaxation
