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

Each rate requires integrability of its weighted angular density. A nonnegative
integrable kernel supplies both moments without a continuity assumption.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open SphericalMoments AngularKernel

open MeasureTheory
open scoped Interval

/-- Normalized polar-angle integral after `μ = cos θ`. -/
noncomputable def polarCosineAverage (f : ℝ → ℝ)
    (_hi : IntervalIntegrable f volume (-1) 1) : ℝ :=
  (∫ μ in (-1 : ℝ)..1, f μ) / 2

private theorem intervalIntegrable_cos_mul_neg_sin {f : ℝ → ℝ}
    (hi : IntervalIntegrable f volume (-1) 1) :
    IntervalIntegrable (fun θ => f (Real.cos θ) * (-Real.sin θ)) volume 0 Real.pi := by
  apply (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonpos
    (f := Real.cos) (f' := fun θ => -Real.sin θ) (g := f)
    Real.continuous_cos.continuousOn (fun θ _ => Real.hasDerivAt_cos θ)
    (fun θ hθ => neg_nonpos.mpr (Real.sin_nonneg_of_mem_Icc (by
      rw [min_eq_left Real.pi_pos.le, max_eq_right Real.pi_pos.le] at hθ
      exact Set.Ioo_subset_Icc_self hθ)))).mpr
  simpa only [Real.cos_zero, Real.cos_pi] using hi.symm

private theorem sphericalMomentum_z (θ φ : ℝ) :
    sphericalMomentum 1 θ φ 2 = Real.cos θ := by simp [sphericalMomentum]

/-- An integrable polar profile may be discontinuous. Its product with a continuous
test has an integrable latitude average against the polar area element. -/
theorem sphericalIntegrable_zonal_mul {W : ℝ → ℝ} (hW : IntervalIntegrable W volume (-1) 1)
    {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    SphericalIntegrable 1 (fun k => W (k 2) * f k) := by
  have hφ := intervalIntegrable_latitude 1 hf
  have hlat (θ : ℝ) : IntervalIntegrable
      (fun φ => W (sphericalMomentum 1 θ φ 2) * f (sphericalMomentum 1 θ φ))
      volume 0 (2 * Real.pi) := by
    simp only [sphericalMomentum_z]
    exact (hφ θ).const_mul _
  refine ⟨hlat, ?_⟩
  have hθ : IntervalIntegrable (fun θ => W (Real.cos θ) * Real.sin θ)
      volume 0 Real.pi := by
    apply (intervalIntegrable_cos_mul_neg_sin hW).neg.congr
    intro θ _
    simp only [Pi.neg_apply, mul_neg, neg_neg]
  apply (hθ.mul_continuousOn (continuous_latitudeIntegral 1 hf).continuousOn).congr
  intro θ _
  simp only [latitudeIntegral, sphericalMomentum_z, intervalIntegral.integral_const_mul]
  ring

theorem sphericalIntegrable_zonal {f : ℝ → ℝ} (hi : IntervalIntegrable f volume (-1) 1) :
    SphericalIntegrable 1 (fun k => f (k 2)) := by
  simpa only [mul_one] using sphericalIntegrable_zonal_mul hi
    (f := fun _ => 1) continuous_const

/-- The polar-angle reduction is the normalized continuous spherical-coordinate
average for integrable functions of `k_z`. -/
theorem sphericalAverage_zonal (f : ℝ → ℝ) (hi : IntervalIntegrable f volume (-1) 1) :
    sphericalAverage 1 (fun k => f (k 2)) (sphericalIntegrable_zonal hi) =
      polarCosineAverage f hi := by
  have _hφ := (sphericalIntegrable_zonal hi).latitude
  have _hθ : IntervalIntegrable (fun θ =>
      (∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphericalMomentum 1 θ φ 2)) * Real.sin θ)
      volume 0 Real.pi := (sphericalIntegrable_zonal hi).polar
  have _hpolar := (sphericalIntegrable_zonal hi).polar
  have _hsubst := intervalIntegrable_cos_mul_neg_sin hi
  have _hcomp : IntervalIntegrable (fun x => (f ∘ Real.cos) x * -Real.sin x)
      volume 0 Real.pi := _hsubst
  have _hcos : IntervalIntegrable f volume (Real.cos 0) (Real.cos Real.pi) := by
    simpa only [Real.cos_zero, Real.cos_pi] using hi.symm
  unfold sphericalAverage latitudeIntegral polarCosineAverage
  have hφ (θ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        f ((sphericalMomentum 1 θ φ) 2)) =
        (2 * Real.pi) * f (Real.cos θ) := by
    simp [sphericalMomentum, intervalIntegral.integral_const]
  have _htrig : IntervalIntegrable (fun θ => 2 * Real.pi * f (Real.cos θ) * Real.sin θ)
      volume 0 Real.pi := by simpa only [hφ] using _hθ
  simp_rw [hφ]
  have hpoint (θ : ℝ) :
      ((2 * Real.pi) * f (Real.cos θ)) * Real.sin θ =
        (-2 * Real.pi) * (f (Real.cos θ) * (-Real.sin θ)) := by ring
  have _hconst := _hsubst.const_mul (-2 * Real.pi)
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

theorem intervalIntegrable_degreeTwoLoss {W : ℝ → ℝ}
    (hi : IntervalIntegrable W volume (-1) 1) :
    IntervalIntegrable (fun μ => W μ * (1 - legendreP2 μ)) volume (-1) 1 :=
  hi.mul_continuousOn (by unfold legendreP2; fun_prop)

theorem intervalIntegrable_momentumLoss {W : ℝ → ℝ}
    (hi : IntervalIntegrable W volume (-1) 1) :
    IntervalIntegrable (fun μ => W μ * (1 - μ)) volume (-1) 1 :=
  hi.mul_continuousOn (by fun_prop)

/-- Legendre-weighted continuous degree-two loss rate at the north pole.
The integral is normalized by `1/(4π)` in the original sphere chart. -/
noncomputable def continuousDegreeTwoRate (W : ℝ → ℝ)
    (hi : IntervalIntegrable (fun μ => W μ * (1 - legendreP2 μ)) volume (-1) 1) : ℝ :=
  polarCosineAverage (fun μ => W μ * (1 - legendreP2 μ)) hi

/-- Continuous degree-one (transport) rate at the same reference pole. -/
noncomputable def continuousMomentumRate (W : ℝ → ℝ)
    (hi : IntervalIntegrable (fun μ => W μ * (1 - μ)) volume (-1) 1) : ℝ :=
  polarCosineAverage (fun μ => W μ * (1 - μ)) hi

/-- Gain-minus-loss operator on zonal observables evaluated at the reference
incoming direction `+e_z`, in the single polar variable. -/
noncomputable def continuousZonalCollisionAtNorth (W f : ℝ → ℝ)
    (hi : IntervalIntegrable (fun μ => W μ * (f μ - f 1)) volume (-1) 1) : ℝ :=
  polarCosineAverage (fun μ => W μ * (f μ - f 1)) hi

private theorem intervalIntegrable_P2_collision {W : ℝ → ℝ}
    (hi : IntervalIntegrable (fun μ => W μ * (1 - legendreP2 μ)) volume (-1) 1) :
    IntervalIntegrable (fun μ => W μ * (legendreP2 μ - legendreP2 1)) volume (-1) 1 := by
  have hp : legendreP2 1 = 1 := by norm_num [legendreP2]
  apply hi.neg.congr
  intro μ _
  simp only [Pi.neg_apply, hp, ← neg_sub (1 : ℝ) (legendreP2 _), mul_neg]

/-- At the reference pole, the degree-two Legendre profile loses amplitude
with the explicitly integrated degree-two rate. -/
theorem continuousZonalCollisionAtNorth_P2 (W : ℝ → ℝ)
    (hi : IntervalIntegrable (fun μ => W μ * (1 - legendreP2 μ)) volume (-1) 1) :
    continuousZonalCollisionAtNorth W legendreP2 (intervalIntegrable_P2_collision hi) =
      -continuousDegreeTwoRate W hi := by
  have _hneg := hi.neg
  unfold continuousZonalCollisionAtNorth continuousDegreeTwoRate polarCosineAverage
  have hp : legendreP2 1 = 1 := by norm_num [legendreP2]
  have _hint : IntervalIntegrable (fun μ => W μ * (legendreP2 μ - 1)) volume (-1) 1 := by
    simpa only [hp] using intervalIntegrable_P2_collision hi
  have _hpolar : IntervalIntegrable (fun μ => W μ * -(1 - legendreP2 μ)) volume (-1) 1 := by
    simp only [mul_neg]
    exact hi.neg
  simp_rw [hp, ← neg_sub (1 : ℝ) (legendreP2 _), mul_neg]
  rw [intervalIntegral.integral_neg, neg_div]

/-- The degree-two loss rate is the continuous spherical-coordinate integral. -/
theorem continuousDegreeTwoRate_eq_sphericalAverage (W : ℝ → ℝ)
    (hi : IntervalIntegrable (fun μ => W μ * (1 - legendreP2 μ)) volume (-1) 1) :
    continuousDegreeTwoRate W hi =
      sphericalAverage 1 (fun q => W (q 2) * (1 - legendreP2 (q 2)))
        (sphericalIntegrable_zonal hi) :=
  (sphericalAverage_zonal (fun μ => W μ * (1 - legendreP2 μ)) hi).symm

open Matrix

private theorem col_dotProduct_mulVec (R : orthogonalGroup (Fin 3) ℝ) (k : Fin 3 → ℝ) :
    R.1.col 2 ⬝ᵥ (R.1 *ᵥ k) = k 2 := by
  change (R.1ᵀ *ᵥ (R.1 *ᵥ k)) 2 = k 2
  rw [mulVec_mulVec, (mem_orthogonalGroup_iff' (Fin 3) ℝ).mp R.2, one_mulVec]

private theorem continuous_frame (R : orthogonalGroup (Fin 3) ℝ) :
    Continuous (fun k : Fin 3 → ℝ => R.1 *ᵥ k) := by
  apply continuous_pi
  intro i
  simp only [mulVec, dotProduct]
  fun_prop

theorem sphericalIntegrable_collision {W : ℝ → ℝ} (hW : IntervalIntegrable W volume (-1) 1)
    (R : orthogonalGroup (Fin 3) ℝ) {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f) :
    SphericalIntegrable 1 (fun k =>
      W (R.1.col 2 ⬝ᵥ (R.1 *ᵥ k)) * (f (R.1 *ᵥ k) - f (R.1.col 2))) := by
  simp only [col_dotProduct_mulVec]
  exact sphericalIntegrable_zonal_mul hW
    ((hf.comp (continuous_frame R)).sub continuous_const)

/-- Elastic, isotropic gain minus loss (Sohn, Lee & Lee, PRL 132, 246301 (2024),
Eq. (3), supplemental Sec. I). The orthogonal frame `R` sends the pole to the
incoming direction `p = R.col 2`; outgoing directions are `q = R k`. Here `W`
is a rate density relative to normalized solid angle, not an absolute cross section. -/
noncomputable def continuousCollision (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (f : (Fin 3 → ℝ) → ℝ)
    (hi : SphericalIntegrable 1 (fun k =>
      W (R.1.col 2 ⬝ᵥ (R.1 *ᵥ k)) * (f (R.1 *ᵥ k) - f (R.1.col 2)))) : ℝ :=
  sphericalAverage 1 (fun k =>
    W (R.1.col 2 ⬝ᵥ (R.1 *ᵥ k)) * (f (R.1 *ᵥ k) - f (R.1.col 2))) hi

private theorem continuousCollision_eq (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (f : (Fin 3 → ℝ) → ℝ) (P : ℝ → ℝ)
    (hW : IntervalIntegrable W volume (-1) 1) (hf : Continuous f)
    (hi : IntervalIntegrable (fun μ => W μ * (1 - P μ)) volume (-1) 1)
    (hφ : ∀ θ, (∫ φ in (0 : ℝ)..(2 * Real.pi),
      f (R.1 *ᵥ sphericalMomentum 1 θ φ) - f (R.1.col 2)) =
        2 * Real.pi * (P (Real.cos θ) - 1) * f (R.1.col 2)) :
    continuousCollision W R f (sphericalIntegrable_collision hW R hf) =
      -polarCosineAverage (fun μ => W μ * (1 - P μ)) hi * f (R.1.col 2) := by
  have _hslice := intervalIntegrable_latitude 1
    (f := fun k => f (R.1 *ᵥ k) - f (R.1.col 2))
    ((hf.comp (continuous_frame R)).sub continuous_const)
  have hgain := sphericalIntegrable_collision hW R hf
  have hprofile := hi.neg.mul_const (f (R.1.col 2))
  have hloss := sphericalIntegrable_zonal hprofile
  have _hφ := hgain.latitude
  have _hθ := hgain.polar
  have _hlat := hloss.latitude
  have _hpolar := hloss.polar
  calc
    _ = sphericalAverage 1 (fun k => -(W (k 2) * (1 - P (k 2))) * f (R.1.col 2))
        hloss := by
      unfold continuousCollision sphericalAverage
      apply congrArg (fun a : ℝ => a / (4 * Real.pi))
      apply intervalIntegral.integral_congr
      intro θ _
      simp only [latitudeIntegral, col_dotProduct_mulVec, sphericalMomentum_z]
      rw [intervalIntegral.integral_const_mul, hφ, intervalIntegral.integral_const]
      simp only [smul_eq_mul, sub_zero]
      ring
    _ = _ := by
      rw [sphericalAverage_zonal (fun μ => -(W μ * (1 - P μ)) * f (R.1.col 2)) hprofile]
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
    (i : Fin 3) (hW : IntervalIntegrable W volume (-1) 1) :
    continuousCollision W R (fun q => q i) (sphericalIntegrable_collision hW R (continuous_apply i)) =
      -continuousMomentumRate W (intervalIntegrable_momentumLoss hW) * R.1 i 2 := by
  refine continuousCollision_eq W R (fun q => q i) id hW (continuous_apply i)
    (intervalIntegrable_momentumLoss hW) ?_
  intro θ
  rw [intervalIntegral.integral_sub ((continuous_latitude R θ i).intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const]
  simp only [mulVec, integral_dotProduct_sphericalMomentum, col_apply,
    id_eq, sub_zero, smul_eq_mul]
  ring

private theorem continuous_quadrupoleMode (i j : Fin 3) :
    Continuous (quadrupoleMode id i j) := by
  unfold quadrupoleMode
  fun_prop

/-- All traceless second moments, including off-diagonal components, lose amplitude
at the same Legendre rate `I₂` in any incoming frame. -/
theorem continuousCollision_quadrupole (W : ℝ → ℝ) (R : orthogonalGroup (Fin 3) ℝ)
    (i j : Fin 3) (hW : IntervalIntegrable W volume (-1) 1) :
    continuousCollision W R (quadrupoleMode id i j)
        (sphericalIntegrable_collision hW R (continuous_quadrupoleMode i j)) =
      -continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hW) *
        quadrupoleMode id i j (R.1.col 2) := by
  have _hslice := intervalIntegrable_latitude 1
    (f := fun k => quadrupoleMode id i j (R.1 *ᵥ k) - quadrupoleMode id i j (R.1.col 2))
    (((continuous_quadrupoleMode i j).comp (continuous_frame R)).sub continuous_const)
  refine continuousCollision_eq W R _ legendreP2 hW (continuous_quadrupoleMode i j)
    (intervalIntegrable_degreeTwoLoss hW) ?_
  intro θ
  have hR : R.1 i ⬝ᵥ R.1 j = if i = j then 1 else 0 := by
    change (R.1 * R.1ᵀ) i j = _
    rw [(mem_orthogonalGroup_iff (Fin 3) ℝ).mp R.2, Matrix.one_apply]
  have hprod := (continuous_latitude R θ i).mul (continuous_latitude R θ j)
  have hi : IntervalIntegrable (fun φ =>
      (R.1 *ᵥ sphericalMomentum 1 θ φ) i * (R.1 *ᵥ sphericalMomentum 1 θ φ) j)
      volume 0 (2 * Real.pi) := hprod.intervalIntegrable _ _
  have _hdot : IntervalIntegrable (fun φ =>
      ((fun a => R.1 i a) ⬝ᵥ sphericalMomentum 1 θ φ) *
        ((fun a => R.1 j a) ⬝ᵥ sphericalMomentum 1 θ φ))
      volume 0 (2 * Real.pi) := hi
  have _hsub (a : ℝ) : IntervalIntegrable (fun φ =>
      (R.1 *ᵥ sphericalMomentum 1 θ φ) i * (R.1 *ᵥ sphericalMomentum 1 θ φ) j - a)
      volume 0 (2 * Real.pi) := (hprod.sub continuous_const).intervalIntegrable _ _
  simp only [quadrupoleMode, id_eq, sub_sub_sub_cancel_right]
  rw [intervalIntegral.integral_sub
    (f := fun φ => (R.1 *ᵥ sphericalMomentum 1 θ φ) i * (R.1 *ᵥ sphericalMomentum 1 θ φ) j)
    hi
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
    0 < continuousMomentumRate W (intervalIntegrable_momentumLoss hint) ∧
      0 < continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint) ∧
      continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint) <
        3 * continuousMomentumRate W (intervalIntegrable_momentumLoss hint) := by
  have pos (f : ℝ → ℝ) (hf : Continuous f)
      (hp : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 < f μ) :
      0 < polarCosineAverage (fun μ => W μ * f μ) (hint.mul_continuousOn hf.continuousOn) := by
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
  have h₂ : 0 < continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint) :=
    pos (fun μ => 1 - legendreP2 μ) (by unfold legendreP2; fun_prop) fun μ hμ => by
      unfold legendreP2
      nlinarith [mul_pos (sub_pos.mpr hμ.1) (sub_pos.mpr hμ.2)]
  have _hiGap : IntervalIntegrable (fun μ => W μ * (3 * (1 - μ) - (1 - legendreP2 μ)))
      volume (-1) 1 := hint.mul_continuousOn (by unfold legendreP2; fun_prop)
  have gap := pos (fun μ => 3 * (1 - μ) - (1 - legendreP2 μ))
    (by unfold legendreP2; fun_prop) fun μ hμ => by
      unfold legendreP2
      nlinarith [sq_pos_of_pos (sub_pos.mpr hμ.2)]
  have bound : continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint) <
        3 * continuousMomentumRate W (intervalIntegrable_momentumLoss hint) := by
    have h (μ : ℝ) : W μ * (3 * (1 - μ) - (1 - legendreP2 μ)) =
        3 * (W μ * (1 - μ)) - W μ * (1 - legendreP2 μ) := by ring
    have _hgap : IntervalIntegrable
        (fun μ => 3 * (W μ * (1 - μ)) - W μ * (1 - legendreP2 μ)) volume (-1) 1 :=
      ((intervalIntegrable_momentumLoss hint).const_mul 3).sub (intervalIntegrable_degreeTwoLoss hint)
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
    0 < continuousMomentumRate W (intervalIntegrable_momentumLoss hint) ∧
      0 < continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint) ∧
      angularRateRatio (continuousMomentumRate W (intervalIntegrable_momentumLoss hint))
        (continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint))
        (continuousRates_pos_and_degreeTwoRate_lt W hint hn hs).1.ne' ∈ Set.Ioo 0 3 := by
  obtain ⟨h₁, h₂, bound⟩ := continuousRates_pos_and_degreeTwoRate_lt W hint hn hs
  exact ⟨h₁, h₂, div_pos h₂ h₁, (div_lt_iff₀ h₁).mpr bound⟩

theorem continuousMomentumRate_scale (W : ℝ → ℝ) (s : ℝ)
    (hint : IntervalIntegrable W volume (-1) 1) :
    continuousMomentumRate (fun μ => s * W μ) (intervalIntegrable_momentumLoss (hint.const_mul s)) =
      s * continuousMomentumRate W (intervalIntegrable_momentumLoss hint) := by
  have _hi := intervalIntegrable_momentumLoss hint
  have _hs := _hi.const_mul s
  simp only [continuousMomentumRate, polarCosineAverage, mul_assoc,
    intervalIntegral.integral_const_mul, mul_div_assoc s _ 2]

theorem continuousDegreeTwoRate_scale (W : ℝ → ℝ) (s : ℝ)
    (hint : IntervalIntegrable W volume (-1) 1) :
    continuousDegreeTwoRate (fun μ => s * W μ) (intervalIntegrable_degreeTwoLoss (hint.const_mul s)) =
      s * continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint) := by
  have _hi := intervalIntegrable_degreeTwoLoss hint
  have _hs := _hi.const_mul s
  simp only [continuousDegreeTwoRate, polarCosineAverage, mul_assoc,
    intervalIntegral.integral_const_mul, mul_div_assoc s _ 2]

/-- For the angular-rate interpretation of the factor in Sohn, Lee & Lee,
PRL 132, 246301 (2024), Eq. (4), the ratio is independent of scattering
strength at fixed profile. Physical kernels use positive scaling and rates;
the algebraic identity requires nonzero scale and momentum rate. -/
theorem angularRateRatio_zonal_scale (W : ℝ → ℝ) {s : ℝ} (hs : s ≠ 0)
    (hint : IntervalIntegrable W volume (-1) 1) (hW : continuousMomentumRate W (intervalIntegrable_momentumLoss hint) ≠ 0) :
    let hscaled : continuousMomentumRate (fun μ => s * W μ) (intervalIntegrable_momentumLoss (hint.const_mul s)) ≠ 0 := by
      rw [continuousMomentumRate_scale W s hint]
      exact mul_ne_zero hs hW
    angularRateRatio (continuousMomentumRate (fun μ => s * W μ) (intervalIntegrable_momentumLoss (hint.const_mul s)))
      (continuousDegreeTwoRate (fun μ => s * W μ) (intervalIntegrable_degreeTwoLoss (hint.const_mul s))) hscaled =
    angularRateRatio (continuousMomentumRate W (intervalIntegrable_momentumLoss hint))
        (continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint)) hW := by
  intro hscaled
  unfold angularRateRatio
  rw [continuousMomentumRate_scale W s hint, continuousDegreeTwoRate_scale W s hint, mul_div_mul_left _ _ hs]

/-- Inversion-even zonal profile, nonconstant for `c ≠ 0`. -/
def quadraticZonalKernel (a c μ : ℝ) : ℝ := a + c * μ ^ 2

theorem intervalIntegrable_quadraticZonalKernel (a c : ℝ) :
    IntervalIntegrable (quadraticZonalKernel a c) volume (-1) 1 :=
  Continuous.intervalIntegrable (by unfold quadraticZonalKernel; fun_prop) _ _

theorem quadraticZonalKernel_nonneg (a c μ : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    0 ≤ quadraticZonalKernel a c μ := by
  unfold quadraticZonalKernel
  positivity

/-- The degree-one transport rate samples a different angular moment
than the degree-two rate, even for an inversion-symmetric profile. -/
theorem quadraticZonal_momentumRate (a c : ℝ) :
    continuousMomentumRate (quadraticZonalKernel a c)
      (intervalIntegrable_momentumLoss (intervalIntegrable_quadraticZonalKernel a c)) = a + c / 3 := by
  have hp (μ : ℝ) : quadraticZonalKernel a c μ * (1 - μ) =
      (a + c * μ ^ 2) - (a * μ + c * μ ^ 3) := by
    unfold quadraticZonalKernel
    ring
  have _hi := intervalIntegrable_momentumLoss (intervalIntegrable_quadraticZonalKernel a c)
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
    continuousDegreeTwoRate (quadraticZonalKernel a c)
      (intervalIntegrable_degreeTwoLoss (intervalIntegrable_quadraticZonalKernel a c)) = a + c / 5 := by
  have hp (μ : ℝ) :
      quadraticZonalKernel a c μ * (1 - legendreP2 μ) =
        (3 * a / 2) + (3 * (c - a) / 2) * μ ^ 2 -
          (3 * c / 2) * μ ^ 4 := by
    unfold quadraticZonalKernel legendreP2
    ring
  have _hi := intervalIntegrable_degreeTwoLoss (intervalIntegrable_quadraticZonalKernel a c)
  unfold continuousDegreeTwoRate polarCosineAverage
  simp_rw [hp]
  simp (disch := exact Continuous.intervalIntegrable (by fun_prop) _ _) only
    [intervalIntegral.integral_sub, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow]
  ring

theorem quadraticZonal_degreeTwoRate_pos (a c : ℝ)
    (ha : 0 < a) (hc : 0 ≤ c) :
    0 < continuousDegreeTwoRate (quadraticZonalKernel a c)
      (intervalIntegrable_degreeTwoLoss (intervalIntegrable_quadraticZonalKernel a c)) := by
  rw [quadraticZonal_degreeTwoRate]
  positivity

theorem quadraticZonal_momentumRate_pos (a c : ℝ)
    (ha : 0 ≤ a) (h : 0 < a + c) :
    0 < continuousMomentumRate (quadraticZonalKernel a c)
      (intervalIntegrable_momentumLoss (intervalIntegrable_quadraticZonalKernel a c)) := by
  rw [quadraticZonal_momentumRate]
  linarith

/-- For nonnegative coefficients, the pure quadratic and constant profiles
give the lower and upper bounds, respectively, on `τₘ / τ₂`. -/
theorem quadraticZonal_angularRateRatio_mem_Icc (a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (h : 0 < a + c) :
    angularRateRatio (continuousMomentumRate (quadraticZonalKernel a c)
      (intervalIntegrable_momentumLoss (intervalIntegrable_quadraticZonalKernel a c)))
      (continuousDegreeTwoRate (quadraticZonalKernel a c)
      (intervalIntegrable_degreeTwoLoss (intervalIntegrable_quadraticZonalKernel a c)))
      (quadraticZonal_momentumRate_pos a c ha h).ne' ∈ Set.Icc (3 / 5 : ℝ) 1 := by
  have hpos := quadraticZonal_momentumRate_pos a c ha h
  have h₁ : 0 < a + c / 3 := by rwa [quadraticZonal_momentumRate] at hpos
  rw [angularRateRatio, quadraticZonal_momentumRate, quadraticZonal_degreeTwoRate,
    Set.mem_Icc, le_div_iff₀ h₁, div_le_iff₀ h₁]
  constructor <;> linarith

end QuantumTheory.Models.OrbitalRelaxation
