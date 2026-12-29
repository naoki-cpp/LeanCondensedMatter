import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Circular
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Dilution
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Metallic
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Skew
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.TMatrix
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Vertex
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import LeanCondensedMatter.Models.RashbaExchange.Model.Resonance
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import LeanCondensedMatter.Transport.Keldysh.Intrinsic
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Intrinsic response in the metallic Rashba-exchange regime

Use the comparison of [Onoda, Sugimoto and Nagaosa, Fig. 2(b)](https://arxiv.org/pdf/cond-mat/0605580#page=3).
Keep the equilibrium self-energy, both physical currents, the cutoff and
occupation. Set only the field-induced self-energies to zero. At finite
cutoff the same-side field insertions are estimated explicitly.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse

noncomputable section

open QuantumTheory.Transport MeasureTheory ContinuousLinearMap
open Complex (I)
open Filter
open scoped Interval Topology

variable (D : FieldResponse)

/-- Common denominator after clearing both single-impurity factors in the
upper circular channel. The diagonal loop is evaluated at the actual density. -/
def transportDenominator (μ : ℝ) (k : ℂ) : ℂ :=
  let G := D.loop .retarded μ
  let u := (D.strength : ℂ)
  (1 - u * G 0 0) * star (1 - u * G 1 1) - u ^ 2 * k

private theorem clear_weight {μ : ℝ} (sol : D.SolvesAt μ) (hn : 0 < D.density)
    (k : ℂ) (hd : D.transportDenominator μ k ≠ 0) :
    1 - D.weight μ * k ≠ 0 ∧
    ∀ c : ℂ, dressed (D.weight μ) c k * D.transportDenominator μ k =
      (D.strength : ℂ) ^ 2 * c := by
  let G := D.loop .retarded μ
  let u := (D.strength : ℂ)
  let A := (1 - u * G 0 0) * star (1 - u * G 1 1)
  have ha : D.weight μ * A = u ^ 2 := (D.weight_mul sol hn).2.2
  have he : D.transportDenominator μ k = (1 - D.weight μ * k) * A := by
    change A - u ^ 2 * k = _
    rw [← ha]
    ring
  have hk : 1 - D.weight μ * k ≠ 0 := by
    intro h
    rw [he, h, zero_mul] at hd
    exact hd rfl
  refine ⟨hk, fun c => ?_⟩
  rw [he, ← mul_assoc, dressed_mul c hk, mul_right_comm, ha]

/-- At a positive density the extrinsic Hall response is the imaginary
ladder correction plus only the occupied field insertions. The constants
C, δ and S may be shared over a closed density interval. -/
theorem hall_sub_intrinsic_le {a μ n₀ C δ S ε : ℝ} (sol : D.SolvesAt μ)
    (hq : D.charge ≠ 0) (hn₀ : 0 < n₀) (hn : n₀ ≤ D.density)
    {b c : Fin 2 → ℂ} {k l : ℂ}
    (hm : ∀ j, D.CircularMoments j μ (b j) (c j) k l)
    (hr : ∀ j, D.IsResponseAt sol j)
    (hu : ∀ j, ∃ x y : ℂ, D.surfaceSelfEnergy j μ = x • raising + y • lowering)
    (hf : ∀ i j, DiskIntegrable D.cutoff (D.measured i (D.surface j μ 0)))
    (hg : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising)))
    (hδ : 0 < δ) (hd : δ ≤ ‖D.transportDenominator μ k‖)
    (hC : ‖(D.moments a μ b k).upper‖ ≤ C)
    (hε : 2 * D.strength ^ 2 * C ≤ ε * (δ * n₀))
    (hsea : ∀ i j, ‖D.response.sigmaII i j a μ D.hbar D.cutoff -
      D.response.intrinsic.sigmaII i j a μ D.hbar D.cutoff‖ ≤ S) :
    |D.response.hall a μ D.charge D.hbar D.cutoff -
      D.response.intrinsic.hall a μ D.charge D.hbar D.cutoff| ≤
      ε + ‖dimensionlessSheetConductivity D.charge D.hbar‖ * S := by
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  have hn' := hn₀.trans_le hn
  have hd' : D.transportDenominator μ k ≠ 0 := norm_pos_iff.mp (hδ.trans_le hd)
  obtain ⟨hk, he⟩ := D.clear_weight sol hn' k hd'
  have hl : 1 - star (D.weight μ) * l ≠ 0 := by
    have h : star (1 - D.weight μ * k) = 1 - star (D.weight μ) * l := by
      rw [star_sub, star_one, star_mul, mul_comm (star k), ← ((hm 0).adjoint sol).2]
    rw [← h]
    exact star_ne_zero.mpr hk
  have hv := fun j => (hm j).surfaceSelfEnergy_eq (hr j) hn' hk hl (hu j)
  let m := D.moments a μ b k
  let z := dressed (D.weight μ) m.upper k
  let L := dimensionlessSheetConductivity D.charge D.hbar
  let T := fun i j => D.response.sigmaII i j a μ D.hbar D.cutoff
  let T₀ := fun i j => D.response.intrinsic.sigmaII i j a μ D.hbar D.cutoff
  let H := fun f : Fin 2 → Fin 2 → ℂ => (L ((f 0 1 - f 1 0) / 2)).re
  let B := fun i j => D.responseIntegral i (D.surface j μ 0)
  have add (f g : Fin 2 → Fin 2 → ℂ) : H (f + g) = H f + H g := by
    unfold H
    simp only [Pi.add_apply, ← Complex.add_re, ← map_add]
    exact congrArg (fun z : ℂ => (L z).re) (by ring)
  have scaled (f : Fin 2 → Fin 2 → ℂ) : (D.sheet 1 f).re = D.density * H f := by
    change ((D.density : ℂ) * L ((f 0 1 - f 1 0) / 2)).re = _
    simp [H]
  let R := fun i j => D.response.sigmaI i j μ D.hbar D.cutoff
  have hx : D.density * (H (R + T) - H (B + T₀) - (H T - H T₀)) = 2 * z.im := by
    have h := congrArg Complex.re (D.sheet_eq_total 1 a μ sol hq b c k l hm hk hv hf hg)
    change (D.sheet 1 (R + T)).re = (D.sheet 1 B + -I * z + star (-I * z) + D.sheet 1 T).re at h
    simp only [Complex.add_re, scaled, Complex.star_def, Complex.conj_re,
      neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h
    rw [add B T₀]
    linarith only [h]
  have hz : ‖z‖ * ‖D.transportDenominator μ k‖ = D.strength ^ 2 * ‖m.upper‖ := by
    dsimp only [z]
    rw [← norm_mul, he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbound : |H (R + T) - H (B + T₀) - (H T - H T₀)| ≤
      ε := by
    apply le_of_mul_le_mul_right _ (mul_pos hδ hn₀)
    refine le_trans ?_ hε
    rw [mul_comm δ, ← mul_assoc]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hd hδ.le
      (by positivity)).trans ?_
    rw [mul_comm _ D.density, ← abs_of_pos hn', ← abs_mul, hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ 2 * ‖z‖ * ‖D.transportDenominator μ k‖ := by
        gcongr
        exact Complex.abs_im_le_norm z
      _ = 2 * D.strength ^ 2 * ‖m.upper‖ := by rw [mul_assoc, hz, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  change |H (R + T) - H (B + T₀)| ≤ _
  have ht := abs_sub_le (H (R + T) - H (B + T₀)) (H T - H T₀) 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add hbound (D.response.hall_sea_le D.charge hsea))

/-- Uniform estimates needed on a family of finite-width solutions.
C controls the two undressed RA readouts, δ separates the transport
denominator from zero and F bounds each same-side field insertion before
integration. The occupation interval and the disk are shared. -/
structure RegularResponse (D : FieldResponse) (a μ C δ F : ℝ) : Prop
    extends IsMetallicResponse D a μ where
  occupied_interval : a < μ
  cutoff : ∀ x y, bandEnergy D.params .lower x y = μ →
    x ^ 2 + y ^ 2 < D.cutoff ^ 2
  gap : δ ≤ ‖D.transportDenominator μ (D.upperPair μ)‖
  contraction : ‖(D.projected a μ).upper‖ ≤ C
  total : ∀ i j, DiskIntegrable D.cutoff (fun x y => D.response.seaKernel i j a μ (x, y))
  reference : ∀ i j, DiskIntegrable D.cutoff (fun x y => D.response.intrinsic.seaKernel i j a μ (x, y))
  occupied : ∀ i j, ∀ p ∈ Set.uIcc 0 D.cutoff, ∀ θ : ℝ,
    let x := p * Real.cos θ
    let y := p * Real.sin θ
    IntervalIntegrable (D.response.occupied i j (x, y)) volume a μ ∧
    IntervalIntegrable (D.response.intrinsic.occupied i j (x, y)) volume a μ
  field : ∀ i j, ∀ p ∈ Set.uIcc 0 D.cutoff, ∀ θ : ℝ, ∀ E ∈ Set.uIcc a μ, ∀ s,
    ‖D.response.fieldTrace i j s (p * Real.cos θ, p * Real.sin θ) E‖ ≤ F

/-- A nonempty interval of scattering strengths at fixed scalar potential.
Write γ for the Born scale per density from
[Onoda et al., Fig. 5](https://arxiv.org/pdf/0712.0210#page=10).
A common bound at positive regulator passes to each DC boundary, with no
uniform convergence requirement. The threshold on n₀ controls the surface
error by ε. The second term retains the entire finite-cutoff sea correction. -/
theorem intrinsic_window {X : ℝ → ℝ → FieldResponse} {params : HamiltonianParameters}
    {a μ q hbar P u n₀ n₁ C δ F ε γ : ℝ} {total reference : ℝ → ℝ}
    (hmass : 0 < params.effectiveMass) (hμ : |μ| < |params.exchangeSplitting|)
    (hq : q ≠ 0) (hδ : 0 < δ)
    (hu₀ : u ≠ 0) (hbar₀ : 0 < hbar) (hγ : γ * hbar ^ 2 = params.effectiveMass * u ^ 2)
    (hn₀ : 0 < n₀) (hw : n₀ < n₁) (hε : 2 * u ^ 2 * C ≤ ε * (δ * n₀))
    (hr : ∀ n ∈ Set.Icc n₀ n₁, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      let D := X n η
      D.params = params ∧ D.charge = q ∧ D.hbar = hbar ∧ D.cutoff = P ∧
      D.strength = u ∧ D.density = n ∧ D.broadening = η ∧ D.RegularResponse a μ C δ F)
    (ht : ∀ n ∈ Set.Icc n₀ n₁, Tendsto
      (fun η => (X n η).response.hall a μ q hbar P) (𝓝[>] 0) (𝓝 (total n)))
    (hi : ∀ n ∈ Set.Icc n₀ n₁, Tendsto
      (fun η => (X n η).response.intrinsic.hall a μ q hbar P) (𝓝[>] 0) (𝓝 (reference n))) :
    μ - lowerBandMinimum params ∈
      Set.Ioo (resonanceEnergy params - 2 * |params.exchangeSplitting|) (resonanceEnergy params) ∧
    (Set.Ioo (γ * n₀) (γ * n₁)).Nonempty ∧
    ∀ n : ℝ, γ * n ∈ Set.Icc (γ * n₀) (γ * n₁) → |total n - reference n| ≤ ε +
      ‖dimensionlessSheetConductivity q hbar‖ *
      (|bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar)| *
        (P * (2 * F * |μ - a| * (2 * Real.pi)) * P)) := by
  have hpos : 0 < γ := by
    by_contra! h
    have hle := mul_nonpos_of_nonpos_of_nonneg h (sq_pos_of_pos hbar₀).le
    rw [hγ] at hle
    exact (mul_pos hmass (sq_pos_of_ne_zero hu₀)).not_ge hle
  refine ⟨(mem_resonance_iff params μ).mpr hμ,
    Set.nonempty_Ioo.mpr (mul_lt_mul_of_pos_left hw hpos), ?_⟩
  intro n hwin
  have hn : n ∈ Set.Icc n₀ n₁ :=
    ⟨le_of_mul_le_mul_left hwin.1 hpos, le_of_mul_le_mul_left hwin.2 hpos⟩
  apply le_of_tendsto ((ht n hn).sub (hi n hn)).abs
  filter_upwards [hr n hn] with η h
  let Y := X n η
  obtain ⟨_, hq', hh, hP, hu, hd, _, hY⟩ := h
  have he : μ ∈ Set.uIcc a μ := Set.right_mem_uIcc
  have sol := hY.equilibrium μ he
  have hy := hY.response μ he
  have hqY : Y.charge ≠ 0 := by rw [hq']; exact hq
  have hnY : n₀ ≤ Y.density := by rw [hd]; exact hn.1
  have heY : 2 * Y.strength ^ 2 * C ≤ ε * (δ * n₀) := by rw [hu]; exact hε
  have hsea := fun i j => Y.response.norm_sigmaII_sub_intrinsic_le i j
    (hbar := Y.hbar) (hy 0).cutoff_pos (hY.total i j) (hY.reference i j)
    (hY.occupied i j) (hY.field i j)
  have hm := Y.canonical_moments μ sol hY.surface hY.pair
  have hle := Y.hall_sub_intrinsic_le sol hqY hn₀ hnY hm hy hY.plane hY.measured
    hY.upper hδ hY.gap hY.contraction heY hsea
  rw [hq', hh, hP] at hle
  exact hle

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
