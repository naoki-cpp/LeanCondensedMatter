import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Dilution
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

open QuantumTheory.Transport
open Complex (I)
open Filter
open scoped Topology

variable (D : FieldResponse)

/-- Common denominator after clearing both single-impurity factors in the
upper circular channel. The diagonal loop is evaluated at the actual density. -/
def transportDenominator (μ : ℝ) (k : ℂ) (hr : D.LoopRegular .retarded μ) : ℂ :=
  let G := D.loop .retarded μ hr
  let u := (D.strength : ℂ)
  (1 - u * G 0 0) * star (1 - u * G 1 1) - u ^ 2 * k

/-- At a positive density the extrinsic Hall response is the imaginary
ladder correction plus only the occupied field insertions. The constants
C, δ and S may be shared over a closed density interval. -/
theorem hall_sub_intrinsic_le {a μ n₀ C δ S ε : ℝ} (hM : D.IsMetallicResponse a μ)
    (hq : D.charge ≠ 0) (hn₀ : 0 < n₀) (hn : n₀ ≤ D.density)
    (hs : D.response.SeaIntegrable a μ D.cutoff)
    (hr : D.response.intrinsic.SeaIntegrable a μ D.cutoff)
    (hδ : 0 < δ) (hd : δ ≤ ‖D.transportDenominator μ (D.upperPair μ hM.pair) (D.loopRegular (hM.equilibrium μ Set.right_mem_uIcc) .retarded)‖)
    (hC : ‖(D.moments hq a μ (hM.momentIntegrable hs)).upper‖ ≤ C)
    (hε : 2 * D.strength ^ 2 * C ≤ ε * (δ * n₀))
    (hsea : ∀ i j, ‖D.response.sigmaII i j a μ D.hbar D.cutoff (hs i j) -
      D.response.intrinsic.sigmaII i j a μ D.hbar D.cutoff (hr i j)‖ ≤ S) :
    |D.response.hall a μ D.charge D.hbar D.cutoff hq hM.surfaceIntegrable hs -
      D.response.intrinsic.hall a μ D.charge D.hbar D.cutoff hq hM.measured hr| ≤
      ε + ‖dimensionlessSheetConductivity D.charge D.hbar hq‖ * S := by
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  have hn' := hn₀.trans_le hn
  let k := D.upperPair μ hM.pair
  let m := D.moments hq a μ (hM.momentIntegrable hs)
  let G := D.loop .retarded μ (D.loopRegular (hM.equilibrium μ Set.right_mem_uIcc) .retarded)
  let u := (D.strength : ℂ)
  let A := (1 - u * G 0 0) * star (1 - u * G 1 1)
  have ha : D.weight μ * A = u ^ 2 := by
    obtain ⟨h₀, h₁, hw⟩ := D.weight_eq (hM.equilibrium μ Set.right_mem_uIcc) hn'
    unfold A
    rw [hw, mul_mul_mul_comm, div_mul_cancel₀ _ h₀, mul_comm (star _), ← star_mul,
      div_mul_cancel₀ _ h₁, show star (D.strength : ℂ) = D.strength by simp, sq]
  have he : D.transportDenominator μ k (D.loopRegular (hM.equilibrium μ Set.right_mem_uIcc) .retarded) = (1 - D.weight μ * k) * A := by
    change A - u ^ 2 * k = _
    rw [sub_mul, one_mul, mul_right_comm (D.weight μ), ha]
  have hd' : D.transportDenominator μ k (D.loopRegular (hM.equilibrium μ Set.right_mem_uIcc) .retarded) ≠ 0 := norm_pos_iff.mp (hδ.trans_le hd)
  rw [he] at hd'
  have hk := left_ne_zero_of_mul hd'
  let z := dressed (D.weight μ) m.upper k
  let L := dimensionlessSheetConductivity D.charge D.hbar hq
  let T := fun i j => D.response.sigmaII i j a μ D.hbar D.cutoff (hs i j)
  let T₀ := fun i j => D.response.intrinsic.sigmaII i j a μ D.hbar D.cutoff (hr i j)
  let H := fun f : Fin 2 → Fin 2 → ℂ => (L ((f 0 1 - f 1 0) / 2)).re
  let B := fun i j => D.responseIntegral i (D.surface j μ 0) (hM.measured i j)
  have scaled (f : Fin 2 → Fin 2 → ℂ) : (D.sheet hq 1 f).re = D.density * H f := by
    change ((D.density : ℂ) * L ((f 0 1 - f 1 0) / 2)).re = _
    simp [H]
  let R := fun i j => D.response.sigmaI i j μ D.hbar D.cutoff (hM.surfaceIntegrable i j)
  have hx : D.density * (H (R + T) - H (B + T₀) - (H T - H T₀)) = 2 * z.im := by
    have h := congrArg Complex.re (hM.moments_eq_sheet hn' hq hs hk 1).symm
    change (D.sheet hq 1 (R + T)).re = (D.sheet hq 1 B + -I * z + star (-I * z) + D.sheet hq 1 T).re at h
    have hb := congrArg Complex.re (map_add (D.sheet hq 1) B T₀)
    simp only [Complex.add_re, scaled, Complex.star_def, Complex.conj_re,
      neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg] at h hb
    linarith only [h, hb]
  have hz : ‖z‖ * ‖D.transportDenominator μ k (D.loopRegular (hM.equilibrium μ Set.right_mem_uIcc) .retarded)‖ = D.strength ^ 2 * ‖m.upper‖ := by
    dsimp only [z]
    rw [← norm_mul, he, ← mul_assoc, dressed_mul m.upper hk, mul_right_comm, ha]
    unfold u
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hbound : |H (R + T) - H (B + T₀) - (H T - H T₀)| ≤ ε := by
    apply le_of_mul_le_mul_right _ (mul_pos hδ hn₀)
    refine le_trans ?_ hε
    rw [mul_comm δ, ← mul_assoc]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) hd hδ.le
      (by positivity)).trans ?_
    rw [mul_comm _ D.density, ← abs_of_pos hn', ← abs_mul, hx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Complex.abs_im_le_norm z) zero_le_two) (norm_nonneg _)).trans ?_
    rw [mul_assoc, hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hC (by positivity)
  change |H (R + T) - H (B + T₀)| ≤ _
  have ht := abs_sub_le (H (R + T) - H (B + T₀)) (H T - H T₀) 0
  simp only [sub_zero] at ht
  exact ht.trans (add_le_add hbound (D.response.hall_sea_le D.charge hq hs hr hsea))

/-- A nonempty interval of scattering strengths at fixed scalar potential.
Write γ for the Born scale per density from
[Onoda et al., Fig. 5](https://arxiv.org/pdf/0712.0210#page=10).
A common bound at positive regulator passes to each DC boundary, with no
uniform convergence requirement. The threshold on n₀ controls the surface
error by ε. The second term retains the entire finite-cutoff sea correction. -/
theorem intrinsic_window {X : ℝ → ℝ → FieldResponse} {params : HamiltonianParameters}
    {a μ q hbar P u n₀ n₁ C δ F ε γ : ℝ} {total reference : ℝ → ℝ}
    [NeZero hbar] (hmass : 0 < params.effectiveMass) (hμ : |μ| < |params.exchangeSplitting|)
    (hq : q ≠ 0) (hδ : 0 < δ)
    (hu₀ : u ≠ 0) (hγ : γ * hbar ^ 2 = params.effectiveMass * u ^ 2)
    (hn₀ : 0 < n₀) (hw : n₀ < n₁) (hε : 2 * u ^ 2 * C ≤ ε * (δ * n₀))
    (hr : ∀ n ∈ Set.Icc n₀ n₁, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      let D := X n η
      D.params = params ∧ D.charge = q ∧ D.hbar = hbar ∧ D.cutoff = P ∧
      D.strength = u ∧ D.density = n ∧ D.broadening = η ∧
      ∃ hM : D.IsMetallicResponse a μ,
      ∃ hF : ∀ i j, D.response.SeaBound i j a μ D.cutoff F,
      δ ≤ ‖D.transportDenominator μ (D.upperPair μ hM.pair) (D.loopRegular (hM.equilibrium μ Set.right_mem_uIcc) .retarded)‖ ∧
      ‖(D.moments hq a μ (hM.momentIntegrable fun i j => (hF i j).total)).upper‖ ≤ C)
    (ht : ∀ n ∈ Set.Icc n₀ n₁, ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 (total n)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ hI hII,
        f η = (X n η).response.hall a μ q hbar P hq hI hII)
    (hi : ∀ n ∈ Set.Icc n₀ n₁, ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 (reference n)) ∧
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∃ hI hII,
        f η = (X n η).response.intrinsic.hall a μ q hbar P hq hI hII) :
    μ - lowerBandMinimum params ∈
      Set.Ioo (resonanceEnergy params - 2 * |params.exchangeSplitting|) (resonanceEnergy params) ∧
    (Set.Ioo (γ * n₀) (γ * n₁)).Nonempty ∧
    ∀ n : ℝ, γ * n ∈ Set.Icc (γ * n₀) (γ * n₁) → |total n - reference n| ≤ ε +
      ‖dimensionlessSheetConductivity q hbar hq‖ *
      (|bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar)| *
        (P * (2 * F * |μ - a| * (2 * Real.pi)) * P)) := by
  have hpos : 0 < γ := by
    apply (mul_pos_iff_of_pos_left (sq_pos_of_ne_zero (NeZero.ne hbar))).mp
    rw [mul_comm, hγ]
    exact mul_pos hmass (sq_pos_of_ne_zero hu₀)
  refine ⟨(mem_resonance_iff params μ).mpr hμ,
    Set.nonempty_Ioo.mpr (mul_lt_mul_of_pos_left hw hpos), ?_⟩
  intro n hwin
  have hn : n ∈ Set.Icc n₀ n₁ :=
    ⟨le_of_mul_le_mul_left hwin.1 hpos, le_of_mul_le_mul_left hwin.2 hpos⟩
  obtain ⟨f, hf, hft⟩ := ht n hn
  obtain ⟨g, hg, hgt⟩ := hi n hn
  apply le_of_tendsto (hf.sub hg).abs
  filter_upwards [hr n hn, hft, hgt] with η h he he'
  obtain ⟨_, _, he⟩ := he
  obtain ⟨_, _, he'⟩ := he'
  change |f η - g η| ≤ _
  rw [he, he']
  let Y := X n η
  obtain ⟨_, hq', hh, hP, hu, hd, _, hY, hF, hgap, hC⟩ := h
  subst q hbar P u
  have hnY : n₀ ≤ Y.density := by rw [hd]; exact hn.1
  exact Y.hall_sub_intrinsic_le hY hq hn₀ hnY (fun i j => (hF i j).total)
    (fun i j => (hF i j).reference) hδ hgap hC hε fun i j =>
    Y.response.norm_sigmaII_sub_intrinsic_le i j
      (hbar := Y.hbar) (hY.response μ Set.right_mem_uIcc 0).cutoff_pos (hF i j)

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
