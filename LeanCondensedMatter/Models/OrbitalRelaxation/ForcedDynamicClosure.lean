import LeanCondensedMatter.Models.OrbitalRelaxation.DynamicClosure
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option linter.style.header false

/-!
# Residual tolerance of the two-mode orbital kinetic equation

The polarization–quadrupole coupling is skew with respect to the quadratic
energy `P² + A Q²`, and the degree-two loss term is dissipative. Thus an omitted
mode contributes through its actual projected forcing, measured in the same
weighted norm. The estimate is on a finite observation interval; it does not
show that the omitted modes are small.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open MeasureTheory

/-- The weighted amplitude of a forced two-mode trajectory grows by no more
than the observation time times the weighted residual bound. -/
theorem twoMode_amplitude_le_of_residual (P Q f g : ℝ → ℝ) {A d C T t : ℝ}
    (hA : 0 < A) (hd : 0 ≤ d) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hP : ∀ s ∈ Set.Icc 0 T, HasDerivAt P (-A * Q s + f s) s)
    (hQ : ∀ s ∈ Set.Icc 0 T, HasDerivAt Q (P s - d * Q s + g s) s)
    (hfg : ∀ s ∈ Set.Icc 0 T, Real.sqrt (f s ^ 2 + A * g s ^ 2) ≤ C) :
    Real.sqrt (P t ^ 2 + A * Q t ^ 2) ≤
      Real.sqrt (P 0 ^ 2 + A * Q 0 ^ 2) + C * t := by
  let E (s : ℝ) := P s ^ 2 + A * Q s ^ 2
  have he (s : ℝ) : 0 ≤ E s := add_nonneg (sq_nonneg _) (mul_nonneg hA.le (sq_nonneg _))
  have ht : t ∈ Set.Icc 0 T := ⟨ht0, htT⟩
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht0.trans htT⟩
  have hC : 0 ≤ C := (Real.sqrt_nonneg _).trans (hfg 0 h0)
  let Δ (s : ℝ) := 2 * (P s * f s + A * Q s * g s) - 2 * A * d * Q s ^ 2
  have hE (s : ℝ) (hs : s ∈ Set.Icc 0 T) : HasDerivAt E (Δ s) s := by
    apply (((hP s hs).pow 2).add (((hQ s hs).pow 2).const_mul A)).congr_deriv
    simp only [Δ, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one]
    ring
  have hwork (s : ℝ) (hs : s ∈ Set.Icc 0 T) : P s * f s + A * Q s * g s ≤
      Real.sqrt (E s) * C := by
    have hsq : (P s * f s + A * Q s * g s) ^ 2 ≤ E s * (f s ^ 2 + A * g s ^ 2) := calc
      (P s * f s + A * Q s * g s) ^ 2 =
          E s * (f s ^ 2 + A * g s ^ 2) - A * (P s * g s - Q s * f s) ^ 2 := by
        dsimp only [E]
        ring
      _ ≤ _ := sub_le_self _ (mul_nonneg hA.le (sq_nonneg _))
    calc
      _ ≤ |P s * f s + A * Q s * g s| := le_abs_self _
      _ ≤ Real.sqrt (E s * (f s ^ 2 + A * g s ^ 2)) := Real.abs_le_sqrt hsq
      _ = Real.sqrt (E s) * Real.sqrt (f s ^ 2 + A * g s ^ 2) := Real.sqrt_mul (he s) _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hfg s hs) (Real.sqrt_nonneg _)
  change Real.sqrt (E t) ≤ Real.sqrt (E 0) + C * t
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let N (s : ℝ) := Real.sqrt (E s + ε ^ 2)
  have hn (s : ℝ) : 0 < N s := Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (he s) (sq_pos_of_pos hε))
  let G (s : ℝ) := N s - C * s
  have hg (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      HasDerivAt G (Δ s / (2 * N s) - C) s :=
    ((((hE s hs).add_const (ε ^ 2)).sqrt
      (add_pos_of_nonneg_of_pos (he s) (sq_pos_of_pos hε)).ne').sub ((hasDerivAt_id s).const_mul C))
      |>.congr_deriv (by ring)
  have hanti : AntitoneOn G (Set.Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (f' := fun s => Δ s / (2 * N s) - C)
    · intro s hs
      exact (hg s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hg s (interior_subset hs)).hasDerivWithinAt
    · intro s hs
      apply sub_nonpos.mpr
      apply (div_le_iff₀ (mul_pos (by norm_num) (hn s))).2
      have hle : Real.sqrt (E s) ≤ N s := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have hw := (hwork s (interior_subset hs)).trans (mul_le_mul_of_nonneg_right hle hC)
      have hdiss : 0 ≤ 2 * A * d * Q s ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hA.le) hd) (sq_nonneg _)
      dsimp only [Δ]
      linarith only [hw, hdiss]
  have hNt : N t ≤ N 0 + C * t := by
    have h := hanti h0 ht ht0
    dsimp only [G] at h
    linarith only [h]
  have hN0 : N 0 ≤ Real.sqrt (E 0) + ε := by
    apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) hε.le)).2
    nlinarith only [Real.sq_sqrt (he 0), mul_nonneg (Real.sqrt_nonneg (E 0)) hε.le]
  have hEt : Real.sqrt (E t) ≤ N t :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  linarith only [hEt, hNt, hN0]

/-- Compare a forced projected trajectory to an exact unforced two-mode
trajectory. No damping regime or initial matching is assumed. -/
theorem twoMode_amplitudeError_le_of_residual (P Q p q f g : ℝ → ℝ) {A d C T t : ℝ}
    (hA : 0 < A) (hd : 0 ≤ d) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hP : ∀ s ∈ Set.Icc 0 T, HasDerivAt P (-A * Q s + f s) s)
    (hQ : ∀ s ∈ Set.Icc 0 T, HasDerivAt Q (P s - d * Q s + g s) s)
    (hp : ∀ s ∈ Set.Icc 0 T, HasDerivAt p (-A * q s) s)
    (hq : ∀ s ∈ Set.Icc 0 T, HasDerivAt q (p s - d * q s) s)
    (hfg : ∀ s ∈ Set.Icc 0 T, Real.sqrt (f s ^ 2 + A * g s ^ 2) ≤ C) :
    Real.sqrt ((P t - p t) ^ 2 + A * (Q t - q t) ^ 2) ≤
      Real.sqrt ((P 0 - p 0) ^ 2 + A * (Q 0 - q 0) ^ 2) + C * t := by
  exact twoMode_amplitude_le_of_residual (fun s => P s - p s) (fun s => Q s - q s)
    f g hA hd ht0 htT
    (fun s hs => ((hP s hs).sub (hp s hs)).congr_deriv (by ring))
    (fun s hs => ((hQ s hs).sub (hq s hs)).congr_deriv (by ring)) hfg

/-- A prepared unforced reference in the continuous zonal model transfers
its quasistationary polarization estimate to the forced projected trajectory.
The extra terms account for the actual weighted initial mismatch and
the residual accumulated over the finite observation window. -/
theorem polarization_error_le_of_forced_continuousZonalDynamics
    (W P Q p q f g : ℝ → ℝ) (axis : Fin 3) (ℏ c₁ c₂ r : ℝ) [_hbar_ne : NeZero ℏ] {C T t : ℝ}
    (hint : IntervalIntegrable W volume (-1) 1)
    (hn : ∀ μ ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ W μ)
    (hs : 0 < volume (Function.support W ∩ Set.Ioo (-1 : ℝ) 1))
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    let A := orbitalRate axis ℏ 1 c₁ c₂ r
    let d := continuousDegreeTwoRate W (intervalIntegrable_degreeTwoLoss hint)
    let _hd : 0 < d := (continuousRates_pos_and_degreeTwoRate_lt W hint hn hs).2.1
    let Γ := orbitalRate axis ℏ d⁻¹ c₁ c₂ r
    0 < A →
    (∀ s ∈ Set.Icc 0 T, HasDerivAt P (-A * Q s + f s) s) →
    (∀ s ∈ Set.Icc 0 T, HasDerivAt Q (P s - d * Q s + g s) s) →
    (∀ s, 0 ≤ s → HasDerivAt p (-A * q s) s) →
    (∀ s, 0 ≤ s → HasDerivAt q (p s - d * q s) s) →
    (∀ s ∈ Set.Icc 0 T, Real.sqrt (f s ^ 2 + A * g s ^ 2) ≤ C) →
    q 0 = p 0 / d →
    |P t - p 0 * Real.exp (-(Γ * t))| ≤
      Real.sqrt ((P 0 - p 0) ^ 2 + A * (Q 0 - q 0) ^ 2) + C * t +
        Real.sqrt (A * (p 0 ^ 2 + A * q 0 ^ 2)) / d * (1 - Real.exp (-(Γ * t))) := by
  intro A d hd Γ hA hP hQ hp hq hfg hinit
  have htrack := twoMode_amplitudeError_le_of_residual P Q p q f g hA hd.le ht0 htT hP hQ
    (fun s hs' => hp s hs'.1) (fun s hs' => hq s hs'.1) hfg
  have habs : |P t - p t| ≤ Real.sqrt ((P t - p t) ^ 2 + A * (Q t - q t) ^ 2) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (mul_nonneg hA.le (sq_nonneg _)))
  have hsimpl := polarization_error_le_of_continuousZonalDynamics W p q axis ℏ c₁ c₂ r
    hint hn hs hA hp hq hinit t ht0
  exact (abs_sub_le _ (p t) _).trans (add_le_add (habs.trans htrack) hsimpl)

end QuantumTheory.Models.OrbitalRelaxation
