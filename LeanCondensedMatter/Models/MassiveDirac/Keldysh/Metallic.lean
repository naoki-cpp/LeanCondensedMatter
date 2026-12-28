import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Dilution
import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Skew
import LeanCondensedMatter.Models.MassiveDirac.Model.Onoda
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Transport on a single metallic circle

[Onoda, Sugimoto and Nagaosa, Eqs. (12)–(16)](https://arxiv.org/pdf/cond-mat/0605580#page=2).
The two diagonal amplitudes refer to one retarded solution. Exchanging the
scattering amplitudes in the collision term leaves the propagators fixed.
-/

namespace QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField

noncomputable section

open Filter
open scoped Topology

/-- Single-circle transport algebra. Let a and b be the diagonal weights of
the lower-band projector, t and u the two diagonal retarded amplitudes, and
L the pole mass. The optical identity fixes L through the total scattering
rate. The first angular harmonic contributes half the product of the bare
Drude and propagation residues. Thus the transport rate is strictly positive
even at equal phase. Exchanging the amplitudes conjugates the dressed term. -/
theorem single_circle_transport {a b L B : ℝ} {t u : ℂ}
    (hL : 0 < L) (hB : 0 < B)
    (hopt : L * (a ^ 2 * Complex.normSq t + b ^ 2 * Complex.normSq u) = 1) :
    let w := t * star u
    let K := L * a * b
    let C := B * K / 2
    let z := dressed w C K
    2 * (K * w.re) ≤ 1 ∧ 1 - w * K ≠ 0 ∧ 1 - star w * K ≠ 0 ∧
      0 < B + 2 * z.re ∧
      (1 - K * w.re) * (2 * z.im) = (K * w.im) * (B + 2 * z.re) ∧
      dressed (star w) C K = star z := by
  intro w K C z
  have hrate : 2 * (K * w.re) ≤ 1 := by
    rw [← hopt]
    have h := mul_nonneg hL.le (add_nonneg (sq_nonneg (a * t.re - b * u.re))
      (sq_nonneg (a * t.im - b * u.im)))
    simp only [w, K, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.normSq_apply]
    linarith only [h]
  have hx : 0 < 1 - K * w.re := by linarith
  have hk : 1 - w * (K : ℂ) ≠ 0 := by
    intro hz
    have h := congrArg Complex.re hz
    simp at h
    linarith
  have hs : star (1 - w * (K : ℂ)) = 1 - star w * (K : ℂ) := by
    simp [mul_comm]
  have hk' : 1 - star w * (K : ℂ) ≠ 0 := hs ▸ star_ne_zero.mpr hk
  have hz : z * (1 - w * (K : ℂ)) = w * C := div_mul_cancel₀ _ hk
  have hC : 2 * C = B * K := by dsimp only [C]; ring
  have h : ((B : ℂ) + 2 * z) * (1 - w * K) = B := by
    have hC' : 2 * (C : ℂ) = (B : ℂ) * K := by exact_mod_cast hC
    linear_combination 2 * hz + w * hC'
  have hre : (B + 2 * z.re) * (1 - K * w.re) +
      (2 * z.im) * (K * w.im) = B := by
    have e := congrArg Complex.re h
    simp at e
    linarith only [e]
  have him : (1 - K * w.re) * (2 * z.im) = (K * w.im) * (B + 2 * z.re) := by
    have e := congrArg Complex.im h
    simp at e
    linarith only [e]
  refine ⟨hrate, hk, hk', ?_, him, ?_⟩
  · have he : (B + 2 * z.re) * ((1 - K * w.re) ^ 2 + (K * w.im) ^ 2) =
        B * (1 - K * w.re) := by
      linear_combination (1 - K * w.re) * hre - (K * w.im) * him
    by_contra! hle
    have hnon := mul_nonpos_of_nonpos_of_nonneg hle
      (add_nonneg (sq_nonneg (1 - K * w.re)) (sq_nonneg (K * w.im)))
    rw [he] at hnon
    exact (mul_pos hB hx).not_ge hnon
  · dsimp only [z, dressed]
    rw [star_div₀, hs, star_mul]
    simp [w, mul_comm]

end
end QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField
