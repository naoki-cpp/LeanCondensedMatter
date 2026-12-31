import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.CutoffLimit

set_option linter.style.header false

/-!
# Reduction to positive radii and the upper half-plane

Evenness and Schwarz reflection extend any formula for the radial Fourier
resolvent from positive radii and upper-half-plane spectral centers.
Reflection acts on the whole expression, so no branch-cut assumption is needed.
-/

namespace RadialResolvent

open scoped ComplexConjugate

/-- A formula on the upper half-plane determines both branches at every nonzero radius. -/
theorem fourierTransform_eq_iff_upper (v : ℝ) (hv : v ≠ 0) (F : ℝ → ℂ → ℂ) :
    (∀ (c : ℝ) (s : ℂ), ∀ (hc : c ≠ 0) (hs : s.im ≠ 0),
      fourierTransform v c s hv hc (radialDenominator_ne v hs) =
        if 0 < s.im then F |c| s else conj (F |c| (conj s))) ↔
    (∀ (r : ℝ) (s : ℂ), ∀ (hr : 0 < r) (hs : 0 < s.im),
      fourierTransform v r s hv hr.ne' (radialDenominator_ne v hs.ne') = F r s) := by
  constructor
  · intro hfull r s hr hs
    simpa [hs, abs_of_pos hr] using hfull r s hr.ne' hs.ne'
  intro h c s hc hs
  have upper (z : ℂ) (hz : 0 < z.im) : fourierTransform v c z hv hc (radialDenominator_ne v hz.ne') = F |c| z := by
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · rw [abs_of_neg hneg, ← fourierTransform_neg v c z hv hc hz.ne']
      exact h (-c) z (neg_pos.mpr hneg) hz
    · rw [abs_of_pos hpos]
      exact h c z hpos hz
  split
  · exact upper s ‹0 < s.im›
  · rename_i hn
    have hz : 0 < (conj s).im := by
      rw [Complex.conj_im]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hn) hs)
    rw [← upper (conj s) hz, fourierTransform_conj v c (conj s) hv hc hz.ne']
    simp

end RadialResolvent
