import LeanCondensedMatter.Models.Heisenberg
import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

set_option linter.style.header false

/-!
# Exact finite-ring one-magnon spectrum

The positive-exponent Fourier convention labels modes by `q : ZMod N`.
Energies are measured relative to the polarized energy in the bond-once convention.
Source: Stancil-Prabhakar, Section 2.5, equations (2.90)-(2.94).
The small-wavevector limit concerns the dispersion expression, not a limit of spin states.
-/

namespace Models.Heisenberg

open QuantumTheory.SpinHalf
open scoped BigOperators InnerProductSpace Topology

noncomputable section
variable {N : ℕ} [NeZero N]

/-- Exact full-spin one-magnon eigenstates, using the isometric one-magnon embedding. -/
theorem excitationHamiltonian_fourierMode (hN : 2 < N) (J : ℝ) (q : ZMod N) :
    excitationHamiltonian J (oneMagnonEmbedding (ZMod.fourierMode q)) =
      (ZMod.cyclicLaplacianEigenvalue J q : ℂ) • oneMagnonEmbedding (ZMod.fourierMode q) := by
  have h := LinearMap.congr_fun
    (excitationHamiltonian_comp_oneMagnonEmbedding hN J) (ZMod.fourierMode q)
  change excitationHamiltonian J (oneMagnonEmbedding (ZMod.fourierMode q)) =
    oneMagnonEmbedding (ZMod.cyclicLaplacian J (ZMod.fourierMode q)) at h
  rw [ZMod.cyclicLaplacian_fourierMode, map_smul] at h
  exact h

/-- Continuous dispersion expression for lattice spacing `a`; this is not an
infinite-volume construction. Stancil-Prabhakar, equation (2.91). -/
def dispersion (J a k : ℝ) : ℝ := 2 * J * (1 - Real.cos (a * k))

/-- For positive spacing `a`, the nonnegative representative of an allowed periodic wavevector.
The mode label is modulo N; representatives differing by 2 pi/a have the same energy. -/
def wavevector (a : ℝ) (q : ZMod N) : ℝ := 2 * Real.pi * q.val / (N * a)

omit [NeZero N] in
theorem dispersion_wavevector (J a : ℝ) (ha : a ≠ 0) (q : ZMod N) :
    dispersion J a (wavevector a q) = ZMod.cyclicLaplacianEigenvalue J q := by
  have harg : a * wavevector a q = 2 * Real.pi * (q.val / N) := by
    unfold wavevector
    calc
      _ = (2 * Real.pi * (q.val : ℝ) * a) / ((N : ℝ) * a) := by
        rw [← mul_div_assoc, mul_comm a (2 * Real.pi * (q.val : ℝ))]
      _ = 2 * Real.pi * (q.val / N) := by
        rw [mul_div_mul_right _ _ ha, mul_div_assoc]
  rw [dispersion, ZMod.cyclicLaplacianEigenvalue, harg]

/-- Exact lattice correction to the quadratic dispersion, including the zero mode. -/
theorem dispersion_eq_sinc_sq (J a k : ℝ) :
    dispersion J a k = J * a ^ 2 * Real.sinc (a * k / 2) ^ 2 * k ^ 2 := by
  have hs (x : ℝ) : x * Real.sinc x = Real.sin x := by
    simpa [Real.sinc_eq_dslope] using sub_smul_dslope Real.sin 0 x
  calc
    dispersion J a k = 4 * J * Real.sin (a * k / 2) ^ 2 := by
      rw [dispersion, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
      ring
    _ = _ := by rw [← hs]; ring

/-- The long-wavelength coefficient of the dispersion expression. This analytic
limit needs no sign condition on the spacing parameter and is not a limit of states. -/
theorem tendsto_dispersion_div_sq (J a : ℝ) :
    Filter.Tendsto (fun k => dispersion J a k / k ^ 2) (𝓝[≠] 0)
      (𝓝 (J * a ^ 2)) := by
  have hc : Continuous (fun k : ℝ => J * a ^ 2 * Real.sinc (a * k / 2) ^ 2) :=
    continuous_const.mul ((Real.continuous_sinc.comp
      ((continuous_const.mul continuous_id).div_const 2)).pow 2)
  have ht := hc.continuousWithinAt (x := 0) (s := {(0 : ℝ)}ᶜ)
  apply Filter.Tendsto.congr' _ (by simpa [ContinuousWithinAt] using ht :
    Filter.Tendsto (fun k : ℝ => J * a ^ 2 * Real.sinc (a * k / 2) ^ 2)
      (𝓝[≠] 0) (𝓝 (J * a ^ 2)))
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [dispersion_eq_sinc_sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 (show k ≠ 0 from hk))]

end
end Models.Heisenberg
