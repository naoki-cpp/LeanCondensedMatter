import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Skew weight and coordinate shift of a planar spin-orbit impurity

Take a fixed, momentum-independent spin-z basis of a spin-degenerate parabolic band.
In either spin sector let `a = s λ`, with `s = ±1`. A single Hermitian impurity of strength
`u` scatters with amplitude `u (1 + i a (k' × k))`. The four cardinal unit momenta have the
same free energy. At this energy each intermediate retarded denominator is `-i g`, physically
`g = 1/η > 0`; sums use counting measure. The squared second-Born truncation is a transition
weight, not a normalized probability. Its antisymmetric part comes from first/second-Born
interference. The shared positive golden-rule prefactors are not included.

For the leading coordinate shift, the Berry connections vanish in this fixed spin frame.
Use the wave-packet coordinate prescription of Sinitsyn, Niu and MacDonald,
[Eq. (22)](https://arxiv.org/pdf/cond-mat/0511310#page=4): minus the incoming-plus-outgoing
phase gradient of the *first*-Born amplitude. Differentiate the specified smooth planar
kernel before sampling it on the shell. No position or derivative on a discrete grid is assumed.
Neither a drift from two exit channels nor a weight asymmetry is a full DC conductivity.
Dyakonov–Perel (1971) and Niimi et al. (2012) motivate the distinction, not its coefficients.
-/

namespace QuantumTheory.Models.Parabolic2DEG.SpinOrbitImpurity

noncomputable section

/-- Fixed-spin matrix element, with outgoing momentum first. -/
def amplitude (u a : ℝ) (p k : ℝ × ℝ) : ℂ :=
  ⟨u, u * a * (p.1 * k.2 - p.2 * k.1)⟩

theorem amplitude_swap (u a : ℝ) (p k : ℝ × ℝ) :
    amplitude u a k p = star (amplitude u a p k) := by
  apply Complex.ext <;> simp [amplitude]
  ring

/-- First plus second Born terms, with all four intermediate shell points present. -/
def bornAmplitude (u a g : ℝ) (p k : ℝ × ℝ) : ℂ :=
  amplitude u a p k + (⟨0, -g⟩ : ℂ) *
    ([(1, 0), (0, 1), (-1, 0), (0, -1)].map
      fun q => amplitude u a p q * amplitude u a q k).sum

/-- Forward/reverse weight difference on orthogonal channels. The two squared terms are
symmetric, so the antisymmetric weight is exactly cubic in the impurity strength. -/
theorem skewWeight (u a g d : ℝ) :
    Complex.normSq (bornAmplitude u a g (0,d) (1,0)) -
      Complex.normSq (bornAmplitude u a g (1,0) (0,d)) = 16 * g * a * d * u ^ 3 := by
  simp [bornAmplitude, amplitude, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im]
  ring

/-- The y component of minus the phase differential in the constant spin frame.
The common y translation differentiates in both momenta, not just the outgoing momentum. -/
def shiftY (u a : ℝ) (hu : u ≠ 0) (p k : ℝ × ℝ) : ℝ :=
  let v := fun t : ℝ => amplitude u a (p.1, p.2 + t) (k.1, k.2 + t)
  have _hv : v 0 ≠ 0 := fun h => hu (congrArg Complex.re h)
  have _him : DifferentiableAt ℝ (fun t => (v t).im) 0 := by
    simp only [v, amplitude]
    fun_prop
  have _hre : DifferentiableAt ℝ (fun t => (v t).re) 0 := differentiableAt_const _
  show ℝ from -((v 0).re * deriv (fun t => (v t).im) 0 -
    (v 0).im * deriv (fun t => (v t).re) 0) / Complex.normSq (v 0)

/-- The per-event displacement agrees on the upper and lower exit channels; multiplying
by their first-Born weights gives their combined transverse displacement per incoming state.
This is quadratic in strength, unlike the cubic skew weight. -/
theorem sideJump (u a : ℝ) (hu : u ≠ 0) :
    (∀ d : ℝ, d ^ 2 = 1 → shiftY u a hu (0,d) (1,0) = a / (1 + a ^ 2)) ∧
    (∑ d ∈ ({-1, 1} : Finset ℝ), Complex.normSq (amplitude u a (0,d) (1,0)) *
      shiftY u a hu (0,d) (1,0)) = 2 * a * u ^ 2 := by
  classical
  have h (d : ℝ) (hd : d ^ 2 = 1) : shiftY u a hu (0,d) (1,0) = a / (1 + a ^ 2) := by
    have hD : deriv (fun t : ℝ => u * a * (0 * (0 + t) - (d + t) * 1)) 0 = -(u*a) := by
      simp only [zero_mul, zero_sub, mul_one]
      simp
    have hn : u * u + (u * a * -d) * (u * a * -d) = u ^ 2 * (1 + a ^ 2) := by
      linear_combination u ^ 2 * a ^ 2 * hd
    have hp : 0 < 1 + a ^ 2 := by positivity
    have _hden : u * u + (u * a * -d) * (u * a * -d) ≠ 0 := by rw [hn]; positivity
    have _hd (t : ℝ) : u * u + t * t ≠ 0 := by
      rw [← sq, ← sq]
      positivity
    unfold shiftY
    dsimp only [amplitude, Complex.normSq_apply]
    rw [hD, deriv_const]
    simp only [add_zero, zero_sub, mul_one, mul_zero, sub_zero]
    rw [hn]
    field_simp
  refine ⟨h, ?_⟩
  have hp : 0 < 1 + a ^ 2 := by positivity
  norm_num [Finset.sum_insert, h, amplitude, Complex.normSq_apply]
  field_simp
  ring

end

end QuantumTheory.Models.Parabolic2DEG.SpinOrbitImpurity
