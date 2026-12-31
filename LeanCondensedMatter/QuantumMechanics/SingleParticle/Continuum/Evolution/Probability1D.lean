import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Evolution.Interface1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Probability1D
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Regularity1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.LaplacianSymmetry1D
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Born probability under continuum Schrödinger evolution

This file connects the abstract unitary evolution to total and local Born probability.  The dynamics-independent bridges

`totalProbability1D = ‖ψ‖²`

for `L²` wavefunctions and their Schwartz specialization are owned below dynamics in the
`L²` probability bridge layer.

The smeared density is differentiated directly as a bounded multiplication expectation using
strong Hilbert-space differentiation on the Hamiltonian domain. No pointwise time derivative
or Schwartz-valued trajectory is assumed. The Sobolev Green identity and the localization product rule convert the kinetic
matrix element into the first-derivative probability current.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace SchwartzMap

variable {κ : ℝ} {potential : ℝ → ℝ}
variable {hpotential : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ)}
variable (evolution : ContinuumSchrodingerEvolution1D κ potential hpotential)

/-- The `L²` Born probability is preserved by the abstract continuum Schrödinger propagator. -/
theorem ContinuumSchrodingerEvolution1D.totalProbability1D_l2_propagator
    (t : ℝ) (ψ : ContinuumL2Wavefunction1D) :
    totalProbability1D (fun x => evolution.propagator t ψ x)
      (integrable_probabilityDensityValue (Lp.memLp (evolution.propagator t ψ))) =
      totalProbability1D (fun x => ψ x) (integrable_probabilityDensityValue (Lp.memLp ψ)) := by
  rw [totalProbability1D_l2_coe_eq_norm_sq, totalProbability1D_l2_coe_eq_norm_sq]
  rw [evolution.norm_propagator_apply]

/-- The bounded real-test probability density has a strong-time derivative on the Hamiltonian
domain. This is the weak density-rate identity before spatial integration by parts. -/
theorem ContinuumSchrodingerEvolution1D.hasDerivAt_smearedProbabilityDensity1D
    (t : ℝ) (ψ : continuumH2Domain1D) (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ)) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test
        (fun x => evolution.propagator τ (ψ : ContinuumL2Wavefunction1D) x)
        (integrable_test_mul_probabilityDensityValue test htest (evolution.propagator τ ψ.val)))
      ((2 / evolution.hbar) * (inner ℂ
        (l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
          (evolution.propagator t ψ.val))
        (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
          ⟨evolution.propagator t ψ.val, evolution.preserves_domain t ψ⟩)).im) t := by
  let M := l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
  have hψ := evolution.hasDerivAt_propagator_apply t ψ
  have hM := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
  have hinner := HasDerivAt.inner ℂ hψ hM
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hfun : (fun τ => (inner ℂ
      (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D))
      (M (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D)))).re) =
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test
        (fun x => evolution.propagator τ (ψ : ContinuumL2Wavefunction1D) x)
        (integrable_test_mul_probabilityDensityValue test htest (evolution.propagator τ ψ.val))) := by
    funext τ
    dsimp only [M]
    rw [inner_realTestMultiplicationOperator1D_eq_wholeSpaceSmearedProbabilityDensity1D]
    simp
  change HasDerivAt (fun τ => (inner ℂ
    (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D))
    (M (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D)))).re) _ t at hreal
  rw [hfun] at hreal
  let u : continuumH2Domain1D :=
    ⟨evolution.propagator t ψ.val, evolution.preserves_domain t ψ⟩
  let H := continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
  let a : ℂ := -(Complex.I / (evolution.hbar : ℂ))
  have hsym := realL2MultiplicationOperator1D_symmetric test htest u.val (a • H u)
  change inner ℂ (M u.val) (a • H u) = inner ℂ u.val (M (a • H u)) at hsym
  change HasDerivAt _ ((inner ℂ u.val (M (a • H u)) +
    inner ℂ (a • H u) (M u.val)).re) t at hreal
  refine hreal.congr_deriv ?_
  change (inner ℂ u.val (M (a • H u)) +
    inner ℂ (a • H u) (M u.val)).re =
      (2 / evolution.hbar) * (inner ℂ (M u.val) (H u)).im
  rw [← hsym, Complex.add_re]
  have hre : (inner ℂ (a • H u) (M u.val)).re =
      (inner ℂ (M u.val) (a • H u)).re :=
    inner_re_symm (𝕜 := ℂ) (a • H u) (M u.val)
  rw [hre, inner_smul_right]
  have ha : a = ((-evolution.hbar⁻¹ : ℝ) : ℂ) * Complex.I := by
    dsimp only [a]
    push_cast
    rw [div_eq_mul_inv]
    ring
  rw [ha]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private theorem differentiable_realTest_of_temperate {f : ℝ → ℝ}
    (hf : (fun x => (f x : ℂ)).HasTemperateGrowth) (x : ℝ) : DifferentiableAt ℝ f x := by
  have h := hf.1.differentiable (by simp) x
  have he : (fun y => (f y : ℂ).re) = f := by funext y; simp
  rw [← he]
  exact Complex.reCLM.differentiableAt.comp x h

/-- The imaginary part of the localized Hamiltonian form is its kinetic flux.
The potential and the diagonal gradient term are real, even for a merely bounded
real potential. -/
theorem localizedSchrodingerHamiltonian_im
    (κ : ℝ) (potential f : ℝ → ℝ)
    (hV : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ))
    (hf : (fun x => (f x : ℂ)).HasTemperateGrowth)
    (hf' : (fun x => ((deriv f x : ℝ) : ℂ)).HasTemperateGrowth)
    (hfLp : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (hf'Lp : MemLp (fun x => ((deriv f x : ℝ) : ℂ)) ∞ (volume : Measure ℝ))
    (ψ : continuumH2Domain1D) :
    (inner ℂ (l2MultiplicationOperator1D (realLInfMultiplier1D f hfLp) ψ.val)
      (continuumRealPotentialSchrodingerHamiltonian1D κ potential hV ψ)).im =
      κ * (inner ℂ (l2MultiplicationOperator1D (realLInfMultiplier1D (deriv f) hf'Lp) ψ.val)
        (continuumH1Derivative1D ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩)).im := by
  let u : continuumSobolevDomain1D 1 := ⟨ψ.val, continuumH2Domain1D_le_H1 ψ.property⟩
  let F := l2MultiplicationOperator1D (realLInfMultiplier1D f hfLp)
  let F' := l2MultiplicationOperator1D (realLInfMultiplier1D (deriv f) hf'Lp)
  let V := l2MultiplicationOperator1D (realLInfMultiplier1D potential hV)
  let d := continuumH1Derivative1D u
  have hfd := differentiable_realTest_of_temperate hf
  have _hc := hf.1.differentiable (by simp)
  have hderiv : deriv (fun x => (f x : ℂ)) = fun x => ((deriv f x : ℝ) : ℂ) := by
    funext x
    exact ((hfd x).hasDerivAt.ofReal_comp).deriv
  obtain ⟨hm, hv⟩ := continuumH1Derivative1D_multiplication u
    (fun x => (f x : ℂ)) (fun x => ((deriv f x : ℝ) : ℂ))
    hderiv hf hf' hfLp hf'Lp
  let v : continuumSobolevDomain1D 1 := ⟨F ψ.val, hm⟩
  change continuumH1Derivative1D v = F' ψ.val + F d at hv
  have hgreen := continuumH2Laplacian1D_inner_eq_neg_inner_derivative v ψ
  change inner ℂ (F ψ.val) (continuumH2LaplacianPMap1D ψ) =
    -inner ℂ (continuumH1Derivative1D v) d at hgreen
  have hdiag : (inner ℂ (F d) d).im = 0 := by
    have h := realL2MultiplicationOperator1D_symmetric f hfLp d d
    change inner ℂ (F d) d = inner ℂ d (F d) at h
    rw [h, inner_realTestMultiplicationOperator1D_eq_wholeSpaceSmearedProbabilityDensity1D]
    simp
  have hpot := L2Multiplication.inner_realMultiplicationOperators_im_eq_zero
    (volume : Measure ℝ) f potential hfLp hV ψ.val
  change (inner ℂ (F ψ.val) (V ψ.val)).im = 0 at hpot
  change (inner ℂ (F ψ.val)
    (-(κ : ℂ) • continuumH2LaplacianPMap1D ψ + V ψ.val)).im =
      κ * (inner ℂ (F' ψ.val) d).im
  rw [inner_add_right, inner_smul_right, hgreen, hv, inner_add_left]
  simp [Complex.mul_im, hdiag, hpot]

private theorem integrable_test_mul_inner_im (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ))
    (ψ φ : ContinuumL2Wavefunction1D) :
    Integrable (fun x => test x * (inner ℂ (ψ x) (φ x)).im) := by
  apply (integrable_inner_realTest_mul test htest ψ φ).im.congr
  filter_upwards [htest.coeFn_toLp] with x hx
  change (inner ℂ (ψ x) (realLInfMultiplier1D test htest x * φ x)).im = _
  unfold realLInfMultiplier1D
  rw [hx]
  simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Whole-line weak continuity of the actual Hilbert-space Schrödinger evolution.
Only the initial Hamiltonian domain, a real bounded potential and a smooth bounded
test multiplier with bounded first derivative are needed. The current uses the
canonical `L²` weak derivative, not a Schwartz representative. -/
theorem ContinuumSchrodingerEvolution1D.hasDerivAt_weak_continuity
    (t : ℝ) (ψ : continuumH2Domain1D) (f : ℝ → ℝ)
    (hf : (fun x => (f x : ℂ)).HasTemperateGrowth)
    (hf' : (fun x => ((deriv f x : ℝ) : ℂ)).HasTemperateGrowth)
    (hfLp : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (hf'Lp : MemLp (fun x => ((deriv f x : ℝ) : ℂ)) ∞ (volume : Measure ℝ)) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D f
        (fun x => evolution.propagator τ ψ.val x)
        (integrable_test_mul_probabilityDensityValue f hfLp (evolution.propagator τ ψ.val)))
      (∫ x, deriv f x * probabilityCurrentValue1D evolution.hbar κ evolution.hbar_ne_zero
        (evolution.propagator t ψ.val x)
        (continuumH1Derivative1D ⟨evolution.propagator t ψ.val,
          continuumH2Domain1D_le_H1 (evolution.preserves_domain t ψ)⟩ x)) t := by
  let u : continuumH2Domain1D :=
    ⟨evolution.propagator t ψ.val, evolution.preserves_domain t ψ⟩
  have _hf := differentiable_realTest_of_temperate hf
  have hi := integrable_test_mul_inner_im (deriv f) hf'Lp u.val
    (continuumH1Derivative1D ⟨u.val, continuumH2Domain1D_le_H1 u.property⟩)
  have _hscaled := hi.const_mul (2 / evolution.hbar * κ)
  have _hflux : Integrable (fun x => deriv f x *
      probabilityCurrentValue1D evolution.hbar κ evolution.hbar_ne_zero
        (evolution.propagator t ψ.val x)
        (continuumH1Derivative1D ⟨evolution.propagator t ψ.val,
          continuumH2Domain1D_le_H1 (evolution.preserves_domain t ψ)⟩ x)) := by
    apply _hscaled.congr
    filter_upwards with x
    simp only [u, probabilityCurrentValue1D, probabilityCurrentPairingValue, RCLike.inner_apply,
      Complex.star_def, mul_comm (continuumH1Derivative1D _ x)]
    ring
  have h := evolution.hasDerivAt_smearedProbabilityDensity1D t ψ f hfLp
  change HasDerivAt _ ((2 / evolution.hbar) * (inner ℂ
    (l2MultiplicationOperator1D (realLInfMultiplier1D f hfLp) u.val)
    (continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential u)).im) t at h
  rw [localizedSchrodingerHamiltonian_im κ potential f hpotential hf hf' hfLp hf'Lp u] at h
  rw [L2Multiplication.inner_realMultiplicationOperator_im (volume : Measure ℝ)
    (deriv f) hf'Lp u.val
    (continuumH1Derivative1D ⟨u.val, continuumH2Domain1D_le_H1 u.property⟩)] at h
  refine h.congr_deriv ?_
  rw [← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [probabilityCurrentValue1D, probabilityCurrentPairingValue, RCLike.inner_apply,
    Complex.star_def, mul_comm (continuumH1Derivative1D _ x)]
  ring

end
end Continuum
end SingleParticle
end QuantumMechanics
