import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Evolution.Interface1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Probability1D
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.Regularity1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.LaplacianSymmetry1D
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Born probability under continuum Schrödinger evolution

This file contains only the dynamical consequence of the abstract unitary evolution: exact
conservation of total Born probability.  The dynamics-independent bridges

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
    totalProbability1D (fun x => evolution.propagator t ψ x) =
      totalProbability1D (fun x => ψ x) := by
  rw [totalProbability1D_l2_coe_eq_norm_sq, totalProbability1D_l2_coe_eq_norm_sq]
  rw [evolution.norm_propagator_apply]

/-- A Schwartz-valued family representing the abstract unitary evolution has exactly conserved
whole-space probability. -/
theorem ContinuumSchrodingerEvolution1D.totalProbability1D_schwartz_eq_initial
    (ψ : ℝ → SchwartzMap ℝ ℂ)
    (hrep : ∀ t,
      (ψ t).toLp 2 (volume : Measure ℝ) =
        evolution.propagator t ((ψ 0).toLp 2 (volume : Measure ℝ)))
    (t : ℝ) :
    totalProbability1D (fun x => ψ t x) =
      totalProbability1D (fun x => ψ 0 x) := by
  rw [totalProbability1D_schwartz_eq_toLp_norm_sq,
    totalProbability1D_schwartz_eq_toLp_norm_sq]
  rw [hrep t, evolution.norm_propagator_apply]

/-- The bounded real-test probability density has a strong-time derivative on the Hamiltonian
domain. This is the weak density-rate identity before spatial integration by parts. -/
theorem ContinuumSchrodingerEvolution1D.hasDerivAt_smearedProbabilityDensity1D
    (t : ℝ) (ψ : continuumH2Domain1D) (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ)) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test
        (fun x => evolution.propagator τ (ψ : ContinuumL2Wavefunction1D) x))
      ((inner ℂ (evolution.propagator t (ψ : ContinuumL2Wavefunction1D))
        (l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
          (-(Complex.I / (evolution.hbar : ℂ)) •
            continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
              ⟨evolution.propagator t (ψ : ContinuumL2Wavefunction1D),
                evolution.preserves_domain t ψ⟩)) +
        inner ℂ (-(Complex.I / (evolution.hbar : ℂ)) •
          continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
            ⟨evolution.propagator t (ψ : ContinuumL2Wavefunction1D),
              evolution.preserves_domain t ψ⟩)
          (l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
            (evolution.propagator t (ψ : ContinuumL2Wavefunction1D)))).re) t := by
  let M := l2MultiplicationOperator1D (realLInfMultiplier1D test htest)
  have hψ := evolution.hasDerivAt_propagator_apply t ψ
  have hM := (M.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hψ
  have hinner := HasDerivAt.inner ℂ hψ hM
  have hreal := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hinner
  have hfun : (fun τ => (inner ℂ
      (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D))
      (M (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D)))).re) =
      (fun τ => wholeSpaceSmearedProbabilityDensity1D test
        (fun x => evolution.propagator τ (ψ : ContinuumL2Wavefunction1D) x)) := by
    funext τ
    dsimp only [M]
    rw [inner_realTestMultiplicationOperator1D_eq_wholeSpaceSmearedProbabilityDensity1D]
    simp
  change HasDerivAt (fun τ => (inner ℂ
    (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D))
    (M (evolution.propagator τ (ψ : ContinuumL2Wavefunction1D)))).re) _ t at hreal
  rw [hfun] at hreal
  exact hreal

private theorem realMultiplier_inner_im
    (f g : ℝ → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (hg : MemLp (fun x => (g x : ℂ)) ∞ (volume : Measure ℝ))
    (u : ContinuumL2Wavefunction1D) :
    (inner ℂ (l2MultiplicationOperator1D (realLInfMultiplier1D f hf) u)
      (l2MultiplicationOperator1D (realLInfMultiplier1D g hg) u)).im = 0 := by
  let F := realLInfMultiplier1D f hf
  let G := realLInfMultiplier1D g hg
  change (inner ℂ (F • u : ContinuumL2Wavefunction1D)
    (G • u : ContinuumL2Wavefunction1D)).im = 0
  rw [MeasureTheory.L2.inner_def, ← integral_im (MeasureTheory.L2.integrable_inner
    (𝕜 := ℂ) (F • u : ContinuumL2Wavefunction1D) (G • u : ContinuumL2Wavefunction1D))]
  calc
    _ = ∫ x : ℝ, (0 : ℝ) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) F u,
        Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) G u,
        realLInfMultiplier1D_coeFn f hf, realLInfMultiplier1D_coeFn g hg]
        with x hF hG hf' hg'
      rw [hF, hG]
      change (inner ℂ (F x * u x) (G x * u x)).im = 0
      rw [show F x = (f x : ℂ) from hf', show G x = (g x : ℂ) from hg']
      simp [RCLike.inner_apply, Complex.mul_re, Complex.mul_im]
      ring
    _ = 0 := integral_zero _ _

private theorem realMultiplier_inner_current
    (ℏ κ : ℝ) (f : ℝ → ℝ)
    (hf : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (u w : ContinuumL2Wavefunction1D) :
    (2 * κ / ℏ) * (inner ℂ
      (l2MultiplicationOperator1D (realLInfMultiplier1D f hf) u) w).im =
        ∫ x, f x * probabilityCurrentValue1D ℏ κ (u x) (w x) := by
  let F := realLInfMultiplier1D f hf
  change (2 * κ / ℏ) * (inner ℂ (F • u : ContinuumL2Wavefunction1D) w).im = _
  rw [MeasureTheory.L2.inner_def,
    ← integral_im (MeasureTheory.L2.integrable_inner (𝕜 := ℂ)
      (F • u : ContinuumL2Wavefunction1D) w), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) F u,
    realLInfMultiplier1D_coeFn f hf] with x hF hf'
  rw [hF]
  change (2 * κ / ℏ) * (inner ℂ (F x * u x) (w x)).im = _
  rw [show F x = (f x : ℂ) from hf']
  simp [probabilityCurrentValue1D, probabilityCurrentPairingValue, RCLike.inner_apply,
    Complex.mul_re, Complex.mul_im]
  ring

/-- The imaginary part of the localized Hamiltonian form is its kinetic flux.
The potential and the diagonal gradient term are real, even for a merely bounded
real potential. -/
theorem localizedSchrodingerHamiltonian_im
    (κ : ℝ) (potential f : ℝ → ℝ)
    (hV : MemLp (fun x => (potential x : ℂ)) ∞ (volume : Measure ℝ))
    (hf : (fun x => (f x : ℂ)).HasTemperateGrowth)
    (hf' : (fun x => (deriv f x : ℂ)).HasTemperateGrowth)
    (hfLp : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (hf'Lp : MemLp (fun x => (deriv f x : ℂ)) ∞ (volume : Measure ℝ))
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
  have hderiv : deriv (fun x => (f x : ℂ)) = fun x => (deriv f x : ℂ) := by
    funext x
    have hfd : DifferentiableAt ℝ f x := by
      have h := (hf.1.differentiable (by simp) x)
      have he : (fun y => (f y : ℂ).re) = f := by funext y; simp
      rw [← he]
      exact Complex.reCLM.differentiableAt.comp x h
    exact (hfd.hasDerivAt.ofReal_comp).deriv
  have hfg : (deriv (fun x => (f x : ℂ))).HasTemperateGrowth := hderiv.symm ▸ hf'
  have hfgLp : MemLp (deriv (fun x => (f x : ℂ))) ∞ (volume : Measure ℝ) :=
    hderiv.symm ▸ hf'Lp
  let v : continuumSobolevDomain1D 1 :=
    ⟨F ψ.val, l2MultiplicationOperator1D_mem_H1 u _ hf hfg hfLp hfgLp⟩
  have hv : continuumH1Derivative1D v = F' ψ.val + F d := by
    dsimp only [v, F, F', d]
    have h := continuumH1Derivative1D_multiplication u _ hf hfg hfLp hfgLp
    rw [hderiv] at h
    exact h
  have hgreen := continuumH2Laplacian1D_inner_eq_neg_inner_derivative v ψ
  change inner ℂ (F ψ.val) (continuumH2Laplacian1D ψ) =
    -inner ℂ (continuumH1Derivative1D v) d at hgreen
  have hdiag : (inner ℂ (F d) d).im = 0 := by
    have h := realL2MultiplicationOperator1D_symmetric f hfLp d d
    change inner ℂ (F d) d = inner ℂ d (F d) at h
    have hc := inner_conj_symm (𝕜 := ℂ) (F d) d
    rw [← h] at hc
    have hi := congrArg Complex.im hc
    simp at hi
    linarith
  have hpot := realMultiplier_inner_im f potential hfLp hV ψ.val
  change (inner ℂ (F ψ.val) (V ψ.val)).im = 0 at hpot
  change (inner ℂ (F ψ.val)
    (-(κ : ℂ) • continuumH2Laplacian1D ψ + V ψ.val)).im =
      κ * (inner ℂ (F' ψ.val) d).im
  rw [inner_add_right, inner_smul_right, hgreen, hv, inner_add_left]
  simp [Complex.mul_im, hdiag, hpot]

/-- Whole-line weak continuity of the actual Hilbert-space Schrödinger evolution.
Only the initial Hamiltonian domain, a real bounded potential and a smooth bounded
test multiplier with bounded first derivative are needed. The current uses the
canonical `L²` weak derivative, not a Schwartz representative. -/
theorem ContinuumSchrodingerEvolution1D.hasDerivAt_weak_continuity
    (t : ℝ) (ψ : continuumH2Domain1D) (f : ℝ → ℝ)
    (hf : (fun x => (f x : ℂ)).HasTemperateGrowth)
    (hf' : (fun x => (deriv f x : ℂ)).HasTemperateGrowth)
    (hfLp : MemLp (fun x => (f x : ℂ)) ∞ (volume : Measure ℝ))
    (hf'Lp : MemLp (fun x => (deriv f x : ℂ)) ∞ (volume : Measure ℝ)) :
    HasDerivAt
      (fun τ => wholeSpaceSmearedProbabilityDensity1D f
        (fun x => evolution.propagator τ ψ.val x))
      (∫ x, deriv f x * probabilityCurrentValue1D evolution.hbar κ
        (evolution.propagator t ψ.val x)
        (continuumH1Derivative1D ⟨evolution.propagator t ψ.val,
          continuumH2Domain1D_le_H1 (evolution.preserves_domain t ψ)⟩ x)) t := by
  let u : continuumH2Domain1D :=
    ⟨evolution.propagator t ψ.val, evolution.preserves_domain t ψ⟩
  let F := l2MultiplicationOperator1D (realLInfMultiplier1D f hfLp)
  let H := continuumRealPotentialSchrodingerHamiltonian1D κ potential hpotential
  let a : ℂ := -(Complex.I / (evolution.hbar : ℂ))
  have h := evolution.hasDerivAt_smearedProbabilityDensity1D t ψ f hfLp
  change HasDerivAt _ ((inner ℂ u.val (F (a • H u)) +
    inner ℂ (a • H u) (F u.val)).re) t at h
  have hsym := realL2MultiplicationOperator1D_symmetric f hfLp u.val (a • H u)
  change inner ℂ (F u.val) (a • H u) = inner ℂ u.val (F (a • H u)) at hsym
  have hrate : (inner ℂ u.val (F (a • H u)) + inner ℂ (a • H u) (F u.val)).re =
      (2 / evolution.hbar) * (inner ℂ (F u.val) (H u)).im := by
    rw [← hsym, ← inner_conj_symm (𝕜 := ℂ) (a • H u) (F u.val), inner_smul_right]
    have ha : a = ((-evolution.hbar⁻¹ : ℝ) : ℂ) * Complex.I := by
      dsimp only [a]
      push_cast
      rw [div_eq_mul_inv]
      ring
    rw [ha]
    simp [Complex.mul_re, Complex.mul_im, div_eq_mul_inv]
    ring
  rw [hrate, localizedSchrodingerHamiltonian_im κ potential f hpotential hf hf' hfLp hf'Lp] at h
  have hcurrent := realMultiplier_inner_current evolution.hbar κ (deriv f) hf'Lp u.val
    (continuumH1Derivative1D ⟨u.val, continuumH2Domain1D_le_H1 u.property⟩)
  rw [← hcurrent]
  convert h using 1
  ring

end
end Continuum
end SingleParticle
end QuantumMechanics
