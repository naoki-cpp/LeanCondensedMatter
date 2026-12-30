import LeanCondensedMatter.Math.Analysis.Calculus.InfinitesimalGenerator
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

set_option linter.style.header false

/-!
# Scaled derivatives of transformation orbits

If a differentiable curve has derivative `-i Qx / ℏ` at zero, multiplying
that derivative by `i ℏ` recovers `Qx`. The parameter may be time,
displacement or a rotation angle. These identities neither construct an
operator domain nor imply that the curve comes from a unitary group.
-/

namespace QuantumTheory

/-- The physical generator iℏ times the derivative of the observed orbit at zero.
The action determines the sign, including inverse actions on wavefunction arguments. -/
noncomputable def physicalGenerator {M X W : Type*} [Monoid M] [MulAction M X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (γ : Multiplicative ℝ →* M) (f : X → W) (x : X)
    (hd : DifferentiableAt ℝ (fun t : ℝ => f (γ (Multiplicative.ofAdd t) • x)) 0) : W :=
  (Complex.I * (ℏ : ℂ)) • γ.infinitesimalGenerator f x hd

/-- Recover a physical observable from a derivative normalized by Planck's
constant. The derivative hypothesis can concern only a vector in an operator
domain; boundedness of the generator is not required. -/
theorem smul_deriv_eq_of_schrodingerDerivative {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] (ℏ : ℝ) (hℏ : ℏ ≠ 0)
    {orbit : ℝ → W} {q : W}
    (h : HasDerivAt orbit ((-(Complex.I / (ℏ : ℂ))) • q) 0) :
    (Complex.I * (ℏ : ℂ)) • deriv orbit 0 = q := by
  rw [h.deriv, smul_smul]
  have hn : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ
  have hc : (Complex.I * (ℏ : ℂ)) * (-(Complex.I / (ℏ : ℂ))) = 1 := by
    field_simp
    simp [Complex.I_sq]
  rw [hc, one_smul]

/-- The pullback by a translation through `t v` evaluates the wavefunction at
`x - t v`. Its physical generator is momentum in direction `v`. -/
theorem translationGenerator_eq_momentum {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (ψ : E → W) (x v : E) (q : W)
    (hψ : HasLineDerivAt ℝ ψ q x v) :
    physicalGenerator ℏ (translationAlong (-v)) ψ x
      (show LineDifferentiableAt ℝ ψ x (-v) by
        simpa using hψ.lineDifferentiableAt.smul (-1 : ℝ)) =
      -(Complex.I * (ℏ : ℂ)) • q := by
  change (Complex.I * (ℏ : ℂ)) • lineDeriv ℝ ψ x (-v) = _
  rw [lineDeriv_neg, hψ.lineDeriv, smul_neg, neg_smul]

theorem hasDerivAt_exp_orbit_zero {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (G : A) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((t : ℂ) • G)) G 0 := by
  simpa only [Complex.coe_smul, zero_smul, NormedSpace.exp_zero, mul_one] using
    hasDerivAt_exp_smul_const' G (0 : ℝ)

/-- A phase with real weight `w`, parametrized as `exp(-it w/ℏ)`,
recovers multiplication by that weight. This includes position in
configuration space and charge in an occupation representation. -/
theorem smul_deriv_phase (ℏ : ℝ) (hℏ : ℏ ≠ 0) (w : ℝ) (z : ℂ) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => Complex.exp ((t : ℂ) * (-(Complex.I / (ℏ : ℂ)) * (w : ℂ))) * z) 0 =
      (w : ℂ) * z := by
  have hphase : HasDerivAt
      (fun t : ℝ => Complex.exp ((t : ℂ) * (-(Complex.I / (ℏ : ℂ)) * (w : ℂ))) * z)
      ((-(Complex.I / (ℏ : ℂ))) • ((w : ℂ) * z)) 0 := by
    simpa only [Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_assoc] using
      (hasDerivAt_exp_orbit_zero (-(Complex.I / (ℏ : ℂ)) * (w : ℂ))).mul_const z
  exact smul_deriv_eq_of_schrodingerDerivative ℏ hℏ hphase

/-- An exponential orbit can be realized in any complex normed vector space
by a continuous linear map, including evaluation of an operator on a vector. -/
theorem smul_deriv_exp {A W : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (ℏ : ℝ) (G : A)
    (e : A →L[ℂ] W) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) 0 =
      (Complex.I * (ℏ : ℂ)) • e G := by
  have h := (e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_orbit_zero G)
  have _hd : DifferentiableAt ℝ (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) 0 :=
    h.differentiableAt
  exact congrArg ((Complex.I * (ℏ : ℂ)) • ·) h.deriv

end QuantumTheory
