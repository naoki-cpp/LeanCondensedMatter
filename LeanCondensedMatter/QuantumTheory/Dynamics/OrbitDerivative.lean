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

/-- The scaled derivative of an affine pullback, including spatial translations
with direction `-v`. No operator-domain or self-adjointness claim is implicit. -/
theorem smul_deriv_affinePullback {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (ψ : E → W) (x v : E) (D : E →L[ℝ] W)
    (hψ : HasFDerivAt ψ D x) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => ψ (x + t • v)) 0 =
      (Complex.I * (ℏ : ℂ)) • D v := by
  have hp : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hpath : HasDerivAt (fun t : ℝ => x + t • v) v 0 := hp.const_add x
  have hd : HasDerivAt (fun t : ℝ => ψ (x + t • v)) (D v) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (𝕜 := ℝ) (F := E) (E := W)
      (l := ψ) (l' := D) (f := fun t : ℝ => x + t • v) (f' := v)
      0 hψ hpath (by simp)
  rw [hd.deriv]

private theorem hasDerivAt_exp_orbit_zero {A : Type*} [NormedRing A]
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
  apply smul_deriv_eq_of_schrodingerDerivative ℏ hℏ
  simpa only [Complex.exp_eq_exp_ℂ, smul_eq_mul, mul_assoc] using
    (hasDerivAt_exp_orbit_zero (-(Complex.I / (ℏ : ℂ)) * (w : ℂ))).mul_const z

/-- An exponential orbit can be realized in any complex normed vector space
by a continuous linear map, including evaluation of an operator on a vector. -/
theorem smul_deriv_exp {A W : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (ℏ : ℝ) (G : A)
    (e : A →L[ℂ] W) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) 0 =
      (Complex.I * (ℏ : ℂ)) • e G := by
  exact congrArg ((Complex.I * (ℏ : ℂ)) • ·)
    ((e.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_orbit_zero G)).deriv

end QuantumTheory
