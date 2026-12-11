import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

set_option linter.style.header false

/-!
# Scaled derivatives of transformation orbits

For a differentiable orbit of a continuous transformation with convention
`U(s) = exp(-i s Q / ℏ)`, its dimensionful generator is `i ℏ` times the
derivative at zero. This is independent of whether the parameter is time,
a displacement, or a rotation angle. The derivative of an arbitrary curve is not an operator generator.
Self-adjointness, integration to a unitary group, domain questions and
conservation under the dynamics are separate properties. The Lie algebra
representation itself preserves brackets; its scalar multiple need not.
-/

namespace QuantumTheory

/-- Commuting differential actions combine to a single Lie representation.
The sum preserves the Lie bracket when the two images commute. -/
def commutingLieHomSum {𝔤 A : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    (ρ τ : 𝔤 →ₗ⁅ℂ⁆ A) (h : ∀ a b, ⁅ρ a, τ b⁆ = 0) : 𝔤 →ₗ⁅ℂ⁆ A where
  toLinearMap := ρ.toLinearMap + τ.toLinearMap
  map_lie' := by
    intro a b
    change ρ ⁅a, b⁆ + τ ⁅a, b⁆ = ⁅ρ a + τ a, ρ b + τ b⁆
    have hz : ⁅τ a, ρ b⁆ = 0 := by
      rw [← lie_skew, h, neg_zero]
    simp only [ρ.map_lie, τ.map_lie, add_lie, lie_add, h, hz, add_zero, zero_add]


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

/-- A phase with real weight `w`, parametrized as `exp(-it w/ℏ)`,
recovers multiplication by that weight. This includes position in
configuration space and charge in an occupation representation. -/
theorem smul_deriv_phase (ℏ : ℝ) (hℏ : ℏ ≠ 0) (w : ℝ) (z : ℂ) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => Complex.exp ((t : ℂ) * (-(Complex.I / (ℏ : ℂ)) * (w : ℂ))) * z) 0 =
      (w : ℂ) * z := by
  apply smul_deriv_eq_of_schrodingerDerivative ℏ hℏ
  let c : ℂ := -(Complex.I / (ℏ : ℂ)) * (w : ℂ)
  have hc : HasDerivAt (fun s : ℂ => Complex.exp (s * c)) c ((0 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero, id_eq, zero_mul, Complex.exp_zero, one_mul] using
      ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp
  have hr := hc.comp_ofReal
  have hm := hr.mul_const z
  simpa only [c, smul_eq_mul, mul_assoc] using hm

/-- An exponential orbit can be realized in any complex normed vector space
by a continuous linear map, including evaluation of an operator on a vector. -/
theorem smul_deriv_exp {A W : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (ℏ : ℝ) (G : A)
    (e : A →L[ℂ] W) :
    (Complex.I * (ℏ : ℂ)) • deriv (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) 0 =
      (Complex.I * (ℏ : ℂ)) • e G := by
  have hc : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • G)) G 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, mul_one] using
      (hasDerivAt_exp_smul_const' G (0 : ℂ))
  have he : HasDerivAt (fun z : ℂ => e (NormedSpace.exp (z • G))) (e G)
      ((0 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      e.hasFDerivAt.comp_hasDerivAt (0 : ℂ) hc
  have hr := he.scomp (0 : ℝ) Complex.ofRealCLM.hasDerivAt
  have hd : HasDerivAt (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) (e G) 0 := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] using hr
  rw [hd.deriv]

end QuantumTheory
