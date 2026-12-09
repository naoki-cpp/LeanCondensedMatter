import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

set_option linter.style.header false

/-!
# Physical infinitesimal generators

For a differentiable orbit of a continuous transformation with convention
`U(s) = exp(-i s Q / ℏ)`, its dimensionful generator is `i ℏ` times the
derivative at zero. This is independent of whether the parameter is time,
a displacement, or a rotation angle. The scaled differential Lie
representation gives the physical commutator. Self-adjointness, integration
to a unitary group, domain questions and conservation under the dynamics
are separate properties.
-/

namespace QuantumTheory

/-- Dimensionful infinitesimal generator of a differentiable orbit at parameter zero.
The orbit can be vector-valued or a scalar realization of an operator action.
The totalized derivative alone does not assert differentiability. -/
noncomputable def physicalGenerator {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] (ℏ : ℝ) (orbit : ℝ → W) : W :=
  (Complex.I * (ℏ : ℂ)) • deriv orbit 0

/-- Scale a differential Lie representation by `i ℏ` to obtain the physical generator map. -/
noncomputable def generatorMap {𝔤 A : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    (ℏ : ℝ) (ρ : 𝔤 →ₗ⁅ℂ⁆ A) : 𝔤 →ₗ[ℂ] A :=
  (Complex.I * (ℏ : ℂ)) • ρ.toLinearMap

/-- The physical generator bracket follows from preservation of the Lie bracket
by the differential representation. -/
theorem generatorMap_lie {𝔤 A : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    (ℏ : ℝ) (ρ : 𝔤 →ₗ⁅ℂ⁆ A) (a b : 𝔤) :
    ⁅generatorMap ℏ ρ a, generatorMap ℏ ρ b⁆ =
      (Complex.I * (ℏ : ℂ)) • generatorMap ℏ ρ ⁅a, b⁆ := by
  change ⁅(Complex.I * (ℏ : ℂ)) • ρ a, (Complex.I * (ℏ : ℂ)) • ρ b⁆ =
    (Complex.I * (ℏ : ℂ)) • ((Complex.I * (ℏ : ℂ)) • ρ ⁅a, b⁆)
  rw [smul_lie, lie_smul, ρ.map_lie]

/-- A differentiable realized orbit identifies the algebraic physical generator
with the infinitesimal action, including pointwise realizations on a domain. -/
theorem physicalGenerator_eq_generatorMap {𝔤 A W : Type*}
    [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [LieRing A] [LieAlgebra ℂ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (ρ : 𝔤 →ₗ⁅ℂ⁆ A) (a : 𝔤) (realize : A →ₗ[ℂ] W)
    (orbit : ℝ → W) (h : HasDerivAt orbit (realize (ρ a)) 0) :
    physicalGenerator ℏ orbit = realize (generatorMap ℏ ρ a) := by
  change (Complex.I * (ℏ : ℂ)) • deriv orbit 0 =
    realize ((Complex.I * (ℏ : ℂ)) • ρ a)
  rw [h.deriv, map_smul]

/-- Commuting differential actions combine to a single Lie representation.
Its physical generator and commutator are supplied by the general map API. -/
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


/-- A differentiable orbit gives the physical generator on its realized vector. -/
theorem physicalGenerator_of_hasDerivAt {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] (ℏ : ℝ)
    {orbit : ℝ → W} {d : W} (h : HasDerivAt orbit d 0) :
    physicalGenerator ℏ orbit = (Complex.I * (ℏ : ℂ)) • d := by
  rw [physicalGenerator, h.deriv]

/-- Recover a physical observable from a derivative normalized by Planck's
constant. The derivative hypothesis can concern only a vector in an operator
domain; boundedness of the generator is not required. -/
theorem physicalGenerator_eq_of_schrodingerDerivative {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] (ℏ : ℝ) (hℏ : ℏ ≠ 0)
    {orbit : ℝ → W} {q : W}
    (h : HasDerivAt orbit ((-(Complex.I / (ℏ : ℂ))) • q) 0) :
    physicalGenerator ℏ orbit = q := by
  rw [physicalGenerator_of_hasDerivAt ℏ h, smul_smul]
  have hn : (ℏ : ℂ) ≠ 0 := by exact_mod_cast hℏ
  have hc : (Complex.I * (ℏ : ℂ)) * (-(Complex.I / (ℏ : ℂ))) = 1 := by
    field_simp
    simp [Complex.I_sq]
  rw [hc, one_smul]

set_option maxHeartbeats 800000 in
-- Explicit composition arguments prevent expensive normed-space instance search.
/-- Translation by a displacement acts on a wavefunction by inverse pullback.
Its physical generator is the usual directional momentum, in any real
normed configuration space. This is a pointwise identity, not a claim of
self-adjointness of an unbounded momentum operator. -/
theorem physicalGenerator_translation {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (ψ : E → W) (x v : E) (D : E →L[ℝ] W)
    (hψ : HasFDerivAt ψ D x) :
    physicalGenerator ℏ (fun t : ℝ => ψ (x - t • v)) =
      (-Complex.I * (ℏ : ℂ)) • D v := by
  have hpath : HasDerivAt (fun t : ℝ => x - t • v) (-v) 0 := by
    have hv : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v
    exact HasDerivAt.const_sub x hv
  have hbase : x - (0 : ℝ) • v = x := by simp
  have hd : HasDerivAt (fun t : ℝ => ψ (x - t • v)) (D (-v)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ))
      (f := fun t : ℝ => x - t • v) hψ hpath hbase.symm
  rw [physicalGenerator_of_hasDerivAt ℏ hd, map_neg, smul_neg, ← neg_smul, neg_mul]

/-- Momentum-space translation acts by forward pullback for the Fourier convention
`ψ̃(p) = ∫ exp(-i p·x/ℏ) ψ(x) dx`. The directional position generator is
`+iℏ D_v`, in contrast to the sign of the spatial translation generator.
This statement is pointwise and does not assert an unbounded operator domain. -/
theorem physicalGenerator_momentumTranslation {E W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    (ℏ : ℝ) (ψ : E → W) (p v : E) (D : E →L[ℝ] W)
    (hψ : HasFDerivAt ψ D p) :
    physicalGenerator ℏ (fun t : ℝ => ψ (p + t • v)) =
      (Complex.I * (ℏ : ℂ)) • D v := by
  have h := physicalGenerator_translation ℏ ψ p (-v) D hψ
  simpa only [smul_neg, sub_neg_eq_add, map_neg, ← neg_smul, ← neg_mul, neg_neg] using h

/-- A phase with real weight `w`, parametrized as `exp(-it w/ℏ)`,
recovers multiplication by that weight. This includes position in
configuration space and charge in an occupation representation. -/
theorem physicalGenerator_phase (ℏ : ℝ) (hℏ : ℏ ≠ 0) (w : ℝ) (z : ℂ) :
    physicalGenerator ℏ
      (fun t : ℝ => Complex.exp ((t : ℂ) * (-(Complex.I / (ℏ : ℂ)) * (w : ℂ))) * z) =
      (w : ℂ) * z := by
  apply physicalGenerator_eq_of_schrodingerDerivative ℏ hℏ
  let c : ℂ := -(Complex.I / (ℏ : ℂ)) * (w : ℂ)
  have hc : HasDerivAt (fun s : ℂ => Complex.exp (s * c)) c ((0 : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_zero, id_eq, zero_mul, Complex.exp_zero, one_mul] using
      ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp
  have hr := hc.comp_ofReal
  have hm := hr.mul_const z
  simpa only [c, smul_eq_mul, mul_assoc] using hm

/-- An exponential orbit can be realized in any complex normed vector space
by a continuous linear map, including evaluation of an operator on a vector. -/
theorem physicalGenerator_exp {A W : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (ℏ : ℝ) (G : A)
    (e : A →L[ℂ] W) :
    physicalGenerator ℏ (fun t : ℝ => e (NormedSpace.exp ((t : ℂ) • G))) =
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
  exact physicalGenerator_of_hasDerivAt ℏ hd

end QuantumTheory
