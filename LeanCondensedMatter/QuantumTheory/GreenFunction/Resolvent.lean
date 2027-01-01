import LeanCondensedMatter.QuantumTheory.Postulates
import Mathlib.Tactic.Ring
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialIntegral
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Math.OperatorTheory.Exponential
import LeanCondensedMatter.Math.OperatorTheory.Evolution.Bounded
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Dimension-independent retarded and advanced resolvents

For a bounded self-adjoint Hamiltonian `H`, write the complex spectral parameter as

```text
z(E, γ) = E + iγ.
```

A positive signed regulator selects the retarded half-plane and a negative one the advanced
half-plane. The `SpectralSide` API
packages these two physical branches through `side.regulator η`, while the underlying algebraic
results are stated for any nonzero signed regulator.

The spectrum of a bounded self-adjoint operator is real (Teschl, §2.4,
Theorem 2.18). This module defines the signed and side-indexed
spectral parameters and resolvents, and proves their opposite-side, adjoint, inverse, and
fixed-width real-energy derivative identities without a finite-dimensional assumption.

Trace, trace-class, finite-volume, thermodynamic-limit, disorder, and conductivity statements are
outside this module.
-/

namespace QuantumTheory

noncomputable section

/-- Choice of sign in a side-indexed spectral parameter. For positive broadening, `retarded`
selects the upper half-plane and `advanced` the lower half-plane. The constructors do not
assert that a boundary limit exists. -/
inductive SpectralSide
  | retarded
  | advanced
  deriving DecidableEq

namespace SpectralSide

/-- Sign distinguishing the retarded (`+1`) and advanced (`-1`) spectral sides. -/
def sign : SpectralSide → ℝ
  | .retarded => 1
  | .advanced => -1

@[simp] theorem sign_retarded : sign .retarded = 1 := rfl
@[simp] theorem sign_advanced : sign .advanced = -1 := rfl

/-- Signed analytic regulator selected by a physical spectral side and real broadening parameter.
This is the canonical physical-to-analytic boundary for retarded/advanced APIs; physical consumers
impose positivity of the broadening where required. -/
def regulator (side : SpectralSide) (broadening : ℝ) : ℝ :=
  side.sign * broadening

@[simp] theorem regulator_retarded (broadening : ℝ) :
    SpectralSide.retarded.regulator broadening = broadening := by
  simp [regulator]

@[simp] theorem regulator_advanced (broadening : ℝ) :
    SpectralSide.advanced.regulator broadening = -broadening := by
  simp [regulator]

theorem regulator_ne_zero (side : SpectralSide) {broadening : ℝ}
    (hbroadening : broadening ≠ 0) : side.regulator broadening ≠ 0 := by
  unfold regulator
  exact mul_ne_zero (by cases side <;> simp [sign]) hbroadening

/-- The opposite physical boundary-value side. -/
def opposite : SpectralSide → SpectralSide
  | .retarded => .advanced
  | .advanced => .retarded

@[simp]
theorem opposite_opposite (side : SpectralSide) : side.opposite.opposite = side := by
  cases side <;> rfl

@[simp]
theorem sign_opposite (side : SpectralSide) : side.opposite.sign = -side.sign := by
  cases side <;> simp [opposite, sign]

@[simp]
theorem regulator_opposite (side : SpectralSide) (broadening : ℝ) :
    side.opposite.regulator broadening = -side.regulator broadening := by
  simp [regulator]

end SpectralSide

/-- Scalar resolvent coefficient associated with a real spectral value. This is the
representation-independent scalar factor that appears in every finite-projector resolvent.
At a pole the finite spectral sum keeps only the constant Laurent coefficient, with no
claim of an analytic boundary value. -/
noncomputable def scalarResolventCoefficient (z : ℂ) (eigenvalue : ℝ) : ℂ :=
  Complex.simplePoleFinitePart 1 (z - (eigenvalue : ℂ))

/-- Away from its pole the scalar coefficient is the ordinary inverse. -/
theorem scalarResolventCoefficient_eq_inv (z : ℂ) (eigenvalue : ℝ)
    (hne : z - (eigenvalue : ℂ) ≠ 0) :
    scalarResolventCoefficient z eigenvalue = (z - (eigenvalue : ℂ))⁻¹ := by
  rw [scalarResolventCoefficient, Complex.simplePoleFinitePart_eq_div _ _ hne, one_div]

/-- Spectral parameter `E + iγ` with an arbitrary signed imaginary regulator `γ`. -/
def spectralParameterOfRegulator (energy regulator : ℝ) : ℂ :=
  (energy : ℂ) + (regulator : ℂ) * Complex.I

@[simp]
theorem spectralParameterOfRegulator_re (energy regulator : ℝ) :
    (spectralParameterOfRegulator energy regulator).re = energy := by
  simp [spectralParameterOfRegulator]

@[simp]
theorem spectralParameterOfRegulator_im (energy regulator : ℝ) :
    (spectralParameterOfRegulator energy regulator).im = regulator := by
  simp [spectralParameterOfRegulator]

/-- Complex conjugation reverses the signed imaginary regulator. -/
@[simp]
theorem star_spectralParameterOfRegulator (energy regulator : ℝ) :
    star (spectralParameterOfRegulator energy regulator) =
      spectralParameterOfRegulator energy (-regulator) := by
  apply Complex.ext <;>
    simp [spectralParameterOfRegulator]

/-- A nonzero signed regulator keeps the spectral parameter away from every real energy. -/
theorem spectralParameterOfRegulator_sub_real_ne_zero
    (energy regulator eigenvalue : ℝ) (hregulator : regulator ≠ 0) :
    spectralParameterOfRegulator energy regulator - (eigenvalue : ℂ) ≠ 0 := by
  intro hzero
  exact hregulator (by simpa using congrArg Complex.im hzero)

/-- Side-indexed spectral parameter `E + iγˢ`, where `γˢ = side.regulator η`. -/
def spectralParameter (side : SpectralSide) (energy broadening : ℝ) : ℂ :=
  spectralParameterOfRegulator energy (side.regulator broadening)

/-- The retarded side normalizes to the positive signed regulator. -/
@[simp]
theorem spectralParameter_retarded_ofRegulator (energy broadening : ℝ) :
    spectralParameter .retarded energy broadening =
      spectralParameterOfRegulator energy broadening := by
  simp [spectralParameter]

/-- The advanced side normalizes to the negative signed regulator. -/
@[simp]
theorem spectralParameter_advanced_ofRegulator (energy broadening : ℝ) :
    spectralParameter .advanced energy broadening =
      spectralParameterOfRegulator energy (-broadening) := by
  simp [spectralParameter]

@[simp]
theorem spectralParameter_re (side : SpectralSide) (energy broadening : ℝ) :
    (spectralParameter side energy broadening).re = energy := by
  simp [spectralParameter]

@[simp]
theorem spectralParameter_im (side : SpectralSide) (energy broadening : ℝ) :
    (spectralParameter side energy broadening).im = side.regulator broadening := by
  simp [spectralParameter]

/-- Complex conjugation exchanges physical spectral sides. -/
@[simp]
theorem star_spectralParameter (side : SpectralSide) (energy broadening : ℝ) :
    star (spectralParameter side energy broadening) =
      spectralParameter side.opposite energy broadening := by
  simp [spectralParameter]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Any nonzero signed regulator gives a resolvent point for a self-adjoint Hamiltonian. -/
theorem spectralParameterOfRegulator_not_mem_spectrum
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    spectralParameterOfRegulator energy regulator ∉ spectrum ℂ hamiltonian :=
  QuantumTheory.not_mem_spectrum_of_isSelfAdjoint_of_im_ne_zero hamiltonian hself _
    (by simpa only [spectralParameterOfRegulator_im] using hregulator)

/-- At fixed nonreal energy, a continuous self-adjoint family has continuous resolvent,
including at degeneracies of the Hamiltonian. -/
theorem continuous_resolvent_of_isSelfAdjoint {X : Type*} [TopologicalSpace X]
    {A : X → H →L[ℂ] H} (hA : Continuous A) (hself : ∀ x, IsSelfAdjoint (A x))
    (energy regulator : ℝ) (hγ : regulator ≠ 0) :
    Continuous (fun x => resolvent (A x) (spectralParameterOfRegulator energy regulator)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (spectrum.hasFDerivAt_resolvent (spectrum.notMem_iff.mp
      (spectralParameterOfRegulator_not_mem_spectrum _ (hself x) energy regulator hγ))).continuousAt
      |>.comp_of_eq hA.continuousAt rfl

/-- For an arbitrary nonzero signed regulator, the spectral shift multiplied by its resolvent is
the identity. -/
theorem spectralShift_mul_resolvent_spectralParameterOfRegulator
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    (algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) - hamiltonian) *
        resolvent hamiltonian (spectralParameterOfRegulator energy regulator) = 1 := by
  exact Ring.mul_inverse_cancel _ (spectrum.notMem_iff.mp
    (spectralParameterOfRegulator_not_mem_spectrum hamiltonian hself energy regulator hregulator))

/-- For an arbitrary nonzero signed regulator, its resolvent multiplied by the spectral shift is
the identity. -/
theorem resolvent_spectralParameterOfRegulator_mul_spectralShift
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    resolvent hamiltonian (spectralParameterOfRegulator energy regulator) *
        (algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) - hamiltonian) =
      1 := by
  exact Ring.inverse_mul_cancel _ (spectrum.notMem_iff.mp
    (spectralParameterOfRegulator_not_mem_spectrum hamiltonian hself energy regulator hregulator))

/-- Uniform resolvent norm bound for a bounded self-adjoint Hamiltonian at any nonzero
signed regulator: no spectral gap or finite-dimensionality is needed. -/
theorem norm_resolvent_spectralParameterOfRegulator_le
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    ‖resolvent hamiltonian (spectralParameterOfRegulator energy regulator)‖ ≤
      |regulator|⁻¹ := by
  have _him : (spectralParameterOfRegulator energy regulator).im ≠ 0 := by
    simpa using hregulator
  simpa only [spectralParameterOfRegulator_im] using
    (QuantumTheory.norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one
      hamiltonian 0 (resolvent hamiltonian (spectralParameterOfRegulator energy regulator))
      hself (spectralParameterOfRegulator energy regulator)
      (by simpa only [spectralParameterOfRegulator_im] using hregulator)
      (by simp)
      (by
        rw [sub_zero]
        exact spectralShift_mul_resolvent_spectralParameterOfRegulator
          hamiltonian hself energy regulator hregulator))

/-- For a self-adjoint Hamiltonian, taking the adjoint of a resolvent reverses the arbitrary signed
imaginary regulator. -/
theorem star_resolvent_spectralParameterOfRegulator
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) :
    star (resolvent hamiltonian (spectralParameterOfRegulator energy regulator)) =
      resolvent hamiltonian (spectralParameterOfRegulator energy (-regulator)) := by
  unfold resolvent
  rw [← Ring.inverse_star]
  congr 1
  rw [star_sub, hself]
  simp [Algebra.algebraMap_eq_smul_one]

/-- Green operator on either spectral side, `((E + iγˢ) I - H)⁻¹`. -/
noncomputable def spectralResolvent
    (side : SpectralSide) (hamiltonian : H →L[ℂ] H)
    (energy broadening : ℝ) : H →L[ℂ] H :=
  resolvent hamiltonian (spectralParameter side energy broadening)

omit [CompleteSpace H] in
/-- The retarded side normalizes to the arbitrary-regulator resolvent at `+η`. -/
@[simp]
theorem spectralResolvent_retarded_ofRegulator
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) :
    spectralResolvent .retarded hamiltonian energy broadening =
      resolvent hamiltonian (spectralParameterOfRegulator energy broadening) := by
  simp [spectralResolvent]

omit [CompleteSpace H] in
/-- The advanced side normalizes to the arbitrary-regulator resolvent at `-η`. -/
@[simp]
theorem spectralResolvent_advanced_ofRegulator
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) :
    spectralResolvent .advanced hamiltonian energy broadening =
      resolvent hamiltonian (spectralParameterOfRegulator energy (-broadening)) := by
  simp [spectralResolvent]

/-- Retarded Green operator `((E + iη) I - H)⁻¹`. -/
noncomputable def retardedResolvent
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  spectralResolvent .retarded hamiltonian energy broadening

/-- Advanced Green operator `((E - iη) I - H)⁻¹`. -/
noncomputable def advancedResolvent
    (hamiltonian : H →L[ℂ] H) (energy broadening : ℝ) : H →L[ℂ] H :=
  spectralResolvent .advanced hamiltonian energy broadening

/-- A resolvent at fixed nonzero signed regulator differentiates to minus its square along the real
energy axis. This is the real-energy derivative used by
[Crépieux–Bruno after Eq. (A10)](https://arxiv.org/pdf/cond-mat/0101376#page=12);
the holomorphic resolvent derivative belongs to the generic spectral layer. -/
theorem hasDerivAt_resolvent_spectralParameterOfRegulator_energy
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    HasDerivAt
      (fun x : ℝ => resolvent hamiltonian (spectralParameterOfRegulator x regulator))
      (-(resolvent hamiltonian (spectralParameterOfRegulator energy regulator)) ^ 2)
      energy := by
  have hz := spectrum.notMem_iff.mp
    (spectralParameterOfRegulator_not_mem_spectrum hamiltonian hself energy regulator hregulator)
  have hpath : HasDerivAt (fun x : ℝ => spectralParameterOfRegulator x regulator)
      (1 : ℂ) energy := by
    simpa only [spectralParameterOfRegulator, Complex.ofRealCLM_apply, Complex.ofReal_one] using
      (Complex.ofRealCLM.hasDerivAt (x := energy)).add_const ((regulator : ℂ) * Complex.I)
  simpa only [one_smul, Function.comp_def] using
    HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) (F := H →L[ℂ] H) energy
      (spectrum.hasDerivAt_resolvent_const_left hz) hpath

/-- At fixed nonzero signed broadening, either spectral side is continuous in real energy. -/
theorem continuous_spectralResolvent_energy
    (side : SpectralSide) (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (broadening : ℝ) (hη : broadening ≠ 0) :
    Continuous (fun E : ℝ => spectralResolvent side hamiltonian E broadening) :=
  continuous_iff_continuousAt.mpr fun E =>
    (hasDerivAt_resolvent_spectralParameterOfRegulator_energy hamiltonian hself
      E (side.regulator broadening) (side.regulator_ne_zero hη)).continuousAt


/-- Fourier–Laplace form of the retarded/advanced Green operator (Bonbien–Manchon,
arXiv:2202.05379, Eqs. (E1)–(E3)). For `s = side.sign`, physical time is `ℏ s t` with
`t > 0`: the prefactor is `-i s` and both branches decay as `exp (-η t)`. The broadening
is strictly positive here; no boundary value is asserted. -/
theorem spectralResolvent_eq_integral_boundedEvolution
    (side : SpectralSide) (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy broadening : ℝ) (hη : 0 < broadening) :
    spectralResolvent side hamiltonian energy broadening =
      (-Complex.I * (side.sign : ℂ)) • ∫ t : ℝ in Set.Ioi 0,
        Complex.exp (Complex.I * spectralParameter side energy broadening * ↑(side.sign * t)) •
          LinearPMap.boundedEvolution hamiltonian (side.sign * t) := by
  have hi := LinearPMap.integrableOn_exp_smul_boundedEvolution hamiltonian hself
    (spectralParameter side energy broadening) side.sign (by cases side <;> simpa using hη)
  cases side with
  | retarded =>
    have _hr := LinearPMap.integrableOn_exp_smul_boundedEvolution_Ioi hamiltonian hself
      (spectralParameterOfRegulator energy broadening) (by simpa using hη)
    have _hret := LinearPMap.integrableOn_exp_smul_boundedEvolution_Ioi hamiltonian hself
      (spectralParameter .retarded energy broadening) (by simpa using hη)
    simpa only [spectralResolvent, SpectralSide.sign_retarded, Complex.ofReal_one, mul_one, one_mul] using
      LinearPMap.resolvent_eq_integral_boundedEvolution hamiltonian hself
        (spectralParameter .retarded energy broadening) (by simpa using hη)
  | advanced =>
    simp only [SpectralSide.sign_advanced, neg_one_mul] at hi
    have _hi : MeasureTheory.IntegrableOn (fun t : ℝ =>
        Complex.exp (Complex.I * (-spectralParameter .advanced energy broadening) * (t : ℂ)) •
          LinearPMap.boundedEvolution hamiltonian (-t)) (Set.Ioi 0) := by
      simpa only [Complex.ofReal_neg, mul_neg, neg_mul] using hi
    have hp : -Complex.I * (SpectralSide.advanced.sign : ℂ) = Complex.I := by simp
    rw [spectralResolvent, hp, LinearPMap.resolvent_eq_integral_boundedEvolution_neg_time
      hamiltonian hself _ (by simpa using hη)]
    apply congrArg (Complex.I • ·)
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by
      simp only [SpectralSide.sign_advanced, one_mul, Complex.ofReal_neg, mul_neg, neg_mul]

/-- The side-indexed shifted operator multiplied by the canonical spectral resolvent is the
identity. -/
theorem spectralShift_mul_spectralResolvent
    (side : SpectralSide) (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy broadening : ℝ) (hbroadening : broadening ≠ 0) :
    (algebraMap ℂ (H →L[ℂ] H) (spectralParameter side energy broadening) - hamiltonian) *
        spectralResolvent side hamiltonian energy broadening = 1 := by
  exact spectralShift_mul_resolvent_spectralParameterOfRegulator hamiltonian hself energy
    (side.regulator broadening) (side.regulator_ne_zero hbroadening)

/-- The canonical spectral resolvent multiplied by its side-indexed shift is the identity. -/
theorem spectralResolvent_mul_spectralShift
    (side : SpectralSide) (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (energy broadening : ℝ) (hbroadening : broadening ≠ 0) :
    spectralResolvent side hamiltonian energy broadening *
        (algebraMap ℂ (H →L[ℂ] H) (spectralParameter side energy broadening) - hamiltonian) =
      1 := by
  exact resolvent_spectralParameterOfRegulator_mul_spectralShift hamiltonian hself energy
    (side.regulator broadening) (side.regulator_ne_zero hbroadening)

/-- Inverse Green operator for a supplied self-energy `zˢ I - H₀ - Σˢ`. -/
noncomputable def inverseGreen
    (H₀ : Observable H)
    (side : SpectralSide) (energy broadening : ℝ) (selfEnergy : H →L[ℂ] H) : H →L[ℂ] H :=
  algebraMap ℂ (H →L[ℂ] H) (spectralParameter side energy broadening) -
    H₀.1 - selfEnergy

/-- A dissipative self-energy gives the Green operator the same signed imaginary-part bound. -/
theorem green_dissipative_of_inverseGreen_mul_eq_one
    (H₀ : Observable H)
    {side : SpectralSide} {energy broadening : ℝ} {selfEnergy G : H →L[ℂ] H}
    (hdiss : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (hG : inverseGreen H₀ side energy broadening selfEnergy * G = 1) :
    ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (G ψ)).im ≤ 0 := by
  simpa only [spectralParameter_im] using
    (QuantumTheory.signed_im_inner_rightInverse_nonpos
      H₀.1 selfEnergy G H₀.2
      (spectralParameter side energy broadening)
      (by simpa only [spectralParameter_im] using hdiss) hG)

/-- The regulator controls the norm of any right inverse of the dissipative shift. -/
theorem norm_green_le_of_inverseGreen_mul_eq_one
    (H₀ : Observable H)
    {side : SpectralSide} {energy broadening : ℝ} (hγ : side.regulator broadening ≠ 0)
    {selfEnergy G : H →L[ℂ] H}
    (hdiss : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0)
    (hG : inverseGreen H₀ side energy broadening selfEnergy * G = 1) :
    ‖G‖ ≤ |side.regulator broadening|⁻¹ := by
  have _habs : |(spectralParameter side energy broadening).im| ≠ 0 :=
    abs_ne_zero.mpr (by simpa only [spectralParameter_im] using hγ)
  simpa only [spectralParameter_im] using
    (QuantumTheory.norm_le_inv_abs_im_of_dissipativeSpectralShift_mul_eq_one
      H₀.1 selfEnergy G H₀.2
      (spectralParameter side energy broadening)
      (by simpa only [spectralParameter_im] using hγ)
      (by simpa only [spectralParameter_im] using hdiss) hG)

/-- A nonzero regulator and the dissipative sign ensure invertibility. -/
theorem inverseGreen_isUnit_of_dissipative
    (H₀ : Observable H)
    {side : SpectralSide} {energy broadening : ℝ} (hγ : side.regulator broadening ≠ 0)
    {selfEnergy : H →L[ℂ] H}
    (hdiss : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy ψ)).im ≤ 0) :
    IsUnit (inverseGreen H₀ side energy broadening selfEnergy) :=
  QuantumTheory.dissipativeSpectralShift_isUnit
    H₀.1 selfEnergy H₀.2
    (spectralParameter side energy broadening)
    (by simpa only [spectralParameter_im] using hγ)
    (by simpa only [spectralParameter_im] using hdiss)

/-- Stability of the Green operator under changes in a dissipative self-energy at fixed
spectral parameter. Right inverses suffice since the shifts are units. -/
theorem norm_green_sub_le_of_dissipative
    (H₀ : Observable H)
    (side : SpectralSide) (energy broadening : ℝ) (hbroadening : broadening ≠ 0)
    (selfEnergy₁ selfEnergy₂ G₁ G₂ : H →L[ℂ] H)
    (hdiss₁ : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy₁ ψ)).im ≤ 0)
    (hdiss₂ : ∀ ψ : H, side.regulator broadening * (inner ℂ ψ (selfEnergy₂ ψ)).im ≤ 0)
    (h₁ : inverseGreen H₀ side energy broadening selfEnergy₁ * G₁ = 1)
    (h₂ : inverseGreen H₀ side energy broadening selfEnergy₂ * G₂ = 1) :
    ‖G₁ - G₂‖ ≤ |side.regulator broadening|⁻¹ ^ 2 * ‖selfEnergy₁ - selfEnergy₂‖ := by
  have hγ := side.regulator_ne_zero hbroadening
  have hG₁ := norm_green_le_of_inverseGreen_mul_eq_one H₀ hγ hdiss₁ h₁
  have hG₂ := norm_green_le_of_inverseGreen_mul_eq_one H₀ hγ hdiss₂ h₂
  have hu₁ := inverseGreen_isUnit_of_dissipative H₀ (energy := energy) hγ hdiss₁
  have hleft : G₁ * inverseGreen H₀ side energy broadening selfEnergy₁ = 1 :=
    hu₁.mul_left_cancel (by rw [← mul_assoc, h₁, one_mul, mul_one])
  have hdiff : G₁ - G₂ = G₁ * (selfEnergy₁ - selfEnergy₂) * G₂ := by
    simpa only [one_mul, mul_one, inverseGreen, sub_sub_sub_cancel_left] using
      (resolvent_intertwining_defect_eq (1 : H →L[ℂ] H) hleft h₂).symm
  rw [hdiff]
  exact (norm_mul_le_of_le (norm_mul_le_of_le hG₁ (le_refl ‖selfEnergy₁ - selfEnergy₂‖))
    hG₂).trans_eq (by ring)

/-- Taking adjoints exchanges the retarded and advanced shifts. -/
theorem star_inverseGreen_retarded
    (H₀ : Observable H)
    (energy broadening : ℝ) (selfEnergy : H →L[ℂ] H) :
    star (inverseGreen H₀ .retarded energy broadening selfEnergy) =
      inverseGreen H₀ .advanced energy broadening (star selfEnergy) := by
  simp only [inverseGreen, Algebra.algebraMap_eq_smul_one, star_sub, star_smul, star_one,
    H₀.2.star_eq, star_spectralParameter, SpectralSide.opposite]

end
end QuantumTheory
