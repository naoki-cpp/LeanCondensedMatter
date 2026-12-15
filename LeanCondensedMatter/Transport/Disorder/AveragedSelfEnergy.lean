import LeanCondensedMatter.Math.Analysis.Inequalities.FiniteAverage
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Transport.Disorder.Resolvent
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Resolvent.SelfEnergy
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

set_option linter.style.header false

/-!
# Exact averaged Green / self-energy bridge

We use the averaged Dyson convention of Piraud et al. (arXiv:1211.5872, Eqs. (5)–(6))
at fixed nonzero signed regulator `γ`. Normalized nonnegative weights and the common
half-plane sign of the configuration resolvents imply a uniform lower bound for the
exact averaged Green operator. Its adjoint is the averaged Green operator at `-γ` and therefore has
trivial kernel, so the averaged Green range is dense. The lower bound makes this enough for
invertibility in an arbitrary Hilbert space and hence defines the canonical exact self-energy

```text
Σ_exact(E, γ) = G₀(E, γ)⁻¹ - Ḡ(E, γ)⁻¹.
```

The exact self-energy has the retarded dissipative sign and the opposite sign on the
advanced side. The imaginary part is a weighted squared fluctuation of the configuration
resolvents, evaluated on the range of the mean resolvent. This gives the finite-ensemble
version of the reciprocal Cauchy transform inequality in Belinschi, Mai and Speicher,
arXiv:1303.3196, Eqs. (2)–(4), without assuming centering, a Born approximation or a limit.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

variable {H Ω : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [Fintype Ω]

namespace FiniteDisorderEnsemble

variable (ensemble : FiniteDisorderEnsemble (H := H) (Ω := Ω))

/-- The imaginary part of the averaged resolvent quadratic form is the weighted sum of the
configuration identities in the convention `G(z) = (z - H)⁻¹`. -/
theorem im_inner_self_averagedGreenOfRegulator_apply
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (v : H) :
    (inner ℂ v (ensemble.averagedGreenOfRegulator energy regulator v)).im =
      -regulator *
        ∑ ω, ensemble.probability ω *
          ‖ensemble.configurationGreenOfRegulator energy regulator ω v‖ ^ 2 := by
  have him (ω : Ω) :
      (inner ℂ v (ensemble.configurationGreenOfRegulator energy regulator ω v)).im =
        -regulator * ‖ensemble.configurationGreenOfRegulator energy regulator ω v‖ ^ 2 := by
    simpa only [FiniteDisorderEnsemble.configurationGreenOfRegulator,
      spectralParameterOfRegulator_im] using
      QuantumTheory.im_inner_self_resolvent_apply
        (ensemble.configurationHamiltonian ω).1 (ensemble.configurationHamiltonian ω).2
        (spectralParameterOfRegulator energy regulator)
        (by simpa only [spectralParameterOfRegulator_im] using hregulator) v
  change (inner ℂ v ((∑ ω, (ensemble.probability ω : ℂ) •
    ensemble.configurationGreenOfRegulator energy regulator ω) v)).im = _
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right, Complex.im_sum,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him]
  simp_rw [mul_left_comm (ensemble.probability _) (-regulator)]
  rw [← Finset.mul_sum]

/-- Average the uniform lower bound from the finite family of spectral shifts.
The constant does not require selecting a positive-weight configuration. -/
private theorem averagedGreenOfRegulator_antilipschitz
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    ∃ c : NNReal, AntilipschitzWith c (ensemble.averagedGreenOfRegulator energy regulator) := by
  let shift (ω : Ω) := algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
    (ensemble.configurationHamiltonian ω).1
  let G := ensemble.configurationGreenOfRegulator energy regulator
  obtain ⟨B, hB⟩ := Finite.exists_le (fun ω => ‖shift ω‖ ^ 2)
  let K := max 1 B
  have hK : 0 < K := lt_max_of_lt_left zero_lt_one
  refine ⟨_, antilipschitz_of_abs_im_inner_lower _ _ (div_pos (abs_pos.mpr hregulator) hK) ?_⟩
  intro v
  have hpoint (ω : Ω) : ‖v‖ ^ 2 ≤ K * ‖G ω v‖ ^ 2 := by
    have hleft : shift ω * G ω = 1 :=
      spectralShift_mul_resolvent_spectralParameterOfRegulator
        (ensemble.configurationHamiltonian ω).1
        (ensemble.configurationHamiltonian ω).2 energy regulator hregulator
    have h := (shift ω).le_opNorm (G ω v)
    rw [← mul_apply_eq_comp, hleft, one_apply_eq_self] at h
    have hs := pow_le_pow_left₀ (norm_nonneg v) h 2
    rw [mul_pow] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right ((hB ω).trans (le_max_right _ _)) (sq_nonneg _))
  rw [ensemble.im_inner_self_averagedGreenOfRegulator_apply energy regulator hregulator,
    abs_mul, abs_neg, div_mul_eq_mul_div, div_le_iff₀ hK, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [mul_comm _ K]
  calc
    ‖v‖ ^ 2 = ∑ ω, ensemble.probability ω * ‖v‖ ^ 2 := by
      rw [← Finset.sum_mul, ensemble.probability_sum, one_mul]
    _ ≤ ∑ ω, ensemble.probability ω * (K * ‖G ω v‖ ^ 2) :=
      Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hpoint ω) (ensemble.probability_nonneg ω)
    _ = K * ∑ ω, ensemble.probability ω * ‖G ω v‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) hK.le

/-- At any nonzero signed regulator the exact averaged Green operator is a unit in arbitrary
Hilbert-space dimension. -/
theorem averagedGreenOfRegulator_isUnit
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    IsUnit (ensemble.averagedGreenOfRegulator energy regulator) := by
  obtain ⟨_, hanti⟩ := ensemble.averagedGreenOfRegulator_antilipschitz
    energy regulator hregulator
  obtain ⟨_, hopp⟩ := ensemble.averagedGreenOfRegulator_antilipschitz
    energy (-regulator) (neg_ne_zero.mpr hregulator)
  apply QuantumTheory.isUnit_of_antilipschitz_of_star_injective _ hanti
  simpa only [ensemble.star_averagedGreenOfRegulator] using hopp.injective

/-- Canonical exact finite-disorder self-energy at an arbitrary nonzero signed regulator. -/
noncomputable def exactSelfEnergyOfRegulator
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) : H →L[ℂ] H :=
  let hunit := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  (algebraMap ℂ (H →L[ℂ] H) (spectralParameterOfRegulator energy regulator) -
      ensemble.baseHamiltonian.1) - (↑(hunit.unit⁻¹) : H →L[ℂ] H)

/-- At a nonzero signed regulator, the canonical exact self-energy is the unique self-energy
satisfying the exact two-sided Dyson relation for the clean and disorder-averaged Green operators. -/
theorem isSelfEnergy_iff_eq_exactSelfEnergyOfRegulator
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (selfEnergy : H →L[ℂ] H) :
    IsSelfEnergy
        (ensemble.freeGreenOfRegulator energy regulator)
        (ensemble.averagedGreenOfRegulator energy regulator)
        selfEnergy ↔
      selfEnergy = ensemble.exactSelfEnergyOfRegulator energy regulator hregulator := by
  have hunit := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  exact IsSelfEnergy.iff_eq_inverse_sub_inverse
    (spectralShift_mul_resolvent_spectralParameterOfRegulator
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator)
    (resolvent_spectralParameterOfRegulator_mul_spectralShift
      ensemble.baseHamiltonian.1 ensemble.baseHamiltonian.2 energy regulator hregulator)
    hunit.val_inv_mul hunit.mul_val_inv

/-- The canonical exact finite-disorder self-energy satisfies the exact two-sided Dyson relation at
any nonzero signed regulator. -/
theorem exactSelfEnergyOfRegulator_isSelfEnergy
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    IsSelfEnergy
      (ensemble.freeGreenOfRegulator energy regulator)
      (ensemble.averagedGreenOfRegulator energy regulator)
      (ensemble.exactSelfEnergyOfRegulator energy regulator hregulator) := by
  exact (ensemble.isSelfEnergy_iff_eq_exactSelfEnergyOfRegulator
    energy regulator hregulator _).2 rfl

/-- The imaginary part of the exact self-energy on the image of the averaged resolvent
is the signed variance of the resolvent vectors. -/
theorem im_inner_exactSelfEnergyOfRegulator_apply_averagedGreen
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (v : H) :
    let G := ensemble.averagedGreenOfRegulator energy regulator
    (inner ℂ (G v) (ensemble.exactSelfEnergyOfRegulator energy regulator hregulator (G v))).im =
      -regulator * ∑ ω, ensemble.probability ω *
        ‖ensemble.configurationGreenOfRegulator energy regulator ω v - G v‖ ^ 2 := by
  intro G
  let selfEnergy := ensemble.exactSelfEnergyOfRegulator energy regulator hregulator
  let z := spectralParameterOfRegulator energy regulator
  have hG : IsUnit G := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  have hshift : (algebraMap ℂ (H →L[ℂ] H) z - ensemble.baseHamiltonian.1 - selfEnergy) * G = 1 := by
    dsimp only [selfEnergy, z, exactSelfEnergyOfRegulator]
    rw [sub_sub_cancel]
    exact hG.val_inv_mul
  have him := QuantumTheory.im_inner_self_rightInverse_apply
    ensemble.baseHamiltonian.1 selfEnergy G ensemble.baseHamiltonian.2 z hshift v
  dsimp only [G, z] at him
  rw [spectralParameterOfRegulator_im,
    ensemble.im_inner_self_averagedGreenOfRegulator_apply energy regulator hregulator v] at him
  let F := fun ω => ensemble.configurationGreenOfRegulator energy regulator ω v
  have hmean : LinearMap.finiteWeightedAverage ensemble.probability F = G v := by
    simp only [G, F, averagedGreenOfRegulator, average, LinearMap.finiteWeightedAverage,
      LinearMap.finiteWeightedSum_apply, sum_apply, smul_apply]
  have hvar := LinearMap.sum_mul_norm_sub_finiteWeightedAverage_sq_add ensemble.probability
    ensemble.probability_sum F (0 : H)
  simp only [hmean, sub_zero] at hvar
  change -regulator * (∑ ω, ensemble.probability ω * ‖F ω‖ ^ 2) =
    (inner ℂ (G v) (selfEnergy (G v))).im - regulator * ‖G v‖ ^ 2 at him
  rw [← hvar, mul_add] at him
  change (inner ℂ (G v) (selfEnergy (G v))).im =
    -regulator * ∑ ω, ensemble.probability ω * ‖F ω - G v‖ ^ 2
  linarith only [him]

/-- The exact averaged-Dyson self-energy is dissipative in the signed half-plane. -/
theorem exactSelfEnergyOfRegulator_dissipative
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) (v : H) :
    regulator * (inner ℂ v (ensemble.exactSelfEnergyOfRegulator energy regulator hregulator v)).im ≤
      0 := by
  let G := ensemble.averagedGreenOfRegulator energy regulator
  have hG : IsUnit G := ensemble.averagedGreenOfRegulator_isUnit energy regulator hregulator
  let w := (↑(hG.unit⁻¹) : H →L[ℂ] H) v
  have hv : ensemble.averagedGreenOfRegulator energy regulator w = v := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self] using
      congrArg (fun A : H →L[ℂ] H => A v) hG.mul_val_inv
  rw [← hv, ensemble.im_inner_exactSelfEnergyOfRegulator_apply_averagedGreen
    energy regulator hregulator w, ← mul_assoc, mul_neg, ← pow_two, neg_mul]
  exact neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun ω _ =>
    mul_nonneg (ensemble.probability_nonneg ω) (sq_nonneg _)))

end FiniteDisorderEnsemble

end

end Transport
end QuantumTheory
