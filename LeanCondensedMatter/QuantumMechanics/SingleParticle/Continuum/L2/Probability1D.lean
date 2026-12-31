import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.L2.Multiplication1D
import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Probability.Integral1D
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

set_option linter.style.header false

/-!
# `L²` probability and charge-density bridges in one dimension

This module connects integrated pointwise probability and charge quantities to their canonical `L²`
realization. It owns the dynamics-independent bridges:

* total probability is the squared `L²` norm;
* expectation of a bounded real multiplication operator is the corresponding smeared probability;
* expectation of the charge-scaled multiplication operator is the corresponding smeared charge
  density.

The Schwartz-to-`L²` specialization also lives here, below any conservation or evolution theorem.
No Laplacian, Schrödinger Hamiltonian, Sobolev domain, or dynamics is introduced here.
-/

namespace QuantumMechanics
namespace SingleParticle
namespace Continuum

noncomputable section

open MeasureTheory
open scoped ENNReal MeasureTheory InnerProductSpace SchwartzMap

private theorem inner_real_mul_self_eq_probabilityDensityValue (r : ℝ) (z : ℂ) :
    inner ℂ z ((r : ℂ) * z) = (r * probabilityDensityValue z : ℂ) := by
  rw [probabilityDensityValue]
  rw [Complex.normSq_eq_conj_mul_self]
  simp [mul_assoc, mul_left_comm, mul_comm]

/-- The whole-space probability integral of the canonical representative of an `L²` wavefunction
is its squared Hilbert norm. -/
theorem totalProbability1D_l2_coe_eq_norm_sq (ψ : ContinuumL2Wavefunction1D) :
    totalProbability1D (fun x => ψ x) (integrable_probabilityDensityValue (Lp.memLp ψ)) = ‖ψ‖ ^ 2 := by
  have _hinner := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ψ ψ
  have _hdensity := (integrable_probabilityDensityValue (Lp.memLp ψ)).ofReal (𝕜 := ℂ)
  apply Complex.ofReal_injective
  calc
    (totalProbability1D (fun x => ψ x) (integrable_probabilityDensityValue (Lp.memLp ψ)) : ℂ) = inner ℂ ψ ψ := by
      rw [MeasureTheory.L2.inner_def, totalProbability1D, ← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simpa only [Complex.ofReal_one, one_mul] using
          (inner_real_mul_self_eq_probabilityDensityValue 1 (ψ x)).symm)
    _ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by simp

/-- For a Schwartz wavefunction, the pointwise probability integral is exactly the squared norm of
its canonical `L²` image. -/
theorem totalProbability1D_schwartz_eq_toLp_norm_sq (ψ : SchwartzMap ℝ ℂ) :
    totalProbability1D (fun x => ψ x) (integrable_probabilityDensityValue (ψ.memLp 2)) =
      ‖ψ.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  rw [← totalProbability1D_l2_coe_eq_norm_sq]
  exact integral_congr_ae ((SchwartzMap.coeFn_toLp ψ 2 (volume : Measure ℝ)).mono
    fun _ h => congrArg probabilityDensityValue h.symm)

/-- Multiplication by an essentially bounded test preserves the integrability
of the pointwise inner product of two square-integrable functions. -/
theorem integrable_inner_realTest_mul (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ))
    (ψ φ : ContinuumL2Wavefunction1D) :
    Integrable (fun x => inner ℂ (ψ x) (realLInfMultiplier1D test htest x * φ x)) := by
  let f := realLInfMultiplier1D test htest
  have hm : (l2MultiplicationOperator1D f φ : ℝ → ℂ) =ᵐ[volume]
      fun x => f x * φ x := Lp.coeFn_lpSMul (r := (2 : ℝ≥0∞)) f φ
  exact (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) ψ
    (l2MultiplicationOperator1D f φ)).congr (hm.mono fun x hx => congrArg (inner ℂ (ψ x)) hx)

/-- A bounded test gives an integrable smeared density for every wavefunction in `L²`. -/
theorem integrable_test_mul_probabilityDensityValue (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ))
    (ψ : ContinuumL2Wavefunction1D) :
    Integrable (fun x => test x * probabilityDensityValue (ψ x)) := by
  apply (integrable_inner_realTest_mul test htest ψ ψ).re.congr
  filter_upwards [htest.coeFn_toLp] with x hx
  change (inner ℂ (ψ x) (realLInfMultiplier1D test htest x * ψ x)).re = _
  unfold realLInfMultiplier1D
  rw [hx, inner_real_mul_self_eq_probabilityDensityValue]
  simp

/-- The expectation of multiplication by a bounded real test function is the complexification of
its whole-space smeared probability density:

`⟪ψ, M_test ψ⟫ = ∫ test(x) |ψ(x)|² dx`.

The `MemLp ... ∞` hypothesis is the explicit boundedness condition needed to make `M_test` a bounded
operator on all of `L²`. -/
theorem inner_realTestMultiplicationOperator1D_eq_wholeSpaceSmearedProbabilityDensity1D
    (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ))
    (ψ : ContinuumL2Wavefunction1D) :
    inner ℂ ψ (l2MultiplicationOperator1D (realLInfMultiplier1D test htest) ψ) =
      (wholeSpaceSmearedProbabilityDensity1D test (fun x => ψ x)
        (integrable_test_mul_probabilityDensityValue test htest ψ) : ℂ) := by
  have _hi := integrable_inner_realTest_mul test htest ψ ψ
  have _hr := (integrable_test_mul_probabilityDensityValue test htest ψ).ofReal (𝕜 := ℂ)
  rw [L2Multiplication.inner_multiplicationOperator_eq_integral]
  unfold wholeSpaceSmearedProbabilityDensity1D
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [htest.coeFn_toLp] with x hx
  rw [hx]
  simpa using inner_real_mul_self_eq_probabilityDensityValue (test x) (ψ x)

/-- The bounded one-particle charge-density observable `q M_test` on continuum `L²`. -/
noncomputable def l2ChargeDensityOperator1D
    (q : ℝ) (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ)) :
    ContinuumL2Wavefunction1D →L[ℂ] ContinuumL2Wavefunction1D :=
  (q : ℂ) • l2MultiplicationOperator1D (realLInfMultiplier1D test htest)

/-- The `L²` expectation of the bounded charge-density observable is exactly the complexification of
`∫ test(x) q |ψ(x)|² dx`.

This is the analytic one-particle charge-density identity required by #1093. The only operator-domain
hypothesis is the explicit `L∞` boundedness of the real test function. -/
theorem inner_l2ChargeDensityOperator1D_eq_wholeSpaceSmearedChargeDensity1D
    (q : ℝ) (test : ℝ → ℝ)
    (htest : MemLp (fun x => (test x : ℂ)) ∞ (volume : Measure ℝ))
    (ψ : ContinuumL2Wavefunction1D) :
    inner ℂ ψ (l2ChargeDensityOperator1D q test htest ψ) =
      (wholeSpaceSmearedChargeDensity1D q test (fun x => ψ x)
        (integrable_test_mul_chargeDensityValue q
          (integrable_test_mul_probabilityDensityValue test htest ψ)) : ℂ) := by
  rw [l2ChargeDensityOperator1D, smul_apply, inner_smul_right,
    inner_realTestMultiplicationOperator1D_eq_wholeSpaceSmearedProbabilityDensity1D,
    wholeSpaceSmearedChargeDensity1D_eq_charge_mul_probability q test (fun x => ψ x)
      (integrable_test_mul_probabilityDensityValue test htest ψ), Complex.ofReal_mul]

end
end Continuum
end SingleParticle
end QuantumMechanics
