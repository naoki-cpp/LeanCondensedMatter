import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonInsertion
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.AnalyticDysonPartitionFunction
import LeanCondensedMatter.SecondQuantization.Common.Perturbation.ContinuousDyson
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option linter.style.header false

/-!
# Fermionic Matsubara equation of motion

For modes closed under commutation with the thermal generator, cyclicity
and the canonical anticommutator fix the endpoint contribution of the
Fourier integral. The Gibbs trace may depend on a complex coupling wherever
its partition function is nonzero.
-/

namespace SecondQuantization.Fermionic

open Common NormedSpace

/-- The negative ordered two-point trace at an antiperiodic frequency
solves the one-particle resolvent equation for each column. -/
theorem fermionicMatsubara_equation
    {Mode Config : Type*} [Fintype Mode] [DecidableEq Mode] [Fintype Config]
    (energy : Config → ℝ) (V : Module.End ℂ (Common.AlgebraicFock Config))
    (a : Mode → FiniteContinuousOperator Config) (b : FiniteContinuousOperator Config)
    (β ν : ℝ) (lam : ℂ) (K : Matrix Mode Mode ℂ) (j : Mode)
    (hphase : Complex.exp (Complex.I * (ν : ℂ) * (β : ℂ)) = -1)
    (hZ : analyticDysonPartitionFunction energy β V lam ≠ 0)
    (hCAR : ∀ i, a i * b + b * a i = if i = j then 1 else 0)
    (hcomm : ∀ i, let H := continuousInteractingHamiltonian energy V lam
      a i * H - H * a i = ∑ k, K i k • a k) (i : Mode) :
    let G := fun k => -(∫ t in (0 : ℝ)..β, Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ)) *
      analyticNormalizedTwoInsertionTrace energy V (a k) b β t lam)
    Complex.I * (ν : ℂ) * G i - ∑ k, K i k * G k = if i = j then 1 else 0 := by
  have _hint (k : Mode) := intervalIntegrable_analyticNormalizedTwoInsertionTrace
    energy V (a k) b β (fun t => Complex.exp (Complex.I * (ν : ℂ) * (t : ℂ))) (by fun_prop) lam
  let H := continuousInteractingHamiltonian energy V lam
  let Z := analyticDysonPartitionFunction energy β V lam
  let tr := ContinuousLinearMap.finiteDimensionalOperatorTrace (H := FiniteAnalyticFock Config)
  let U := fun t : ℝ => exp ((-(β - t)) • H)
  let W := fun t : ℝ => exp ((-t) • H)
  let F := fun k t => tr (U t * a k * (W t * b)) * gibbsGermWeight Z
  have hF (k : Mode) (t : ℝ) : HasDerivAt (F k) (-(∑ l, K k l * F l t)) t := by
    have hU : HasDerivAt U (U t * H) t := by
      simpa only [neg_neg, one_smul] using!
        (hasDerivAt_exp_smul_const H (-(β - t))).scomp t (((hasDerivAt_id' t).const_sub β).neg)
    have hW : HasDerivAt W (-(H * W t)) t := by
      simpa only [neg_one_smul ℝ] using!
        (hasDerivAt_exp_smul_const' H (-t)).scomp t (hasDerivAt_id' t).neg
    have hp : HasDerivAt (fun s => U s * a k * (W s * b))
        (-(U t * (∑ l, K k l • a l) * (W t * b))) t := by
      apply ((hU.mul_const (a k)).fun_mul (hW.mul_const b)).congr_deriv
      rw [← hcomm k]
      simp only [H, mul_assoc, sub_mul, mul_sub, neg_sub, neg_mul, mul_neg, ← sub_eq_add_neg]
    apply (((tr.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hp).mul_const
      (gibbsGermWeight Z)).congr_deriv
    change tr (-(U t * (∑ l, K k l • a l) * (W t * b))) * gibbsGermWeight Z = _
    simp only [F, map_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, map_sum,
      mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul, mul_assoc]
  have hend : F i 0 + F i β = if i = j then 1 else 0 := by
    simp only [F, U, W, sub_self, sub_zero, neg_zero, zero_smul, exp_zero, one_mul]
    rw [ContinuousLinearMap.finiteDimensionalOperatorTrace_mul_comm (a i) (exp ((-β) • H) * b),
      ← add_mul, ← map_add, mul_assoc, mul_assoc, ← mul_add, hCAR i,
      gibbsGermWeight_of_ne_zero hZ]
    split
    · rw [mul_one]; exact mul_inv_cancel₀ hZ
    · rw [mul_zero, map_zero, zero_mul]
  let z := Complex.I * (ν : ℂ)
  let Q := fun k (t : ℝ) => Complex.exp (z * (t : ℂ)) * F k t
  have hQ (k : Mode) (t : ℝ) : HasDerivAt (Q k)
      (z * Q k t - ∑ l, K k l * Q l t) t := by
    have hp : HasDerivAt (fun s : ℝ => Complex.exp (z * (s : ℂ)))
        (Complex.exp (z * (t : ℂ)) * z) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using!
        ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).cexp
    apply (hp.fun_mul (hF k t)).congr_deriv
    simp only [Q, Finset.mul_sum, mul_neg, sub_eq_add_neg, mul_assoc]
    simp only [mul_left_comm (Complex.exp _)]
  have hc (k : Mode) : Continuous (Q k) :=
    continuous_iff_continuousAt.mpr fun t => (hQ k t).continuousAt
  have hsum : Continuous (fun t => ∑ k, K i k * Q k t) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (hc k)
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hQ i t)
    (((continuous_const.mul (hc i)).sub hsum).intervalIntegrable 0 β)
  rw [intervalIntegral.integral_sub (((hc i).intervalIntegrable 0 β).const_mul z)
      (hsum.intervalIntegrable 0 β), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (f := fun k t => K i k * Q k t)
      (fun k _ => (continuous_const.mul (hc k)).intervalIntegrable 0 β)] at e
  simp only [intervalIntegral.integral_const_mul] at e
  change z * -(∫ t in (0 : ℝ)..β, Q i t) - ∑ k, K i k * -(∫ t in (0 : ℝ)..β, Q k t) = _
  simp only [mul_neg, Finset.sum_neg_distrib]
  rw [neg_sub_neg, ← neg_sub, e, neg_sub]
  simp only [Q, z, hphase, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_one_mul, one_mul, sub_neg_eq_add]
  exact hend

end SecondQuantization.Fermionic
