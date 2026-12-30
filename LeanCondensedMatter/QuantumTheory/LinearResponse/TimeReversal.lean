import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaws
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Antiunitary

import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.RetardedSusceptibility
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.Integrability
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false

/-!
# Time reversal of the Kubo susceptibility

Antiunitary conjugation reverses time and conjugates expectations. Taking
adjoints and using stationarity exchanges the two Hermitian observables.
Compare Seemann et al., arXiv:1507.04947, Eqs. (4), (13)–(22), for the
antiunitary transformation with diagonal parity signs and third operator
equal to the identity. Here the real-time commutator uses a stationary
density, not necessarily a Gibbs state. No transport normalization enters.
-/

namespace QuantumTheory.LinearResponse

open ContinuousLinearMap MeasureTheory

noncomputable section

/-- Microscopic time reversal for bounded dynamics, without a choice of
paired eigenvectors or a constraint on the square of the antiunitary. -/
structure KuboTimeReversalData (M d H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- Reversal of the time-reversal-odd control parameters. -/
  reverse : M → M
  /-- Bounded Hamiltonian and free evolution at each control parameter. -/
  system : M → BoundedFreeSystem H
  /-- Common reduced Planck constant across the parameter family. -/
  hbar : ℝ
  system_hbar : ∀ m, (system m).hbar = hbar
  /-- Positive normalized stationary density operator. -/
  density : M → DensityOperator H
  density_stationary : ∀ m, Commute (system m).hamiltonian.1 (density m).op
  /-- Microscopic antiunitary on Hilbert-space vectors; no square constraint. -/
  timeReversal : H ≃ₗᵢ⋆[ℂ] H
  hamiltonian_reverse : ∀ m,
    timeReversal.conjugateOperator (system m).hamiltonian.1 =
      (system (reverse m)).hamiltonian.1
  density_reverse : ∀ m,
    timeReversal.conjugateOperator (density m).op = (density (reverse m)).op
  /-- Independently selectable measured/source observables, indexed by kind and direction. -/
  observable : M → d → Observable H
  /-- Time-reversal parity of each observable: even (+1) or odd (-1). -/
  parity : d → ℝ
  parity_sign : ∀ i, parity i = 1 ∨ parity i = -1
  observable_reverse : ∀ m i,
    timeReversal.conjugateOperator (observable m i).1 =
      (parity i : ℂ) • (observable (reverse m) i).1

namespace KuboTimeReversalData

variable {M d H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
variable (data : KuboTimeReversalData M d H)

/-- Microscopic density covariance and the conjugate-linearity of the
trace-class pairing imply the transformation law for arbitrary expectations. -/
theorem expectation_reverse (m : M) (A : H →L[ℂ] H) :
    (data.density (data.reverse m)).expectation (data.timeReversal.conjugateOperator A) =
      star ((data.density m).expectation A) := by
  exact data.timeReversal.conjugateOperator_trace
    ((data.density m).isTraceClass.comp_right A)
    ((data.density (data.reverse m)).isTraceClass.comp_right _)
    (by rw [data.timeReversal.conjugateOperator_mul, data.density_reverse])

/-- Complex conjugation of the Schrödinger generator reverses its sign. -/
theorem transform_schrodingerGenerator (m : M) :
    data.timeReversal.conjugateOperator (schrodingerGenerator (data.system m)) =
      -(schrodingerGenerator (data.system (data.reverse m))) := by
  have _hbar : data.hbar ≠ 0 := data.system_hbar m ▸ (data.system m).hbar_pos.ne'
  simp only [schrodingerGenerator, data.timeReversal.conjugateOperator.map_smulₛₗ,
    data.hamiltonian_reverse, data.system_hbar]
  simp [neg_div, neg_smul]

/-- Hamiltonian covariance induces negative-time covariance of the
free Schrödinger propagator. -/
theorem transform_freePropagator (m : M) (t : ℝ) :
    data.timeReversal.conjugateOperator (freePropagator (data.system m) t) =
      freePropagator (data.system (data.reverse m)) (-t) := by
  rw [freePropagator_eq_exp, freePropagator_eq_exp, data.timeReversal.conjugateOperator_exp,
    data.timeReversal.conjugateOperator.map_smulₛₗ, data.transform_schrodingerGenerator m]
  simp

/-- Antiunitarity reverses the time argument of Heisenberg evolution. -/
theorem transform_heisenbergEvolution (m : M) (t : ℝ)
    (A : H →L[ℂ] H) :
    data.timeReversal.conjugateOperator
        (heisenbergEvolution (freePropagatorGroup (data.system m)) t A) =
      heisenbergEvolution
        (freePropagatorGroup (data.system (data.reverse m))) (-t)
          (data.timeReversal.conjugateOperator A) := by
  simp only [heisenbergEvolution_freePropagatorGroup_apply,
    data.timeReversal.conjugateOperator_mul, data.transform_freePropagator, neg_neg]

/-- Time reversal exchanges two stationary correlation slots, with the
product of their real reversal factors. Stationarity restores the original lag.
The factors need not be signs for this algebraic identity. -/
theorem correlation_reverse (m : M) (t : ℝ)
    (A B A' B' : H →L[ℂ] H) (p q : ℝ)
    (hA : IsSelfAdjoint A') (hB : IsSelfAdjoint B')
    (hTA : data.timeReversal.conjugateOperator A = (p : ℂ) • A')
    (hTB : data.timeReversal.conjugateOperator B = (q : ℂ) • B') :
    (data.density m).expectation
        (heisenbergEvolution (freePropagatorGroup (data.system m)) t A * B) =
      ((p * q : ℝ) : ℂ) * (data.density (data.reverse m)).expectation
        (heisenbergEvolution
          (freePropagatorGroup (data.system (data.reverse m))) t B' * A') := by
  let U := freePropagatorGroup (data.system (data.reverse m))
  let c : ℂ := ((p * q : ℝ) : ℂ)
  have hc : star c = c := by simp [c, RCLike.star_def]
  have hprod :
      data.timeReversal.conjugateOperator
        (heisenbergEvolution (freePropagatorGroup (data.system m)) t A * B) =
      c • (heisenbergEvolution U (-t) A' * B') := by
    simp only [data.timeReversal.conjugateOperator_mul, data.transform_heisenbergEvolution,
      hTA, hTB, map_smul, smul_mul_smul_comm, Complex.ofReal_mul, U, c]
  -- The adjoint exchanges the slots; stationarity moves the lag back to the first.
  rw [← star_star ((data.density m).expectation _), ← data.expectation_reverse,
    hprod, map_smul, smul_eq_mul, star_mul, hc, ← DensityOperator.expectation_star,
    star_mul, hB.star_eq, ← map_star, hA.star_eq, mul_comm _ c]
  congr 1
  exact IsStationary.expectation_mul_heisenbergEvolution_neg U
    (isStationary_expectation_of_commute_hamiltonian
      (data.system (data.reverse m)) (data.density (data.reverse m))
      (data.density_stationary (data.reverse m))) B' A' t

/-- The commutator of independently selected observables obeys the
Onsager--Casimir sign law. Both slots may have different parities. -/
theorem observable_commutator_reverse (m : M) (i j : d) (t : ℝ) :
    let A := (data.observable m i).1
    let B := (data.observable m j).1
    let Ap := (data.observable (data.reverse m) i).1
    let Bp := (data.observable (data.reverse m) j).1
    let U := freePropagatorGroup (data.system m)
    let Up := freePropagatorGroup (data.system (data.reverse m))
    (data.density m).expectation (heisenbergEvolution U t A * B -
      B * heisenbergEvolution U t A) =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.density (data.reverse m)).expectation
          (heisenbergEvolution Up t Bp * Ap - Ap * heisenbergEvolution Up t Bp) := by
  intro A B Ap Bp U Up
  have hfirst := data.correlation_reverse m t A B Ap Bp (data.parity i) (data.parity j)
    (data.observable (data.reverse m) i).2 (data.observable (data.reverse m) j).2
    (data.observable_reverse m i) (data.observable_reverse m j)
  rw [map_sub, map_sub, mul_sub, hfirst, sub_right_inj]
  have h := congrArg star hfirst
  simp only [A, B, Ap, Bp, star_mul, ← DensityOperator.expectation_star, ← map_star,
    RCLike.star_def, Complex.conj_ofReal,
    (data.observable m i).2.star_eq, (data.observable m j).2.star_eq,
    (data.observable (data.reverse m) i).2.star_eq,
    (data.observable (data.reverse m) j).2.star_eq] at h
  exact h.trans (mul_comm _ _)

/-- Onsager--Casimir reciprocity of the canonical commutator susceptibility. -/
theorem commutatorSusceptibility_reverse (m : M) (i j : d) (t : ℝ) :
    commutatorSusceptibility
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).expectation
      (data.observable m i).1 (data.observable m j).1 t 0 =
    ((data.parity i * data.parity j : ℝ) : ℂ) *
      commutatorSusceptibility
        (freePropagatorGroup (data.system (data.reverse m)))
        (data.system (data.reverse m)).hbar
        (data.density (data.reverse m)).expectation
        (data.observable (data.reverse m) j).1
        (data.observable (data.reverse m) i).1 t 0 := by
  simp only [commutatorSusceptibility, heisenbergEvolution_zero,
    LieRing.of_associative_ring_bracket]
  rw [(data.system_hbar m).trans (data.system_hbar (data.reverse m)).symm,
    data.observable_commutator_reverse m i j t, mul_left_comm]

private theorem integral_eq_mul_of_pointwise {f g : ℝ → ℂ} (c : ℂ)
    (_hf : Integrable f) (hg : Integrable g) (heq : ∀ t, f t = c * g t) :
    (∫ t, f t) = c * ∫ t, g t := by
  have hsigned := hg.const_mul c
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall heq)

/-- Signed reciprocity of the switched susceptibility at positive rate.
Both transforms converge by bounded free dynamics. -/
theorem adiabaticFrequencyDomainSusceptibility_reverse
    (m : M) (i j : d) (ω η : ℝ) (hη : 0 < η) :
    adiabaticFrequencyDomainSusceptibility
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).expectation
      (data.observable m i).1 (data.observable m j).1 ω η
      (adiabaticIntegrable_of_bounded_pos (data.system m) _ _ _ _ _ hη).integrable =
    ((data.parity i * data.parity j : ℝ) : ℂ) *
      adiabaticFrequencyDomainSusceptibility
        (freePropagatorGroup (data.system (data.reverse m)))
        (data.system (data.reverse m)).hbar
        (data.density (data.reverse m)).expectation
        (data.observable (data.reverse m) j).1 (data.observable (data.reverse m) i).1 ω η
        (adiabaticIntegrable_of_bounded_pos (data.system (data.reverse m)) _ _ _ _ _ hη).integrable := by
  have hforward : Integrable (fun τ => adiabaticFrequencySusceptibilityIntegrand
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).expectation (data.observable m i).1 (data.observable m j).1 ω η τ) :=
    (adiabaticIntegrable_of_bounded_pos (data.system m) _ _ _ _ _ hη).integrable
  have hreverse : Integrable (fun τ => adiabaticFrequencySusceptibilityIntegrand
      (freePropagatorGroup (data.system (data.reverse m))) (data.system (data.reverse m)).hbar
      (data.density (data.reverse m)).expectation (data.observable (data.reverse m) j).1
      (data.observable (data.reverse m) i).1 ω η τ) :=
    (adiabaticIntegrable_of_bounded_pos (data.system (data.reverse m)) _ _ _ _ _ hη).integrable
  refine integral_eq_mul_of_pointwise ((data.parity i * data.parity j : ℝ) : ℂ)
    hforward hreverse ?_
  intro t
  rcases lt_or_ge t 0 with ht | ht
  · simp [ht]
  · simp only [adiabaticFrequencySusceptibilityIntegrand,
      retardedSusceptibility_eq_commutatorSusceptibility_of_le _ _ _ _ _ ht,
      data.commutatorSusceptibility_reverse m i j t]
    rw [mul_left_comm]

end KuboTimeReversalData

end
end QuantumTheory.LinearResponse
