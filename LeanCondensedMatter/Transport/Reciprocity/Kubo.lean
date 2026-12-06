import LeanCondensedMatter.Transport.Reciprocity.Data
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.FiniteTime
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false

/-!
# Operator time reversal and finite-time Kubo conductivity

Hamiltonian covariance and preservation of operator exponentials give
the reversal law for the Schrödinger propagators. Together with
stationarity of the positive density state, this proves reciprocity of
the mixed-observable Kubo kernel. The contact contribution is also
derived from its operator covariance and Hermiticity.

Unlike exact eigenvector pairing, these operator hypotheses permit a
Kramers antiunitary with square minus identity on state vectors.
The finite-time transform is kept separate from the infinite-time,
zero-switching, DC, and thermodynamic limits.
-/

namespace QuantumTheory.Transport

open QuantumTheory.LinearResponse
open ContinuousLinearMap

noncomputable section

namespace KuboTimeReversalData

/-- Self-adjointness is preserved by free Heisenberg evolution. -/
private theorem star_evolved_of_selfAdjoint
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (sys : BoundedFreeSystem H) (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) (t : ℝ) :
    star (heisenbergEvolution (freePropagatorGroup sys) t A) =
      heisenbergEvolution (freePropagatorGroup sys) t A := by
  rw [← map_star, ContinuousLinearMap.star_eq_adjoint, hA.adjoint_eq]

variable {M d H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] [FiniteDimensional ℂ H]
variable (data : KuboTimeReversalData M d H)

/-- Complex conjugation of the Schrödinger generator reverses its sign. -/
theorem transform_schrodingerGenerator (m : M) :
    data.timeReversal.conjugateOperator (schrodingerGenerator (data.system m)) =
      -(schrodingerGenerator (data.system (data.reverse m))) := by
  simp only [schrodingerGenerator, data.timeReversal.conjugateOperator.map_smulₛₗ,
    data.hamiltonian_reverse, data.system_hbar]
  have hcoeff :
      (starRingEnd ℂ) (-(Complex.I / (data.hbar : ℂ))) =
        Complex.I / (data.hbar : ℂ) := by
    change star (-(Complex.I / (data.hbar : ℂ))) =
      Complex.I / (data.hbar : ℂ)
    rw [star_neg, star_div₀]
    simp only [RCLike.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hcoeff]
  change (Complex.I / (data.hbar : ℂ)) •
      (data.system (data.reverse m)).hamiltonian.1 =
    -(-(Complex.I / (data.hbar : ℂ)) •
      (data.system (data.reverse m)).hamiltonian.1)
  rw [neg_smul, neg_neg]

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
  rw [heisenbergEvolution_freePropagatorGroup_apply,
    heisenbergEvolution_freePropagatorGroup_apply,
    data.timeReversal.conjugateOperator_mul, data.timeReversal.conjugateOperator_mul,
    data.transform_freePropagator m (-t),
    data.transform_freePropagator m t]

/-- Time reversal exchanges two equilibrium correlation slots, with the
product of their real reversal factors. Stationarity cancels time reversal.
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
    rw [data.timeReversal.conjugateOperator_mul, data.transform_heisenbergEvolution, hTA, hTB]
    simp only [U, c, map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Complex.ofReal_mul]
    rw [mul_comm (q : ℂ) (p : ℂ)]
  have hAstar : star (heisenbergEvolution U (-t) A') =
      heisenbergEvolution U (-t) A' :=
    star_evolved_of_selfAdjoint _ A' hA (-t)
  have hBstar : star B' = B' := by
    rw [ContinuousLinearMap.star_eq_adjoint, hB.adjoint_eq]
  have hstar :
      star ((data.density (data.reverse m)).expectation
          (heisenbergEvolution U (-t) A' * B')) =
        (data.density (data.reverse m)).expectation
          (B' * heisenbergEvolution U (-t) A') := by
    rw [← (data.density (data.reverse m)).expectation_star, star_mul, hBstar, hAstar]
  have hshift :
      (data.density (data.reverse m)).expectation
          (B' * heisenbergEvolution U (-t) A') =
        (data.density (data.reverse m)).expectation
          (heisenbergEvolution U t B' * A') :=
    IsStationary.expectation_mul_heisenbergEvolution_neg U
      (isStationary_toNormalizedExpectation_of_commute_hamiltonian
        (data.system (data.reverse m)) (data.density (data.reverse m))
        (data.density_stationary (data.reverse m))) B' A' t
  calc
    _ = star ((data.density (data.reverse m)).expectation
        (data.timeReversal.conjugateOperator
          (heisenbergEvolution (freePropagatorGroup (data.system m)) t A * B))) := by
      simpa using (congrArg star
        (data.expectation_reverse m
          (heisenbergEvolution (freePropagatorGroup (data.system m)) t A * B))).symm
    _ = c * star ((data.density (data.reverse m)).expectation
        (heisenbergEvolution U (-t) A' * B')) := by
      rw [hprod, map_smul, smul_eq_mul, star_mul, hc, mul_comm]
    _ = _ := by rw [hstar, hshift]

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
  let c : ℂ := ((data.parity i * data.parity j : ℝ) : ℂ)
  have hc : star c = c := by simp [c, RCLike.star_def]
  have hfirst :
      (data.density m).expectation (heisenbergEvolution U t A * B) =
        c * (data.density (data.reverse m)).expectation
          (heisenbergEvolution Up t Bp * Ap) :=
    data.correlation_reverse m t A B Ap Bp (data.parity i) (data.parity j)
      (data.observable (data.reverse m) i).2 (data.observable (data.reverse m) j).2
      (data.observable_reverse m i) (data.observable_reverse m j)
  have hBst : star B = B := by
    rw [ContinuousLinearMap.star_eq_adjoint, (data.observable m j).2.adjoint_eq]
  have hApst : star Ap = Ap := by
    rw [ContinuousLinearMap.star_eq_adjoint, (data.observable (data.reverse m) i).2.adjoint_eq]
  have hsecond :
      (data.density m).expectation (B * heisenbergEvolution U t A) =
        c * (data.density (data.reverse m)).expectation
          (Ap * heisenbergEvolution Up t Bp) := by
    have h := congrArg star hfirst
    have hAst : star (heisenbergEvolution U t A) = heisenbergEvolution U t A :=
      star_evolved_of_selfAdjoint (data.system m) A (data.observable m i).2 t
    have hBpst : star (heisenbergEvolution Up t Bp) = heisenbergEvolution Up t Bp :=
      star_evolved_of_selfAdjoint (data.system (data.reverse m)) Bp
        (data.observable (data.reverse m) j).2 t
    simp only [star_mul, ← DensityOperator.expectation_star, hBst, hApst, hc,
      hAst, hBpst] at h
    exact h.trans (mul_comm _ _)
  rw [map_sub, map_sub, hfirst, hsecond]
  change c * _ - c * _ = c * (_ - _)
  ring

/-- Contact reciprocity requires the matching operator covariance, rather
than following from the measured/source parity alone. -/
theorem contact_expectation_reverse (m : M) (i j : d) :
    (data.density m).expectation ((data.contact m i j).1) =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.density (data.reverse m)).expectation
          ((data.contact (data.reverse m) j i).1) := by
  have hself : star ((data.contact m i j).1) = (data.contact m i j).1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, (data.contact m i j).2.adjoint_eq]
  calc
    _ = star ((data.density m).expectation ((data.contact m i j).1)) := by
      rw [← (data.density m).expectation_star, hself]
    _ = (data.density (data.reverse m)).expectation
          (data.timeReversal.conjugateOperator ((data.contact m i j).1)) :=
      (data.expectation_reverse m _).symm
    _ = _ := by rw [data.contact_reverse m i j, map_smul, smul_eq_mul]

/-- Onsager--Casimir reciprocity of the canonical commutator susceptibility. -/
theorem commutatorSusceptibility_reverse (m : M) (i j : d) (t : ℝ) :
    commutatorSusceptibility
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).toNormalizedExpectation
      (data.observable m i).1 (data.observable m j).1 t 0 =
    ((data.parity i * data.parity j : ℝ) : ℂ) *
      commutatorSusceptibility
        (freePropagatorGroup (data.system (data.reverse m)))
        (data.system (data.reverse m)).hbar
        (data.density (data.reverse m)).toNormalizedExpectation
        (data.observable (data.reverse m) j).1
        (data.observable (data.reverse m) i).1 t 0 := by
  simp only [commutatorSusceptibility, heisenbergEvolution_zero,
    LieRing.of_associative_ring_bracket, DensityOperator.toNormalizedExpectation_apply]
  rw [data.system_hbar m, data.system_hbar (data.reverse m),
    data.observable_commutator_reverse m i j t]
  ring

/-- The existing electric-field normalization applied to each ordered pair.
Its physical interpretation for mixed observables requires matching source
and force conventions; the formula alone does not establish that identification. -/
noncomputable def conductivityFamily
    (volume : PositiveVolume) (omega eta duration : ℝ) :
    M → ConductivityTensor d :=
  fun m =>
    { component := fun i j =>
        (finiteTimeAdiabaticTransform
          (fun t => commutatorSusceptibility
            (freePropagatorGroup (data.system m)) (data.system m).hbar
            (data.density m).toNormalizedExpectation
            (data.observable m i).1 (data.observable m j).1 t 0)
          omega eta duration +
          (data.density m).expectation (data.contact m i j).1) *
        finiteVolumeConductivityNormalization volume omega eta }

/-- Finite-time mixed transport coefficients satisfy the signed exchange
law, including the explicit contact. No DC or bulk limit is used. -/
theorem conductivityFamily_reverse
    (volume : PositiveVolume) (omega eta duration : ℝ) (m : M) (i j : d) :
    (data.conductivityFamily volume omega eta duration m).component i j =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.conductivityFamily volume omega eta duration (data.reverse m)).component j i := by
  let c : ℂ := ((data.parity i * data.parity j : ℝ) : ℂ)
  let K := fun t => commutatorSusceptibility
    (freePropagatorGroup (data.system m)) (data.system m).hbar
    (data.density m).toNormalizedExpectation
    (data.observable m i).1 (data.observable m j).1 t 0
  let K' := fun t => commutatorSusceptibility
    (freePropagatorGroup (data.system (data.reverse m))) (data.system (data.reverse m)).hbar
    (data.density (data.reverse m)).toNormalizedExpectation
    (data.observable (data.reverse m) j).1 (data.observable (data.reverse m) i).1 t 0
  have hK (t : ℝ) : K t = c * K' t :=
    data.commutatorSusceptibility_reverse m i j t
  have htransform : finiteTimeAdiabaticTransform K omega eta duration =
      c * finiteTimeAdiabaticTransform K' omega eta duration := by
    unfold finiteTimeAdiabaticTransform
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    change adiabaticFrequencyPhase omega eta t * K t =
      c * (adiabaticFrequencyPhase omega eta t * K' t)
    rw [hK t]
    ring
  change (finiteTimeAdiabaticTransform K omega eta duration +
    (data.density m).expectation (data.contact m i j).1) *
      finiteVolumeConductivityNormalization volume omega eta =
    c * ((finiteTimeAdiabaticTransform K' omega eta duration +
      (data.density (data.reverse m)).expectation (data.contact (data.reverse m) j i).1) *
      finiteVolumeConductivityNormalization volume omega eta)
  rw [htransform, data.contact_expectation_reverse m i j]
  change (c * _ + c * _) * _ = c * ((_ + _) * _)
  ring

/-- Ordinary unsigned Onsager reciprocity is the special case in which all
selected observables have odd parity, including the charge-current family. -/
theorem conductivityFamily_isOnsagerReciprocal
    (volume : PositiveVolume) (omega eta duration : ℝ)
    (hodd : ∀ i, data.parity i = -1) :
    ConductivityTensor.IsOnsagerReciprocal
      (data.conductivityFamily volume omega eta duration) data.reverse := by
  intro m i j
  simpa [hodd i, hodd j] using data.conductivityFamily_reverse volume omega eta duration m i j

end KuboTimeReversalData

end
end QuantumTheory.Transport
