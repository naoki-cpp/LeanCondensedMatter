import LeanCondensedMatter.Transport.Reciprocity.Data
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option linter.style.header false

/-!
# Operator time reversal and conjugate-force Kubo reciprocity

Hamiltonian covariance and preservation of operator exponentials give
the reversal law for the Schrödinger propagators. Together with
stationarity of the positive density state, this proves reciprocity of
the mixed-observable Kubo kernel. The contact contribution is also
derived from its operator covariance and Hermiticity.

Unlike exact eigenvector pairing, these operator hypotheses permit a
Kramers antiunitary with square minus identity on state vectors.
Current/current conductivity is treated at finite observation time. The
displacement-force response also admits a fixed-positive-rate infinite-time
identity; neither zero-switching, DC, nor thermodynamic limits are asserted.
-/

namespace QuantumTheory.Transport

open QuantumTheory.LinearResponse
open ContinuousLinearMap
open Set MeasureTheory

noncomputable section

namespace KuboTimeReversalData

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
  have hstar :
      star ((data.density (data.reverse m)).expectation
          (heisenbergEvolution U (-t) A' * B')) =
        (data.density (data.reverse m)).expectation
          (B' * heisenbergEvolution U (-t) A') := by
    rw [← (data.density (data.reverse m)).expectation_star, star_mul, hB.star_eq,
      ← map_star, hA.star_eq]
  have hshift :
      (data.density (data.reverse m)).expectation
          (B' * heisenbergEvolution U (-t) A') =
        (data.density (data.reverse m)).expectation
          (heisenbergEvolution U t B' * A') :=
    IsStationary.expectation_mul_heisenbergEvolution_neg U
      (isStationary_toNormalizedFunctional_of_commute_hamiltonian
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
  have hsecond :
      (data.density m).expectation (B * heisenbergEvolution U t A) =
        c * (data.density (data.reverse m)).expectation
          (Ap * heisenbergEvolution Up t Bp) := by
    have h := congrArg star hfirst
    simp only [A, B, Ap, Bp, star_mul, ← DensityOperator.expectation_star, ← map_star, hc,
      (data.observable m i).2.star_eq, (data.observable m j).2.star_eq,
      (data.observable (data.reverse m) i).2.star_eq,
      (data.observable (data.reverse m) j).2.star_eq] at h
    exact h.trans (mul_comm _ _)
  rw [map_sub, map_sub, hfirst, hsecond]
  change c * _ - c * _ = c * (_ - _)
  ring

/-- Onsager--Casimir reciprocity of the canonical commutator susceptibility. -/
theorem commutatorSusceptibility_reverse (m : M) (i j : d) (t : ℝ) :
    commutatorSusceptibility
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).toNormalizedFunctional
      (data.observable m i).1 (data.observable m j).1 t 0 =
    ((data.parity i * data.parity j : ℝ) : ℂ) *
      commutatorSusceptibility
        (freePropagatorGroup (data.system (data.reverse m)))
        (data.system (data.reverse m)).hbar
        (data.density (data.reverse m)).toNormalizedFunctional
        (data.observable (data.reverse m) j).1
        (data.observable (data.reverse m) i).1 t 0 := by
  simp only [commutatorSusceptibility, heisenbergEvolution_zero,
    LieRing.of_associative_ring_bracket, DensityOperator.toNormalizedFunctional_apply]
  rw [data.system_hbar m, data.system_hbar (data.reverse m),
    data.observable_commutator_reverse m i j t]
  ring

/-- Reciprocity of the fixed-rate susceptibility of any two observables.
No independently supplied contact or observation-time limit is needed for
this transform identity. -/
theorem adiabaticFrequencyDomainSusceptibility_reverse
    (m : M) (i j : d) (ω η : ℝ) :
    adiabaticFrequencyDomainSusceptibility
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).toNormalizedFunctional
      (data.observable m i).1 (data.observable m j).1 ω η =
    ((data.parity i * data.parity j : ℝ) : ℂ) *
      adiabaticFrequencyDomainSusceptibility
        (freePropagatorGroup (data.system (data.reverse m)))
        (data.system (data.reverse m)).hbar
        (data.density (data.reverse m)).toNormalizedFunctional
        (data.observable (data.reverse m) j).1 (data.observable (data.reverse m) i).1 ω η := by
  simp only [← infiniteTimeAdiabaticTransform_commutator_eq_susceptibility]
  unfold infiniteTimeAdiabaticTransform
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  change adiabaticFrequencyPhase ω η t *
    commutatorSusceptibility
      (freePropagatorGroup (data.system m)) (data.system m).hbar
      (data.density m).toNormalizedFunctional
      (data.observable m i).1 (data.observable m j).1 t 0 = _
  rw [data.commutatorSusceptibility_reverse m i j t]
  ring

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Onsager--Casimir reciprocity for displacement-conjugate forces.
The perturbation is minus the force times the source displacement. The
measured current is the Heisenberg derivative of the measured displacement,
and its source-induced contact is fixed by `ResponseChannel.ofDisplacement`.
The existing displacement response identity cancels the equal-time boundary;
no separate contact covariance or commutativity of displacements is assumed.

In particular, a symmetric position/angular-momentum displacement gives the
proper current (form the displacement before a one-body Lie realization).
The parities here belong to the displacements; both derivative parities flip,
so their product is the same. The common volume normalization is for force,
not vector potential. The observation-time limit is taken at positive eta;
no DC or thermodynamic limit is asserted. -/
theorem displacementForceResponse_reverse
    (volume : PositiveVolume) (ω η : ℝ) (hη : 0 < η)
    (m : M) (i j : d) :
    let R := fun n a b =>
      (ResponseChannel.ofDisplacement (data.system n).hbar (data.system n).hamiltonian.1
        (data.observable n a).1 (data.observable n b).1 1).infiniteTimeAdiabaticResponse
          (freePropagatorGroup (data.system n)) (data.system n).hbar
          (data.density n).toNormalizedFunctional ω η / (volume.volume : ℂ)
    R m i j = ((data.parity i * data.parity j : ℝ) : ℂ) * R (data.reverse m) j i := by
  intro R
  have hresponse (n : M) (a b : d) :
      R n a b = (-(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility
          (freePropagatorGroup (data.system n)) (data.system n).hbar
          (data.density n).toNormalizedFunctional
          (data.observable n a).1 (data.observable n b).1 ω η) /
        (volume.volume : ℂ) := by
    dsimp only [R]
    rw [ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement
      _ (data.system n) (data.density n).toNormalizedFunctional
      (isStationary_toNormalizedFunctional_of_commute_hamiltonian
        (data.system n) (data.density n) (data.density_stationary n))
      (data.observable n a).1 rfl
      (by simp only [ResponseChannel.ofDisplacement, Complex.ofReal_one, one_smul,
      QuantumTheory.ConservationLaw.heisenbergDerivation_apply,
      QuantumTheory.ConservationLaw.heisenbergScale])
      ω η hη]
    rfl
  rw [hresponse m i j, hresponse (data.reverse m) j i,
    data.adiabaticFrequencyDomainSusceptibility_reverse m i j ω η]
  ring

variable (contact : M → d → d → Observable H)

/-- Contact reciprocity requires the matching operator covariance, rather
than following from the measured/source parity alone. -/
theorem contact_expectation_reverse
    (hcontact : ∀ m i j, data.timeReversal.conjugateOperator (contact m i j).1 =
      ((data.parity i * data.parity j : ℝ) : ℂ) • (contact (data.reverse m) j i).1)
    (m : M) (i j : d) :
    (data.density m).expectation ((contact m i j).1) =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.density (data.reverse m)).expectation
          ((contact (data.reverse m) j i).1) := by
  calc
    _ = star ((data.density m).expectation ((contact m i j).1)) := by
      rw [← (data.density m).expectation_star, (contact m i j).2.star_eq]
    _ = (data.density (data.reverse m)).expectation
          (data.timeReversal.conjugateOperator ((contact m i j).1)) :=
      (data.expectation_reverse m _).symm
    _ = _ := by rw [hcontact m i j, map_smul, smul_eq_mul]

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
            (data.density m).toNormalizedFunctional
            (data.observable m i).1 (data.observable m j).1 t 0)
          omega eta duration +
          (data.density m).expectation (contact m i j).1) *
        finiteVolumeConductivityNormalization volume omega eta }

/-- Finite-time mixed transport coefficients satisfy the signed exchange
law, including the explicit contact. No DC or bulk limit is used. -/
theorem conductivityFamily_reverse
    (hcontact : ∀ m i j, data.timeReversal.conjugateOperator (contact m i j).1 =
      ((data.parity i * data.parity j : ℝ) : ℂ) • (contact (data.reverse m) j i).1)
    (volume : PositiveVolume) (omega eta duration : ℝ) (m : M) (i j : d) :
    (data.conductivityFamily contact volume omega eta duration m).component i j =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.conductivityFamily contact volume omega eta duration (data.reverse m)).component j i := by
  let c : ℂ := ((data.parity i * data.parity j : ℝ) : ℂ)
  let K := fun t => commutatorSusceptibility
    (freePropagatorGroup (data.system m)) (data.system m).hbar
    (data.density m).toNormalizedFunctional
    (data.observable m i).1 (data.observable m j).1 t 0
  let K' := fun t => commutatorSusceptibility
    (freePropagatorGroup (data.system (data.reverse m))) (data.system (data.reverse m)).hbar
    (data.density (data.reverse m)).toNormalizedFunctional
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
    (data.density m).expectation (contact m i j).1) *
      finiteVolumeConductivityNormalization volume omega eta =
    c * ((finiteTimeAdiabaticTransform K' omega eta duration +
      (data.density (data.reverse m)).expectation (contact (data.reverse m) j i).1) *
      finiteVolumeConductivityNormalization volume omega eta)
  rw [htransform, data.contact_expectation_reverse contact hcontact m i j]
  change (c * _ + c * _) * _ = c * ((_ + _) * _)
  ring

/-- Under signed Onsager–Casimir exchange, the *unsigned* tensor law holds
exactly when every nonzero response couples observables of equal parity.
This includes both all-odd charge currents and all-even families. Signed
reciprocity alone permits a nonzero opposite-parity coefficient: its reversed
transpose has the opposite sign. Compare the spin/charge signs of Jacquod et al.,
Phys. Rev. B 86, 155118 (2012), Table IV. -/
theorem conductivityFamily_isOnsagerReciprocal_iff
    (hcontact : ∀ m i j, data.timeReversal.conjugateOperator (contact m i j).1 =
      ((data.parity i * data.parity j : ℝ) : ℂ) • (contact (data.reverse m) j i).1)
    (volume : PositiveVolume) (omega eta duration : ℝ) :
    let σ := data.conductivityFamily contact volume omega eta duration
    ConductivityTensor.IsOnsagerReciprocal σ data.reverse ↔
      ∀ m i j, (σ m).component i j ≠ 0 → data.parity i = data.parity j := by
  intro σ
  have hsign (i j : d) :
      ((data.parity i * data.parity j : ℝ) : ℂ) = 1 ↔ data.parity i = data.parity j := by
    rw [Complex.ofReal_eq_one]
    rcases data.parity_sign j with hj | hj <;> simp [hj, neg_eq_iff_eq_neg]
  have hsigned := data.conductivityFamily_reverse contact hcontact volume omega eta duration
  constructor
  · intro h m i j hne
    have heq := hsigned m i j
    rw [← h m i j] at heq
    exact (hsign i j).mp ((mul_eq_right₀ hne).mp heq.symm)
  · intro h m i j
    rw [hsigned m i j, mul_left_eq_self₀, hsign]
    by_cases hz : (σ (data.reverse m)).component j i = 0
    · exact Or.inr hz
    · exact Or.inl (h _ j i hz).symm

open scoped Topology in
/-- A nonzero equal-time current commutator forces a nonzero Hall projection for all
sufficiently short positive observation windows. The lag kernel at zero is the Kubo
commutator of Panhans–Ortmann (arXiv:2104.08608, Eqs. 2–3), written with the measured
operator first. The finite-window conclusion follows by differentiation in the upper
endpoint: a time-independent contact cannot cancel this slope. No DC limit is taken. -/
theorem eventually_hallComponent_ne_zero
    (volume : PositiveVolume) (ω η : ℝ) (hrate : ω ≠ 0 ∨ η ≠ 0)
    (m : M) (i j : d)
    (hcomm : (data.density m).expectation
      ⁅(data.observable m i).1, (data.observable m j).1⁆ ≠ 0) :
    ∀ᶠ T in 𝓝[>] (0 : ℝ), (data.conductivityFamily contact volume ω η T m).hallComponent i j ≠ 0 := by
  let K := fun a b t => commutatorSusceptibility
    (freePropagatorGroup (data.system m)) (data.system m).hbar
    (data.density m).toNormalizedFunctional (data.observable m a).1 (data.observable m b).1 t 0
  let N := finiteVolumeConductivityNormalization volume ω η
  have hd (a b : d) : HasDerivAt
      (fun T => (data.conductivityFamily contact volume ω η T m).component a b)
      (K a b 0 * N) 0 := by
    have hc : Continuous (K a b) :=
      continuous_commutatorSusceptibility_timeDifference _ _ _ _ _
        (continuous_heisenbergEvolution (data.system m) _)
    have hp : Continuous (adiabaticFrequencyPhase ω η) := by
      unfold adiabaticFrequencyPhase
      fun_prop
    have h := ((hp.mul hc).integral_hasStrictDerivAt 0 0).hasDerivAt
    simp only [Pi.mul_apply, adiabaticFrequencyPhase_zero_time, one_mul] at h
    exact (h.add_const ((data.density m).expectation (contact m a b).1)).mul_const N
  have hK : K i j 0 ≠ 0 := by
    simp only [K, commutatorSusceptibility, heisenbergEvolution_zero,
      DensityOperator.toNormalizedFunctional_apply]
    exact mul_ne_zero (div_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (data.system m).hbar_pos.ne')) hcomm
  have hswap : K j i 0 = -K i j 0 := by
    simp only [K, commutatorSusceptibility, heisenbergEvolution_zero,
      DensityOperator.toNormalizedFunctional_apply]
    rw [← mul_neg, ← map_neg, lie_skew]
  have hslope : (K i j 0 * N - K j i 0 * N) / 2 ≠ 0 := by
    rw [hswap, neg_mul, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero]
    exact mul_ne_zero hK (inv_ne_zero (finiteVolumeConductivityDenominator_ne_zero volume ω η hrate))
  have h := ((hd i j).sub (hd j i)).div_const 2
  exact (h.eventually_ne (c := 0) hslope).filter_mono
    (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))

end KuboTimeReversalData

end
end QuantumTheory.Transport
