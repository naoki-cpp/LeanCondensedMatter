import LeanCondensedMatter.QuantumTheory.LinearResponse.TimeReversal
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Onsager–Casimir reciprocity for transport

Finite-time reciprocity tests the expectation of the supplied contact.
For displacement-conjugate forces the induced contact cancels the
equal-time term at infinite observation time and positive switching
rate. Neither identity asserts a DC or thermodynamic limit.
-/

namespace QuantumTheory.LinearResponse

open QuantumTheory.Transport
open ContinuousLinearMap
open Set MeasureTheory

noncomputable section

namespace KuboTimeReversalData

variable {M d H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H]
variable (data : KuboTimeReversalData M d H)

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
so their product is the same. The common normalization divides by volume for a
force source, not by the vector-potential electric-field factor (compare the
force coupling and current-density example in Panhans–Ortmann, arXiv:2104.08608).
The signed reversal parallels [Casimir, §2(b)](https://doi.org/10.1103/RevModPhys.17.343).
No DC or thermodynamic limit is taken. -/
theorem displacementForceResponse_reverse
    (volume : PositiveVolume) (ω η : ℝ) (hη : 0 < η)
    (m : M) (i j : d) :
    let R := fun n a b =>
      (ResponseChannel.ofDisplacement (data.system n).hbar (data.system n).hamiltonian.1
        (data.observable n a).1 (data.observable n b).1 1).infiniteTimeAdiabaticResponse
          (freePropagatorGroup (data.system n)) (data.system n).hbar
          (data.density n).expectation ω η
          (adiabaticIntegrable_of_bounded_pos (data.system n) _ _ _ ω η hη).lag / (volume.volume : ℂ)
    R m i j = ((data.parity i * data.parity j : ℝ) : ℂ) * R (data.reverse m) j i := by
  intro R
  have hresponse (n : M) (a b : d) :
      R n a b = (-(Complex.I * (ω : ℂ) - (η : ℂ)) *
        adiabaticFrequencyDomainSusceptibility
          (freePropagatorGroup (data.system n)) (data.system n).hbar
          (data.density n).expectation
          (data.observable n a).1 (data.observable n b).1 ω η
          (adiabaticIntegrable_of_bounded_pos (data.system n) _ _ _ _ _ hη).integrable) /
        (volume.volume : ℂ) := by
    dsimp only [R]
    rw [ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement
      _ _ (isStationary_expectation_of_commute_hamiltonian
        (data.system n) (data.density n) (data.density_stationary n)) _ _ ω η hη]
  rw [hresponse m i j, hresponse (data.reverse m) j i,
    data.adiabaticFrequencyDomainSusceptibility_reverse m i j ω η hη, mul_left_comm, mul_div_assoc]

variable (contact : M → d → d → Observable H)

/-- Microscopic covariance suffices for signed contact expectations.
The converse can fail: a nonzero operator may have zero expectation. -/
theorem contact_expectation_reverse
    (hcontact : ∀ m i j, data.timeReversal.conjugateOperator (contact m i j).1 =
      ((data.parity i * data.parity j : ℝ) : ℂ) • (contact (data.reverse m) j i).1)
    (m : M) (i j : d) :
    (data.density m).expectation ((contact m i j).1) =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.density (data.reverse m)).expectation
          ((contact (data.reverse m) j i).1) := by
  have h := data.expectation_reverse m (contact m i j).1
  rw [hcontact m i j, map_smul, smul_eq_mul, ← DensityOperator.expectation_star,
    (contact m i j).2.star_eq] at h
  exact h.symm

/-- The existing electric-field normalization applied to each ordered pair.
Its physical interpretation for mixed observables requires matching source
and force conventions; the formula alone does not establish that identification. -/
noncomputable def conductivityFamily
    (volume : PositiveVolume) (omega eta duration : ℝ) :
    M → ConductivityTensor d :=
  fun m =>
    { component := fun i j =>
        finiteVolumeConductivityFromVectorPotential volume omega eta
          (finiteTimeAdiabaticTransform
            (fun t => commutatorSusceptibility
              (freePropagatorGroup (data.system m)) (data.system m).hbar
              (data.density m).expectation
              (data.observable m i).1 (data.observable m j).1 t 0)
            omega eta duration
            (intervalIntegrable_finiteTimeCommutatorIntegrand (data.system m)
              (data.density m).expectation _ _ omega eta duration) + (data.density m).expectation (contact m i j).1) }

/-- On a nonnegative observation window each stationary Onsager component is
exactly the normalized causal `ResponseChannel` evaluation with the same
current in both slots and the same contact. This identifies representations,
not a mixed-current force response or a DC limit. -/
theorem conductivityFamily_component_eq_finiteTimeAdiabaticResponse
    (volume : PositiveVolume) (ω η T : ℝ) (hT : 0 ≤ T) (m : M) (i j : d) :
    (data.conductivityFamily contact volume ω η T m).component i j =
      finiteVolumeConductivityFromVectorPotential volume ω η
        ((⟨(data.observable m i).1, (data.observable m j).1, (contact m i j).1⟩ :
          ResponseChannel H).finiteTimeAdiabaticResponse
          (freePropagatorGroup (data.system m)) (data.system m).hbar
          (data.density m).expectation ω η T
          (intervalIntegrable_finiteTimeRetardedIntegrand (data.system m)
            (data.density m).expectation _ _ ω η T hT)) := by
  let channel : ResponseChannel H :=
    ⟨(data.observable m i).1, (data.observable m j).1, (contact m i j).1⟩
  have h := channel.finiteTimeAdiabaticResponse_eq_stationaryLag
    (freePropagatorGroup (data.system m)) (data.system m).hbar
    (data.density m).expectation
    (isStationary_expectation_of_commute_hamiltonian
      (data.system m) (data.density m) (data.density_stationary m)) ω η hT
    (intervalIntegrable_finiteTimeCommutatorIntegrand (data.system m)
      (data.density m).expectation _ _ ω η T)
  exact congrArg (finiteVolumeConductivityFromVectorPotential volume ω η) h.symm

/-- At a nonzero field normalization, signed Onsager–Casimir exchange holds
exactly when the contact expectations transform with the same parity product.
The instantaneous term is a mean, not the operator itself
([Shimizu–Yuge, Eqs. (16)–(18)](https://arxiv.org/pdf/1101.1585#page=3)).
At `ω = η = 0` the totalized inverse
sets both coefficients to zero; that branch is not a DC limit. -/
theorem conductivityFamily_reverse_iff
    (volume : PositiveVolume) (ω η T : ℝ) (m : M) (i j : d) :
    (data.conductivityFamily contact volume ω η T m).component i j =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.conductivityFamily contact volume ω η T (data.reverse m)).component j i ↔
      (data.density m).expectation (contact m i j).1 =
        ((data.parity i * data.parity j : ℝ) : ℂ) *
          (data.density (data.reverse m)).expectation (contact (data.reverse m) j i).1 ∨
      ω = 0 ∧ η = 0 := by
  have hi (n : M) (a b : d) : IntervalIntegrable
      (fun t => adiabaticFrequencyPhase ω η t * commutatorSusceptibility
        (freePropagatorGroup (data.system n)) (data.system n).hbar
        (data.density n).expectation (data.observable n a).1 (data.observable n b).1 t 0)
      MeasureTheory.volume 0 T := by
    have hp : Continuous (adiabaticFrequencyPhase ω η) := by unfold adiabaticFrequencyPhase; fun_prop
    apply Continuous.intervalIntegrable
    exact hp.mul (continuous_commutatorSusceptibility _ _ _ _ _
      (continuous_heisenbergEvolution (data.system n) _) continuous_const)
  have hf := hi m i j
  have hr := hi (data.reverse m) j i
  have hs := hr.const_mul ((data.parity i * data.parity j : ℝ) : ℂ)
  rw [← finiteVolumeConductivityNormalization_eq_zero_iff volume ω η]
  by_cases h : finiteVolumeConductivityNormalization volume ω η = 0
  · simp [conductivityFamily, finiteVolumeConductivityFromVectorPotential, h]
  have hphase (t : ℝ) (z : ℂ) : adiabaticFrequencyPhase ω η t *
      (((data.parity i * data.parity j : ℝ) : ℂ) * z) =
      ((data.parity i * data.parity j : ℝ) : ℂ) * (adiabaticFrequencyPhase ω η t * z) :=
    mul_left_comm ..
  simp only [conductivityFamily, finiteVolumeConductivityFromVectorPotential, finiteTimeAdiabaticTransform,
    data.commutatorSusceptibility_reverse m i j, hphase]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_add, mul_left_inj' h,
    add_right_inj, or_iff_left h]

/-- Under signed Onsager–Casimir exchange, the *unsigned* tensor law holds
exactly when every nonzero response couples observables of equal parity.
This includes both all-odd charge currents and all-even families. Signed
reciprocity alone permits a nonzero opposite-parity coefficient: its reversed
transpose has the opposite sign. Compare the spin/charge signs of Jacquod et al.,
Phys. Rev. B 86, 155118 (2012), Table IV. -/
theorem conductivityFamily_isOnsagerReciprocal_iff
    (hcontact : ∀ m i j, (data.density m).expectation (contact m i j).1 =
      ((data.parity i * data.parity j : ℝ) : ℂ) *
        (data.density (data.reverse m)).expectation (contact (data.reverse m) j i).1)
    (volume : PositiveVolume) (omega eta duration : ℝ) :
    let σ := data.conductivityFamily contact volume omega eta duration
    ConductivityTensor.IsOnsagerReciprocal σ data.reverse ↔
      ∀ m i j, (σ m).component i j ≠ 0 → data.parity i = data.parity j := by
  intro σ
  have hsign (i j : d) :
      ((data.parity i * data.parity j : ℝ) : ℂ) = 1 ↔ data.parity i = data.parity j := by
    rw [Complex.ofReal_eq_one]
    rcases data.parity_sign j with hj | hj <;> simp [hj, neg_eq_iff_eq_neg]
  have hsigned (m i j) :=
    (data.conductivityFamily_reverse_iff contact volume omega eta duration m i j).mpr
      (.inl (hcontact m i j))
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
    (data.density m).expectation (data.observable m a).1 (data.observable m b).1 t 0
  let N := finiteVolumeConductivityNormalization volume ω η
  have hd (a b : d) : HasDerivAt
      (fun T => (data.conductivityFamily contact volume ω η T m).component a b)
      (K a b 0 * N) 0 := by
    have hc : Continuous (K a b) :=
      continuous_commutatorSusceptibility _ _ _ _ _
        (continuous_heisenbergEvolution (data.system m) _) continuous_const
    have hp : Continuous (adiabaticFrequencyPhase ω η) := by
      unfold adiabaticFrequencyPhase
      fun_prop
    have h := ((hp.mul hc).integral_hasStrictDerivAt 0 0).hasDerivAt
    simp only [Pi.mul_apply, adiabaticFrequencyPhase_zero_time, one_mul] at h
    exact (h.add_const ((data.density m).expectation (contact m a b).1)).mul_const N
  have hK : K i j 0 ≠ 0 := by
    simp only [K, commutatorSusceptibility, heisenbergEvolution_zero]
    exact mul_ne_zero (div_ne_zero Complex.I_ne_zero
      (Complex.ofReal_ne_zero.mpr (data.system m).hbar_pos.ne')) hcomm
  have h := ((hd i j).sub (hd j i)).div_const 2
  rw [show K j i 0 = -K i j 0 from commutatorSusceptibility_swap _ _ _ _ _ 0 0,
    neg_mul, sub_neg_eq_add, ← two_mul, mul_div_cancel_left₀ _ two_ne_zero] at h
  have hN : N ≠ 0 :=
    mt (finiteVolumeConductivityNormalization_eq_zero_iff volume ω η).mp (not_and_or.mpr hrate)
  exact (h.eventually_ne (c := 0) (mul_ne_zero hK hN)).filter_mono
    (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))

end KuboTimeReversalData

end
end QuantumTheory.LinearResponse
