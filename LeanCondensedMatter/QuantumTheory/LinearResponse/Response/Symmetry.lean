import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Channel
import Mathlib.Algebra.Lie.OfAssociative

set_option linter.style.header false

/-!
# Unitary spatial symmetries of the Kubo response

A complex-linear star-algebra symmetry of bounded observables that fixes the
free propagators commutes with Heisenberg evolution. If the equilibrium
expectation is invariant under the same symmetry, the causal commutator
kernel and the full response channel are invariant after transforming both
measured and source operators.

The kernel has the two-slot transformation law of Seemann et al.,
arXiv:1507.04947, Eqs. (3), (12), at fixed background and with the extra
operator equal to the identity. The coefficients index the transformed
operator first: `R i k` corresponds to the entry `D k i` for the measured
family, and likewise for the source. The two matrices need not coincide.

The channel proof also transforms the first-order observable variation:
it does **not** discard the contact contribution. These statements are
independent of specific current operators and physical conductivity
normalization. Antiunitary time reversal, which reverses time, is a
different symmetry and belongs to the reciprocity theory.
-/

namespace QuantumTheory.LinearResponse

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (U : Multiplicative ℝ →* unitary (H →L[ℂ] H))
variable (Φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H))

/-- A star-algebra symmetry fixing every free propagator commutes with
Heisenberg evolution. This is derived from multiplicativity and
preservation of the star operation, not assumed on the evolved operators. -/
theorem heisenbergEvolution_symmetry
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (t : ℝ) (A : H →L[ℂ] H) :
    heisenbergEvolution U t (Φ A) = Φ (heisenbergEvolution U t A) := by
  simp only [Unitary.conjStarAlgAut_star_apply, map_mul, map_star, hU t]

/-- A symmetry-invariant equilibrium expectation has invariant commutator
susceptibility when *both* measured and source operators are transformed. -/
theorem commutatorSusceptibility_symmetry
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (hbar : ℝ) [NeZero hbar] (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (A B : H →L[ℂ] H) (t s : ℝ) :
    commutatorSusceptibility U hbar expectation (Φ A) (Φ B) t s =
      commutatorSusceptibility U hbar expectation A B t s := by
  simp only [commutatorSusceptibility, heisenbergEvolution_symmetry U Φ hU,
    LieRing.of_associative_ring_bracket, ← map_mul, ← map_sub, hω]

/-- The same microscopic invariance descends to the retarded causal kernel.
The causal support condition is untouched by a unitary spatial symmetry. -/
theorem retardedSusceptibility_symmetry
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (hbar : ℝ) [NeZero hbar] (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (A B : H →L[ℂ] H) (t s : ℝ) :
    retardedSusceptibility U hbar expectation (Φ A) (Φ B) t s =
      retardedSusceptibility U hbar expectation A B t s := by
  simp only [retardedSusceptibility,
    commutatorSusceptibility_symmetry U Φ hU hbar expectation hω]

/-- The explicit contact expectation transforms covariantly under the same
microscopic symmetry as the retarded kernel. -/
theorem expectation_heisenbergEvolution_symmetry
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (C : H →L[ℂ] H) (t : ℝ) :
    expectation (heisenbergEvolution U t (Φ C)) =
      expectation (heisenbergEvolution U t C) := by
  rw [heisenbergEvolution_symmetry U Φ hU t C, hω]

/-- The *full* scalar Kubo response is invariant under a unitary symmetry,
including the observable-variation/contact contribution. A source profile
is held fixed, and no assumption about zero contact or conductivity units
is made. Reindexings and other prescribed images of the three operators
can be substituted directly; this does not interchange sums and integrals. -/
theorem ResponseChannel.causalResponse_symmetry
    (channel : ResponseChannel H)
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (hbar : ℝ) [NeZero hbar] (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (f : ℝ → ℝ) (t : ℝ)
    (hInt : IntervalIntegrable (fun s => (f s : ℂ) * channel.retardedKernel U hbar expectation t s)
      MeasureTheory.volume 0 t) :
    have hi : IntervalIntegrable (fun s => (f s : ℂ) *
      ({ measured := Φ channel.measured, source := Φ channel.source,
         observableVariation := Φ channel.observableVariation } : ResponseChannel H).retardedKernel
        U hbar expectation t s) MeasureTheory.volume 0 t := by
      refine hInt.congr ?_
      intro s _
      exact congrArg ((f s : ℂ) * ·)
        (retardedSusceptibility_symmetry U Φ hU hbar expectation hω _ _ t s).symm
    ({ measured := Φ channel.measured,
       source := Φ channel.source,
       observableVariation := Φ channel.observableVariation } : ResponseChannel H).causalResponse
         U hbar expectation f t hi =
      channel.causalResponse U hbar expectation f t hInt := by
  intro hi
  unfold causalResponse
  refine congrArg₂ (· + ·) (intervalIntegral.integral_congr ?_)
    (expectation_heisenbergEvolution_symmetry U Φ hU expectation hω _ _)
  intro s _
  exact congrArg ((f s : ℂ) * ·)
    (retardedSusceptibility_symmetry U Φ hU hbar expectation hω _ _ t s)

/-- A microscopic spatial symmetry mixing the measured and source operators
linearly induces the corresponding two-index transformation law for the
retarded Kubo kernel. The two coefficient families need not agree.
Their entries are complex because the observable space is complex-linear.

This is derived using the already-owned linearity maps in *both* operator
slots and `retardedSusceptibility_symmetry`, not assumed as a tensor law. -/
theorem retardedSusceptibility_linearMixing
    {I J : Type*} [Fintype I] [Fintype J]
    (measured : I → (H →L[ℂ] H))
    (source : J → (H →L[ℂ] H))
    (R : I → I → ℂ) (S : J → J → ℂ)
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (hbar : ℝ) [NeZero hbar] (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (hMeasured : ∀ i, Φ (measured i) = ∑ k, R i k • measured k)
    (hSource : ∀ j, Φ (source j) = ∑ l, S j l • source l)
    (i : I) (j : J) (t s : ℝ) :
    (∑ k, ∑ l,
      R i k * S j l *
        retardedSusceptibility U hbar expectation (measured k) (source l) t s) =
      retardedSusceptibility U hbar expectation (measured i) (source j) t s := by
  refine Eq.trans ?_ (retardedSusceptibility_symmetry U Φ hU hbar expectation hω
    (measured i) (source j) t s)
  rw [hMeasured i, hSource j]
  let K := retardedSusceptibilityBilinearMap U hbar expectation t s
  change (∑ k, ∑ l, R i k * S j l * K (measured k) (source l)) =
    K (∑ k, R i k • measured k) (∑ l, S j l • source l)
  simp only [map_sum K, map_smul K, LinearMap.sum_apply, LinearMap.smul_apply]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The same mixed-index law holds for the explicitly source-dependent
observable/contact contribution; unlike a purely paramagnetic response,
this term cannot be discarded. -/
theorem expectation_heisenbergEvolution_linearMixing
    {I J : Type*} [Fintype I] [Fintype J]
    (variation : I → J → (H →L[ℂ] H))
    (R : I → I → ℂ) (S : J → J → ℂ)
    (hU : ∀ t : ℝ, Φ (U (Multiplicative.ofAdd t) : H →L[ℂ] H) =
      (U (Multiplicative.ofAdd t) : H →L[ℂ] H))
    (expectation : (H →L[ℂ] H) →L[ℂ] ℂ)
    (hω : ∀ A : H →L[ℂ] H, expectation (Φ A) = expectation A)
    (hVariation : ∀ i j,
      Φ (variation i j) =
        ∑ k, ∑ l, (R i k * S j l) • variation k l)
    (i : I) (j : J) (t : ℝ) :
    (∑ k, ∑ l, (R i k * S j l) *
      expectation (heisenbergEvolution U t (variation k l))) =
      expectation (heisenbergEvolution U t (variation i j)) := by
  simpa only [hVariation i j, map_sum, map_smul, smul_eq_mul] using
    expectation_heisenbergEvolution_symmetry U Φ hU expectation hω (variation i j) t

end
end QuantumTheory.LinearResponse
