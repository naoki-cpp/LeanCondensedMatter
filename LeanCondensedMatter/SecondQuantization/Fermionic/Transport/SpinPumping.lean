import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.QuantumTheory.SpinfulLattice
import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.SourceCoupling

set_option linter.style.header false

/-!
# Exchange-driven spin-current response on a finite spinful lattice

The local exchange field couples to the Pauli spin density with the sign
`H(m) = Hkin - Jex Σ_x m(x)·σ(x)`, as in Chen and Zhang,
Phys. Rev. Lett. 114, 126602 (2015), supplement (S1)–(S4).

The source uses the existing site-matrix construction and canonical bounded
one-body second quantization. The source perturbation is independent of the
measured observable: a spin-current response uses the existing
`ResponseChannel.fixed` and `QuantumTheory.ConservationLaw.conventionalCurrent`
directly, before second quantization. Site-local exchange commutes with the
spin-independent position, so the corresponding velocity and conventional
spin-current vertex are independent of the exchange field. No new current
or response channel is defined here. The continuum local current density,
metallic RA reduction and interface mixing conductance remain separate targets.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory.SpinfulLattice
open QuantumTheory.LinearResponse
open SecondQuantization.Fermionic.Lattice

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Site : Type*} [LinearOrder Site] [Fintype Site]

/-- The positive exchange coupling vertex on the one-body space, real-linear
in the spatial magnetization field. The Hamiltonian uses its negative.
`spinMatrix (2 * Jex)` represents `Jex m·σ`, not the dimensionful
angular momentum density. -/
noncomputable def exchangeOneBodyLinear (Jex : ℝ) :
    (Site → QuantumTheory.SpinHalf.SpinSpace) →ₗ[ℝ]
      ((SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ)) :=
  ((Finsupp.siteMatrixLinear (R := ℂ) (spinfulSite (Site := Site))).restrictScalars ℝ).comp
    (LinearMap.pi fun x : Site =>
      (QuantumTheory.SpinHalf.spinMatrix (2 * Jex)).comp (LinearMap.proj x))

omit [LinearOrder Site] in
private theorem exchangeOneBodyLinear_apply
    (Jex : ℝ) (m : Site → QuantumTheory.SpinHalf.SpinSpace) :
    exchangeOneBodyLinear Jex m =
      ∑ x : Site, ∑ a : Fin 2, ∑ b : Fin 2,
        QuantumTheory.SpinHalf.spinMatrix (2 * Jex) (m x) a b •
          Finsupp.matrixUnit (spinfulSite x a) (spinfulSite x b) := rfl

omit [LinearOrder Site] in
/-- A site-local exchange field commutes with any spatial coordinate operator:
both internal spin modes at a site have the same coordinate. -/
theorem exchangeOneBodyLinear_lie_position_eq_zero
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (Jex : ℝ) (m : Site → QuantumTheory.SpinHalf.SpinSpace) :
    ⁅exchangeOneBodyLinear Jex m,
      SiteGeometry.directionalPosition (spinfulGeometry geometry) direction⁆ = 0 := by
  classical
  let d : SpinfulSite Site → ℂ := fun i => (direction (geometry (ofLex i).1) : ℂ)
  change ⁅exchangeOneBodyLinear Jex m, Finsupp.diagonalOperator d⁆ = 0
  have hunit (x : Site) (a b : Fin 2) :
      ⁅Finsupp.matrixUnit (R := ℂ) (spinfulSite x a) (spinfulSite x b),
        Finsupp.diagonalOperator d⁆ = 0 := by
    apply Finsupp.basisSingleOne.ext
    intro j
    simp only [Finsupp.coe_basisSingleOne]
    ext i
    rw [Finsupp.lie_diagonalOperator_single_apply]
    change (d j - d i) *
      ((Finsupp.matrixUnit (R := ℂ) (spinfulSite x a) (spinfulSite x b))
        (Finsupp.single j 1) i) = 0
    by_cases hi : i = spinfulSite x a
    · by_cases hj : j = spinfulSite x b
      · subst i
        subst j
        simp [d, spinfulSite]
      · simp [Finsupp.matrixUnit, Finsupp.single_apply, hj, Ne.symm hj]
    · simp [Finsupp.matrixUnit, Finsupp.single_apply, hi, Ne.symm hi]
  rw [exchangeOneBodyLinear_apply]
  simp only [sum_lie, smul_lie, hunit, smul_zero, Finset.sum_const_zero]

omit [LinearOrder Site] in
/-- The conventional spin-current vertex derived from position and the full
one-body exchange Hamiltonian is independent of the local exchange field.
The result applies before the bounded one-body Fock lift; it does not identify
a velocity vertex with the spin flux across a chosen interface. -/
theorem conventionalCurrent_exchange_eq_kinetic
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (kinetic : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (hbar Jex spinScale : ℝ) (m : Site → QuantumTheory.SpinHalf.SpinSpace)
    (component : QuantumTheory.SpinHalf.SpinSpace) :
    QuantumTheory.ConservationLaw.conventionalCurrent
      (QuantumTheory.ConservationLaw.heisenbergDerivation hbar
        (kinetic - exchangeOneBodyLinear Jex m)
        (SiteGeometry.directionalPosition (spinfulGeometry geometry) direction))
      (spinOneBodyLinear spinScale component) =
    QuantumTheory.ConservationLaw.conventionalCurrent
      (QuantumTheory.ConservationLaw.heisenbergDerivation hbar kinetic
        (SiteGeometry.directionalPosition (spinfulGeometry geometry) direction))
      (spinOneBodyLinear spinScale component) := by
  simp only [QuantumTheory.ConservationLaw.heisenbergDerivation_apply, sub_lie,
    exchangeOneBodyLinear_lie_position_eq_zero, sub_zero]

/-- The exchange source on the full finite Fock space, with no
fixed-particle-number restriction. -/
noncomputable def boundedExchangeSource (Jex : ℝ) :
    (Site → QuantumTheory.SpinHalf.SpinSpace) →ₗ[ℝ]
      (FiniteLatticeHilbertFock (SpinfulSite Site) →L[ℂ]
        FiniteLatticeHilbertFock (SpinfulSite Site)) :=
  ((boundedOneBodyOperator (Site := SpinfulSite Site)).toLinearMap.restrictScalars ℝ).comp
    (exchangeOneBodyLinear Jex)

/-- The exchange source is self-adjoint for every real spatial spin field,
including fields supported only on the ferromagnetic region. -/
theorem boundedExchangeSource_isSelfAdjoint
    (Jex : ℝ) (m : Site → QuantumTheory.SpinHalf.SpinSpace) :
    IsSelfAdjoint (boundedExchangeSource Jex m) := by
  change IsSelfAdjoint (boundedOneBodyOperator (exchangeOneBodyLinear Jex m))
  rw [exchangeOneBodyLinear_apply]
  simp only [map_sum, map_smul]
  apply isSelfAdjoint_sum
  intro x _
  exact isSelfAdjoint_sum_boundedOneBodyMatrixUnit (spinfulSite x)
    (QuantumTheory.SpinHalf.spinMatrix (2 * Jex) (m x))
    (QuantumTheory.SpinHalf.spinMatrix_isHermitian (2 * Jex) (m x))

/-- Full-Fock realization of the static or instantaneously perturbed
exchange Hamiltonian. The kinetic operator may include fixed interface
hopping and other source-independent terms. -/
noncomputable def boundedExchangeHamiltonian
    (kinetic : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (Jex : ℝ) (m : Site → QuantumTheory.SpinHalf.SpinSpace) :
    FiniteLatticeHilbertFock (SpinfulSite Site) →L[ℂ]
      FiniteLatticeHilbertFock (SpinfulSite Site) :=
  boundedHoppingHamiltonian kinetic - boundedExchangeSource Jex m

theorem boundedExchangeHamiltonian_isSelfAdjoint
    (kinetic : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (hkinetic : kinetic.HasHermitianAmplitudes)
    (Jex : ℝ) (m : Site → QuantumTheory.SpinHalf.SpinSpace) :
    IsSelfAdjoint (boundedExchangeHamiltonian kinetic Jex m) :=
  (isSelfAdjoint_boundedHoppingHamiltonian kinetic hkinetic).sub
    (boundedExchangeSource_isSelfAdjoint Jex m)

/-- The paper's signed time-dependent exchange perturbation follows
exactly from the Hamiltonian evaluated on `m₀ + f(t) δm`. The existing
source-coupling convention already contains the minus sign. -/
theorem boundedExchangeHamiltonian_add_profile_eq_sourceCoupledPerturbation
    (kinetic : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (Jex : ℝ)
    (m₀ δm : Site → QuantumTheory.SpinHalf.SpinSpace) (f : ℝ → ℝ) (t : ℝ) :
    boundedExchangeHamiltonian kinetic Jex (m₀ + f t • δm) =
      boundedExchangeHamiltonian kinetic Jex m₀ +
        sourceCoupledPerturbation f (boundedExchangeSource Jex δm) t := by
  change boundedHoppingHamiltonian kinetic - boundedExchangeSource Jex (m₀ + f t • δm) =
    boundedHoppingHamiltonian kinetic - boundedExchangeSource Jex m₀ +
      (-(f t : ℂ)) • boundedExchangeSource Jex δm
  simp only [map_add, map_smul, neg_smul, Complex.coe_smul]
  abel

end
end SecondQuantization.Fermionic.Transport
