import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.Bounded
import LeanCondensedMatter.QuantumTheory.SpinfulLattice
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.SourceCoupling
import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct

set_option linter.style.header false

/-!
# Exchange-driven spin-current response on a finite spinful lattice

The local exchange field couples to the Pauli spin density with the sign
`H(m) = Hkin - Jex Σ_x m(x)·σ(x)`, as in Chen and Zhang,
Phys. Rev. Lett. 114, 126602 (2015), supplement (S1)–(S4).

The source uses the existing site-matrix construction and the canonical
bounded one-body second quantization. The measured conventional spin
current is the lift of the symmetric velocity/spin product, not a product
of two many-body operators. A supplied source-independent kinetic velocity
is used, with spin scale 2 for the Pauli current or ℏ for angular momentum.
The measured observable therefore has zero explicit exchange-source contact.

This is a finite-lattice, spatially integrated current for one prescribed
spatial exchange-field profile and a scalar time dependence. Neither the
continuum local derivative in (S4), the metallic RA reduction (S8), nor
the interface mixing conductance is assumed or derived here.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory.SpinfulLattice
open QuantumTheory.LinearResponse
open SecondQuantization.Fermionic.Lattice

noncomputable section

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
  change IsSelfAdjoint (boundedOneBodyOperator
    (∑ x : Site, ∑ a : Fin 2, ∑ b : Fin 2,
      QuantumTheory.SpinHalf.spinMatrix (2 * Jex) (m x) a b •
        Finsupp.matrixUnit (spinfulSite x a) (spinfulSite x b)))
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

/-- Conventional spin-current / exchange-source channel. Its measured
vertex is the second quantization of the one-body anticommutator divided
by two. The velocity is fixed independently of the exchange source;
the spin scale is explicit to distinguish the Pauli and angular-momentum
current conventions. -/
noncomputable def spinPumpingChannel
    (velocity : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (spinScale Jex : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (δm : Site → QuantumTheory.SpinHalf.SpinSpace) :
    ResponseChannel (FiniteLatticeHilbertFock (SpinfulSite Site)) :=
  ResponseChannel.fixed
    (boundedOneBodyOperator (LinearMap.symmetrizedProduct (K := ℂ)
      velocity (spinOneBodyLinear spinScale component)))
    (boundedExchangeSource Jex δm)

/-- The exchange source in the spin-pumping response channel is physical
(self-adjoint), not an arbitrary complex-valued response vertex. -/
theorem spinPumpingChannel_source_isSelfAdjoint
    (velocity : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (spinScale Jex : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (δm : Site → QuantumTheory.SpinHalf.SpinSpace) :
    IsSelfAdjoint (spinPumpingChannel velocity spinScale Jex component δm).source :=
  boundedExchangeSource_isSelfAdjoint Jex δm

/-- The paper's signed time-dependent exchange perturbation follows
exactly from the Hamiltonian evaluated on `m₀ + f(t) δm`. The existing
source-coupling convention already contains the minus sign. -/
theorem boundedExchangeHamiltonian_add_profile_eq_sourceCoupledPerturbation
    (kinetic velocity : (SpinfulSite Site →₀ ℂ) →ₗ[ℂ] (SpinfulSite Site →₀ ℂ))
    (spinScale Jex : ℝ) (component : QuantumTheory.SpinHalf.SpinSpace)
    (m₀ δm : Site → QuantumTheory.SpinHalf.SpinSpace) (f : ℝ → ℝ) (t : ℝ) :
    boundedExchangeHamiltonian kinetic Jex (m₀ + f t • δm) =
      boundedExchangeHamiltonian kinetic Jex m₀ +
        sourceCoupledPerturbation f
          (spinPumpingChannel velocity spinScale Jex component δm).source t := by
  change boundedHoppingHamiltonian kinetic - boundedExchangeSource Jex (m₀ + f t • δm) =
    boundedHoppingHamiltonian kinetic - boundedExchangeSource Jex m₀ +
      (-(f t : ℂ)) • boundedExchangeSource Jex δm
  simp only [map_add, map_smul, neg_smul, Complex.coe_smul]
  abel

end
end SecondQuantization.Fermionic.Transport
