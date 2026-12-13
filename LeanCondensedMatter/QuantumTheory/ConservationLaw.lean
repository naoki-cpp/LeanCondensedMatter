import LeanCondensedMatter.Math.Analysis.ConservationLaw.FluxBalanceLaw
import LeanCondensedMatter.Math.Analysis.ConservationLaw.SymmetricLocalizationAlgebra

set_option linter.style.header false

/-!
# Quantum conservation laws

The Heisenberg derivation on a complex associative algebra is

```text
δₕ(A) = (i / ℏ) [h,A].
```

For a time-independent bounded self-adjoint Hamiltonian this is the infinitesimal generator
of Heisenberg time evolution, not the finite-time automorphism itself. See Bratteli and
Robinson, *Operator Algebras and Quantum Statistical Mechanics 1*, Chapter 3, and
Tarasov, *Fractional Heisenberg Equation* (2008), https://arxiv.org/abs/0804.0586.

The ordinary product Leibniz rule identifies this as an inner derivation; see
*Calculus, Gauge Theory and Noncommutative Worlds* (2022), Eq. (17),
https://doi.org/10.3390/sym14030430. Mathlib v4.36.0's `Derivation` requires
commutative multiplication in its domain, so the noncommutative map is retained as
a linear endomorphism with its Leibniz law proved separately.

Its symmetric-product Leibniz rule gives localized transport and source functionals and
the intrinsic flux balance when transport factors through differential test data.
Linear realizations preserve the additive decomposition, while Lie homomorphisms
also intertwine the generator. Neither statement requires preservation of products.

A source-free flux is constructed by `FluxBalanceLaw.absorbSource` when the source
factors through differential tests. A symmetric position--observable dipole derivative
is an evaluation of the full localized evolution; it agrees with a source-free
current on an exact differential only when that current represents the evolution.

Current representations and their extension ambiguity are supplied independently of
Heisenberg dynamics by `Analysis.ConservationLaw.SymmetricLocalizationAlgebra`.
-/

open scoped BigOperators

namespace QuantumTheory
namespace ConservationLaw

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Scalar converting a commutator with the Hamiltonian into the Heisenberg derivative. -/
noncomputable def heisenbergScale (ℏ : ℝ) : ℂ :=
  Complex.I / (ℏ : ℂ)

/-- The Heisenberg derivation as a linear endomorphism of a complex associative algebra. -/
noncomputable def heisenbergDerivation
    (ℏ : ℝ) (h : 𝒜) :
    𝒜 →ₗ[ℂ] 𝒜 :=
  heisenbergScale ℏ • LieAlgebra.ad ℂ 𝒜 h

@[simp]
theorem heisenbergDerivation_apply
    (ℏ : ℝ) (h A : 𝒜) :
    heisenbergDerivation ℏ h A =
      heisenbergScale ℏ • ⁅h, A⁆ :=
  rfl

/-- The ordinary noncommutative Leibniz rule: the Heisenberg map is an inner derivation. -/
theorem heisenbergDerivation_mul (ℏ : ℝ) (h A B : 𝒜) :
    heisenbergDerivation ℏ h (A * B) =
      heisenbergDerivation ℏ h A * B + A * heisenbergDerivation ℏ h B := by
  simp only [heisenbergDerivation_apply, LieRing.of_associative_ring_bracket,
    smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

/-- The symmetric-product Leibniz rule follows from the ordinary Leibniz rule and linearity. -/
theorem heisenbergDerivation_symmetrizedProduct
    (ℏ : ℝ) (h A B : 𝒜) :
    heisenbergDerivation ℏ h (LinearMap.symmetrizedProduct (K := ℂ) A B) =
      LinearMap.symmetrizedProduct (K := ℂ) (heisenbergDerivation ℏ h A) B +
        LinearMap.symmetrizedProduct (K := ℂ) A (heisenbergDerivation ℏ h B) := by
  simp only [heisenbergDerivation_apply, LinearMap.lie_symmetrizedProduct, smul_add,
    map_smul, LinearMap.smul_apply]

/-- Conventional current of an arbitrary observable `m` for a supplied velocity `v`,
`J(v,m) = {v,m}/2`. This is the shared velocity-current vertex for charge
(`m = q • 1`), spin and orbital transport, independently of the Hamiltonian,
representation and particle statistics. It is a bilinear specialization of the
symmetric product, not a new algebraic operation or a claim of a source-free
local continuity equation. For a one-body observable, form this product before
second quantization. A spin-pumping interface flux may instead require
`finiteBondTransport` or a regional balance law. -/
noncomputable abbrev conventionalCurrent : 𝒜 →ₗ[ℂ] 𝒜 →ₗ[ℂ] 𝒜 :=
  LinearMap.symmetrizedProduct (K := ℂ)

/-- The Heisenberg derivative of the symmetric
position--observable dipole. Taking `m` to be a spin or orbital-angular-momentum
component recovers the dipole-derivative observable used for the proper current of Shi et al. (2006)
(https://doi.org/10.1103/PhysRevLett.96.076604) and Go et al.
(https://arxiv.org/abs/2407.00517).

This is a dipole derivative on a common associative operator algebra, not
an assertion that the transported observable is conserved or that its local
torque has a differential current representation. -/
noncomputable def dipoleDerivative
    (ℏ : ℝ) (h X m : 𝒜) : 𝒜 :=
  heisenbergDerivation ℏ h (LinearMap.symmetrizedProduct (K := ℂ) X m)

/-- The dipole derivative equals the transport term plus the symmetrized source moment.
For angular momentum the source is torque, and its moment is the torque dipole.
This is distinct from the double-commutator localization correction and does not
assert origin independence or a local source-free balance. -/
theorem dipoleDerivative_eq_transport_add_sourceMoment
    (ℏ : ℝ) (h X m : 𝒜) :
    dipoleDerivative ℏ h X m =
      conventionalCurrent (heisenbergDerivation ℏ h X) m +
        LinearMap.symmetrizedProduct (K := ℂ) X (heisenbergDerivation ℏ h m) :=
  heisenbergDerivation_symmetrizedProduct ℏ h X m

/-- Changing the position coordinate by a scalar multiple of the identity changes the
dipole derivative by the corresponding multiple of the total source. Thus the proper-current
operator need not be origin independent for a nonconserved observable. This is the algebraic
counterpart of the zero-average-torque condition in Shi et al. (2006), Eqs. (2)–(5);
it does not identify operator-level conservation with vanishing average torque. -/
theorem dipoleDerivative_add_smul_one
    (ℏ : ℝ) (h X m : 𝒜) (a : ℂ) :
    dipoleDerivative ℏ h (X + a • (1 : 𝒜)) m =
      dipoleDerivative ℏ h X m + a • heisenbergDerivation ℏ h m := by
  simp only [dipoleDerivative, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.symmetrizedProduct_comm (1 : 𝒜) m, LinearMap.symmetrizedProduct_one_right]

/-- A fixed linear measurement of the dipole derivative is invariant under every real
coordinate shift exactly when it annihilates the source. For angular momentum, this
tests the torque in that measurement, not vanishing of the torque operator.
See Go et al. (https://arxiv.org/abs/2407.00517), Eqs. (3)–(5) and the discussion
of origin dependence following Eq. (6). -/
theorem map_dipoleDerivative_origin_invariant_iff
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (L : 𝒜 →ₗ[ℂ] B) (ℏ : ℝ) (h X m : 𝒜) :
    (∀ a : ℝ, L (dipoleDerivative ℏ h (X + (a : ℂ) • (1 : 𝒜)) m) =
      L (dipoleDerivative ℏ h X m)) ↔ L (heisenbergDerivation ℏ h m) = 0 := by
  constructor
  · intro hshift
    have hunit := hshift 1
    rw [Complex.ofReal_one, dipoleDerivative_add_smul_one, one_smul, map_add] at hunit
    exact add_left_cancel (hunit.trans (add_zero _).symm)
  · intro hzero a
    rw [dipoleDerivative_add_smul_one, map_add, map_smul, hzero, smul_zero, add_zero]

/-- A linear observable realization preserves the additive decomposition of the
one-body symmetric-product derivative. No multiplication or Lie-bracket preservation is needed. -/
theorem map_heisenbergDerivation_symmetrizedProduct
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (L : 𝒜 →ₗ[ℂ] B) (ℏ : ℝ) (h A C : 𝒜) :
    L (heisenbergDerivation ℏ h (LinearMap.symmetrizedProduct (K := ℂ) A C)) =
      L (LinearMap.symmetrizedProduct (K := ℂ) (heisenbergDerivation ℏ h A) C) +
        L (LinearMap.symmetrizedProduct (K := ℂ) A (heisenbergDerivation ℏ h C)) := by
  rw [heisenbergDerivation_symmetrizedProduct, map_add]

/-- A complex Lie algebra homomorphism intertwines the infinitesimal Heisenberg generators.
Unlike the linear realization of a decomposition, this uses preservation of the Lie bracket. -/
theorem map_heisenbergDerivation
    {B : Type*} [Ring B] [Algebra ℂ B]
    (L : 𝒜 →ₗ⁅ℂ⁆ B) (ℏ : ℝ) (h A : 𝒜) :
    L (heisenbergDerivation ℏ h A) = heisenbergDerivation ℏ (L h) (L A) := by
  simp only [heisenbergDerivation_apply, map_smul, LieHom.map_lie]

section FiniteSites

variable {Site : Type*}

/-- For the layer projection of Go et al. (https://arxiv.org/abs/2407.00517),
Eqs. (9)–(13), an origin shift cancels in the summed proper-current response
exactly when the measured total torque vanishes. Individual layers need not
be origin independent. Only completeness of the layer projections is used. -/
theorem sum_map_localized_dipoleDerivative_origin_invariant_iff [Fintype Site]
    {B : Type*} [AddCommGroup B] [Module ℂ B]
    (L : 𝒜 →ₗ[ℂ] B) (ℏ : ℝ) (h X m : 𝒜) (P : Site → 𝒜) (hP : ∑ z, P z = 1) :
    (∀ a : ℝ, (∑ z, L (LinearMap.symmetrizedProduct (K := ℂ)
      (dipoleDerivative ℏ h (X + (a : ℂ) • (1 : 𝒜)) m) (P z))) =
      ∑ z, L (LinearMap.symmetrizedProduct (K := ℂ) (dipoleDerivative ℏ h X m) (P z))) ↔
      L (heisenbergDerivation ℏ h m) = 0 := by
  simp only [← map_sum, hP, LinearMap.symmetrizedProduct_one_right]
  exact map_dipoleDerivative_origin_invariant_iff L ℏ h X m

/-- Outgoing bond transport of an arbitrary observable, using the symmetric product
of that observable with the charge-one bond current. For a partition by orthogonal
site projections the bond generator uses only the corresponding hopping blocks.
This is a chosen antisymmetric decomposition of the current influx of Go et al.,
Phys. Rev. Research 2, 033401 (2020), Appendix F, Eq. (F6)
(https://doi.org/10.1103/PhysRevResearch.2.033401).
It is a conventional transport term, not the proper current or a unique local
current density. A physical bond interpretation requires orthogonal self-adjoint
site projections, a self-adjoint Hamiltonian and observable, and locality of the
observable with respect to the projections. The algebraic definition needs none
of these hypotheses. -/
noncomputable def finiteBondTransport
    (ℏ : ℝ) (h m : 𝒜) (P : Site → 𝒜) (x y : Site) : 𝒜 :=
  LinearMap.symmetrizedProduct (K := ℂ)
    (heisenbergScale ℏ • (P x * h * P y - P y * h * P x)) m

/-- Reversing the bond reverses its transported flux. -/
theorem finiteBondTransport_swap
    (ℏ : ℝ) (h m : 𝒜) (P : Site → 𝒜) (x y : Site) :
    finiteBondTransport ℏ h m P y x = -finiteBondTransport ℏ h m P x y := by
  unfold finiteBondTransport
  rw [← neg_sub (P x * h * P y) (P y * h * P x), smul_neg]
  exact ((LinearMap.symmetrizedProduct (K := ℂ) (A := 𝒜)).flip m).map_neg _

/-- The sum of outgoing bond terms is the negative of the current influx
in Go et al. (2020), Appendix F, Eq. (F6), with spin replaced by any observable.
The partition hypothesis is only an algebraic resolution of the identity. -/
theorem sum_finiteBondTransport_eq_neg_influx [Fintype Site]
    (ℏ : ℝ) (h m : 𝒜) (P : Site → 𝒜)
    (hP : ∑ y : Site, P y = 1) (x : Site) :
    (∑ y : Site, finiteBondTransport ℏ h m P x y) =
      -LinearMap.symmetrizedProduct (K := ℂ) (heisenbergDerivation ℏ h (P x)) m := by
  unfold finiteBondTransport
  simp only [LinearMap.symmetrizedProduct_comm (K := ℂ) _ m, ← map_sum, ← Finset.smul_sum,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hP, mul_one, one_mul,
    heisenbergDerivation_apply, LieRing.of_associative_ring_bracket, ← map_neg, ← smul_neg, neg_sub]

/-- Exact finite-site continuity with a source: the algebraic extension of
Go et al. (2020), Appendix F, Eqs. (F1), (F3), (F4) and (F6).
If the site localizer commutes with the internal generator, the symmetric
localization is ordinary multiplication. The source includes hopping-induced
torque, not only onsite symmetry breaking. No geometric embedding, current
uniqueness or orbital conservation is asserted. -/
theorem heisenbergDerivation_localized_add_sum_bondTransport [Fintype Site]
    (ℏ : ℝ) (h m : 𝒜) (P : Site → 𝒜)
    (hP : ∑ y : Site, P y = 1) (x : Site) :
    heisenbergDerivation ℏ h (LinearMap.symmetrizedProduct (K := ℂ) (P x) m) +
      ∑ y : Site, finiteBondTransport ℏ h m P x y =
      LinearMap.symmetrizedProduct (K := ℂ) (P x) (heisenbergDerivation ℏ h m) := by
  rw [heisenbergDerivation_symmetrizedProduct,
    sum_finiteBondTransport_eq_neg_influx ℏ h m P hP x]
  abel

end FiniteSites

section LocalizedTransport

variable {Test OneForm : Type*}
variable [AddCommGroup Test] [Module ℂ Test]
variable [AddCommGroup OneForm] [Module ℂ OneForm]

/-- The symmetrically localized transport functional in Heisenberg normalization. -/
noncomputable def heisenbergTransportFunctional
    (ℏ : ℝ) (h : 𝒜)
    (M : Test →ₗ[ℂ] 𝒜)
    (m : 𝒜) :
    Test →ₗ[ℂ] 𝒜 :=
  _root_.ConservationLaw.localizedQuantityFunctional ((heisenbergDerivation ℏ h).comp M) m

/-- The symmetrically localized source/torque functional in Heisenberg normalization. -/
noncomputable def heisenbergSourceFunctional
    (ℏ : ℝ) (h : 𝒜)
    (M : Test →ₗ[ℂ] 𝒜)
    (m : 𝒜) :
    Test →ₗ[ℂ] 𝒜 :=
  _root_.ConservationLaw.localizedQuantityFunctional M (heisenbergDerivation ℏ h m)

@[simp]
theorem heisenbergTransportFunctional_apply
    (ℏ : ℝ) (h : 𝒜)
    (M : Test →ₗ[ℂ] 𝒜)
    (m : 𝒜) (f : Test) :
    heisenbergTransportFunctional ℏ h M m f =
      _root_.LinearMap.symmetrizedProduct (K := ℂ) (heisenbergDerivation ℏ h (M f)) m :=
  rfl

@[simp]
theorem heisenbergSourceFunctional_apply
    (ℏ : ℝ) (h : 𝒜)
    (M : Test →ₗ[ℂ] 𝒜)
    (m : 𝒜) (f : Test) :
    heisenbergSourceFunctional ℏ h M m f =
      _root_.LinearMap.symmetrizedProduct (K := ℂ) (M f) (heisenbergDerivation ℏ h m) :=
  rfl

/-- Heisenberg evolution of a symmetrically localized quantity gives the intrinsic balance
law as soon as its transport functional depends only on differential test data.  No extension of
that transport to arbitrary one-form-like data is chosen here. -/
noncomputable def heisenbergIntrinsicSymmetricLocalizationBalanceLaw
    (ℏ : ℝ) (h : 𝒜)
    (M : Test →ₗ[ℂ] 𝒜)
    (m : 𝒜)
    (d : Test →ₗ[ℂ] OneForm)
    (htransport : Function.FactorsThrough
      (heisenbergTransportFunctional ℏ h M m) d) :
    _root_.ConservationLaw.FluxBalanceLaw
      (heisenbergDerivation ℏ h)
      (_root_.ConservationLaw.localizedQuantityFunctional M m)
      d where
  transport := heisenbergTransportFunctional ℏ h M m
  transport_depends := htransport
  source := heisenbergSourceFunctional ℏ h M m
  balance := by
    apply LinearMap.ext
    intro f
    exact heisenbergDerivation_symmetrizedProduct ℏ h (M f) m


/-- The coordinate evaluation of a source-free current representation is the
dipole derivative, not an independent definition of the current.
The representation hypothesis is essential for this interpretation. -/
theorem dipoleDerivative_eq_current
    (ℏ : ℝ) (h : 𝒜) (M : Test →ₗ[ℂ] 𝒜) (m : 𝒜)
    (d : Test →ₗ[ℂ] OneForm)
    (R : _root_.ConservationLaw.DifferentialCurrentRepresentation d
      ((heisenbergDerivation ℏ h).comp
        (_root_.ConservationLaw.localizedQuantityFunctional M m))) (f : Test) :
    dipoleDerivative ℏ h (M f) m = R.val (d f) :=
  congrArg (fun L : Test →ₗ[ℂ] 𝒜 => L f) R.property

/-- If transport and source both have differential representations, their sum
represents the full evolution. This is the generic flux-balance construction
specialized to symmetric quantum localization. -/
theorem heisenbergLocalizedEvolution_eq_flux_add_torqueFlux
    (ℏ : ℝ) (h : 𝒜) (M : Test →ₗ[ℂ] 𝒜) (m : 𝒜)
    (d : Test →ₗ[ℂ] OneForm) (J P : OneForm →ₗ[ℂ] 𝒜)
    (hJ : heisenbergTransportFunctional ℏ h M m = J.comp d)
    (hP : heisenbergSourceFunctional ℏ h M m = P.comp d) :
    (heisenbergDerivation ℏ h).comp
        (_root_.ConservationLaw.localizedQuantityFunctional M m) =
      (J + P).comp d := by
  have htransport : Function.FactorsThrough (heisenbergTransportFunctional ℏ h M m) d := by
    rw [hJ]
    exact fun f g hfg => congrArg J hfg
  let B := heisenbergIntrinsicSymmetricLocalizationBalanceLaw ℏ h M m d htransport
  exact (B.totalCurrentRepresentation ⟨J, hJ⟩ ⟨P, hP⟩).property

end LocalizedTransport

end ConservationLaw
end QuantumTheory
