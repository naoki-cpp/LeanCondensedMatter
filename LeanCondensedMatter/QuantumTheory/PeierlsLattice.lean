import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Analysis.Calculus.AlgebraicDerivative
import LeanCondensedMatter.Math.Analysis.ConservationLaw.FluxBalanceLaw
import LeanCondensedMatter.Math.Geometry.Lattice.Discrete
import LeanCondensedMatter.QuantumTheory.PeierlsPhase
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Peierls link Hamiltonians, bond currents, and contact operators

The locally finite one-particle lattice admits oriented Peierls link Hamiltonians, currents,
and the first source variation (contact operator). These algebraic operators and their weak
complex derivatives depend neither on fermionic statistics nor on a Fock-space representation.
Bounded and second-quantized realizations are defined downstream.
-/

namespace LocallyFiniteOperator

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumTheory.PeierlsPhase

variable {Site : Type*} [DecidableEq Site]

/-- The two oriented hopping terms on a link with opposite Peierls phases.

This is the link contribution, not the full hopping Hamiltonian. Link variables remain separate
from a uniform vector potential. Geometric link coordinates and their finite-lattice aggregation
are owned by `Lattice.GeometricCurrent`; response and conductivity
specializations remain downstream in `Fermionic.Transport`. -/
noncomputable def peierlsBondHamiltonian (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  peierlsForwardPhase ℏ q A •
      (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y) +
    peierlsReversePhase ℏ q A •
      (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)

@[simp]
theorem peierlsBondHamiltonian_zero (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) :
    K.peierlsBondHamiltonian ℏ q x y 0 =
      K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y +
        K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x := by
  simp [peierlsBondHamiltonian]

/-- The one-particle continuity-derived current on an oriented bond. -/
noncomputable def oneParticleBondCurrent (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  peierlsCoupling ℏ q • K.bondOperator x y

/-- Local charge continuity transported through any complex-linear Lie realization.
The incident set is finite even if the index type is infinite. No coordinate geometry,
bounded realization or particle statistics is required of the target. -/
theorem map_chargeContinuity {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (K : LocallyFiniteOperator ℂ Site)
    (D : ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) →ₗ⁅ℂ⁆ B)
    (ℏ q : ℂ) (x : Site) :
    (Complex.I / ℏ) • ⁅D K.operator, q • D (Finsupp.matrixUnit x x)⁆ +
      ∑ y ∈ K.incident x, peierlsCoupling ℏ q • D (K.bondOperator x y) = 0 := by
  rw [lie_smul, ← LieHom.map_lie D, K.lie_matrixUnit_self, map_neg, map_sum]
  simp only [smul_neg, smul_smul, Finset.smul_sum]
  rw [show (Complex.I / ℏ) * q = peierlsCoupling ℏ q by
    unfold peierlsCoupling
    ring, neg_add_cancel]

/-- The charge flux on exact finite-site differences is the full Heisenberg
evolution of the charge localizer. The tests are arbitrary complex-valued functions;
no spatial embedding, position coordinate, or statistics is needed. -/
noncomputable def oneParticleChargeFluxBalance [Fintype Site]
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) :
    ConservationLaw.FluxBalanceLaw
      ((Complex.I / ℏ) • (LieAlgebra.ad ℂ _ K.operator))
      (q • (Finsupp.diagonalOperator (R := ℂ) (Config := Site)).toLinearMap)
      (ConservationLaw.pairDifference (R := ℂ) (I := Site)) where
  transport := (ConservationLaw.pairFlux (K.oneParticleBondCurrent ℏ q)).comp
    ConservationLaw.pairDifference
  transport_depends := fun _ _ h => congrArg
    (ConservationLaw.pairFlux (K.oneParticleBondCurrent ℏ q)) h
  source := 0
  balance := by
    rw [add_zero]
    apply LinearMap.ext
    intro f
    change (Complex.I / ℏ) • ⁅K.operator, q • Finsupp.diagonalOperator f⁆ =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (f y - f x) • K.oneParticleBondCurrent ℏ q x y
    rw [lie_smul, smul_smul, show (Complex.I / ℏ) * q = peierlsCoupling ℏ q by
      unfold peierlsCoupling
      ring, K.lie_diagonalOperator_eq_bondSum]
    rw [smul_comm (peierlsCoupling ℏ q) ((2 : ℂ)⁻¹)]
    congr 1
    simp only [oneParticleBondCurrent, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    exact smul_comm _ _ _

/-- The Peierls link Hamiltonian has derivative equal to minus the one-particle bond current. -/
theorem hasAlgebraicDerivAt_peierlsBondHamiltonian_zero
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    HasAlgebraicDerivAt (K.peierlsBondHamiltonian ℏ q x y)
      (-K.oneParticleBondCurrent ℏ q x y) 0 := by
  have hforward := hasAlgebraicDerivAt_smul_const
    (hasDerivAt_peierlsForwardPhase_zero ℏ q)
    (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y)
  have hreverse := hasAlgebraicDerivAt_smul_const
    (hasDerivAt_peierlsReversePhase_zero ℏ q)
    (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)
  have hsum := hforward.add hreverse
  unfold peierlsBondHamiltonian oneParticleBondCurrent bondOperator
  convert hsum using 1
  rw [smul_sub, neg_sub]
  simp only [neg_smul]
  abel

/-- Peierls-dependent one-particle current on an oriented bond, defined as the explicit negative
link-Hamiltonian derivative. -/
noncomputable def peierlsBondCurrentOperator (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  (peierlsCoupling ℏ q * peierlsForwardPhase ℏ q A) •
      (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y) +
    ((-peierlsCoupling ℏ q) * peierlsReversePhase ℏ q A) •
      (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)

/-- The first source derivative of the Peierls current. Both hopping orientations carry the
coefficient `-(i q / ℏ)²`; it is kept in factorized form to match the derivative construction. -/
noncomputable def oneParticleBondContact (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  (peierlsCoupling ℏ q * (-peierlsCoupling ℏ q)) •
      (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y) +
    ((-peierlsCoupling ℏ q) * peierlsCoupling ℏ q) •
      (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)

/-- The bond contact is the zero-source Peierls bond Hamiltonian multiplied by
`-(i q / ℏ)²`. This is the bond-level diamagnetic identity behind the contact term. -/
theorem oneParticleBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    K.oneParticleBondContact ℏ q x y =
      (-((peierlsCoupling ℏ q) ^ 2)) •
        K.peierlsBondHamiltonian ℏ q x y 0 := by
  rw [K.peierlsBondHamiltonian_zero]
  unfold oneParticleBondContact
  module

/-- At zero gauge field, the Peierls current family is the continuity-derived current. -/
@[simp]
theorem peierlsBondCurrentOperator_zero (K : LocallyFiniteOperator ℂ Site)
    (ℏ q : ℂ) (x y : Site) :
    K.peierlsBondCurrentOperator ℏ q x y 0 =
      K.oneParticleBondCurrent ℏ q x y := by
  unfold peierlsBondCurrentOperator oneParticleBondCurrent bondOperator
  simp [sub_eq_add_neg]

/-- The source derivative of the Peierls current is the one-particle contact operator. -/
theorem hasAlgebraicDerivAt_peierlsBondCurrentOperator_zero
    (K : LocallyFiniteOperator ℂ Site) (ℏ q : ℂ) (x y : Site) :
    HasAlgebraicDerivAt (K.peierlsBondCurrentOperator ℏ q x y)
      (K.oneParticleBondContact ℏ q x y) 0 := by
  have hforward := hasAlgebraicDerivAt_smul_const
    ((hasDerivAt_peierlsForwardPhase_zero ℏ q).const_mul
      (peierlsCoupling ℏ q))
    (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y)
  have hreverse := hasAlgebraicDerivAt_smul_const
    ((hasDerivAt_peierlsReversePhase_zero ℏ q).const_mul
      (-peierlsCoupling ℏ q))
    (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)
  unfold peierlsBondCurrentOperator oneParticleBondContact
  exact hforward.add hreverse


/-- The mixed one-particle Peierls contact is the displacement-weighted bond sum.
This identity is independent of the statistics and the many-body representation. -/
theorem oneParticleMixedDirectionalContact_eq_bondSum
    {E : Type*} [AddCommGroup E] [Module ℝ E] [Fintype Site]
    (K : LocallyFiniteOperator ℂ Site) (geometry : LatticeGeometry Site E)
    (measured source : E →ₗ[ℝ] ℝ) (ℏ q : ℂ) :
    (-(peierlsCoupling ℏ q) ^ 2) •
        ⁅⁅K.operator, geometry.directionalPosition source⁆,
          geometry.directionalPosition measured⁆ =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        ((geometry.bondCoordinate measured x y : ℂ) *
          (geometry.bondCoordinate source x y : ℂ)) • K.oneParticleBondContact ℏ q x y := by
  let X := geometry.directionalPosition measured
  let Y := geometry.directionalPosition source
  let w (x y : Site) := (geometry.bondCoordinate measured x y : ℂ)
  let u (x y : Site) := (geometry.bondCoordinate source x y : ℂ)
  let c := peierlsCoupling ℏ q
  let A (x y : Site) : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
    (w x y * u x y) • (K.amplitude x y • Finsupp.matrixUnit x y)
  have hentry (x y : Site) :
      ⁅⁅K.operator, Y⁆, X⁆ (Finsupp.single y 1) x =
        w x y * (u x y * K.amplitude x y) := by
    change ⁅⁅K.operator, geometry.directionalPosition source⁆,
      geometry.directionalPosition measured⁆ (latticeKet y) x = _
    rw [geometry.lie_directionalPosition_latticeKet,
      geometry.lie_directionalPosition_latticeKet]
    simp only [latticeKet, operator_single, one_smul, w, u]
  have hcomm : ⁅⁅K.operator, Y⁆, X⁆ = ∑ x : Site, ∑ y : Site, A x y := by
    rw [Finsupp.eq_sum_matrixUnit (⁅⁅K.operator, Y⁆, X⁆)]
    simp only [hentry, A, smul_smul, mul_assoc]
  have hpair (x y : Site) :
      (w x y * u x y) • K.oneParticleBondContact ℏ q x y =
        (-c ^ 2) • (A x y + A y x) := by
    have hw : w y x = -w x y := by
      simp [w, LatticeGeometry.bondCoordinate, LatticeGeometry.bondDisplacement,
        map_sub, Complex.ofReal_sub, neg_sub]
    have hu : u y x = -u x y := by
      simp [u, LatticeGeometry.bondCoordinate, LatticeGeometry.bondDisplacement,
        map_sub, Complex.ofReal_sub, neg_sub]
    rw [K.oneParticleBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero,
      K.peierlsBondHamiltonian_zero]
    simp only [A, hw, hu, neg_mul_neg]
    change (w x y * u x y) • ((-c ^ 2) •
      (K.amplitude x y • Finsupp.matrixUnit x y +
        K.amplitude y x • Finsupp.matrixUnit y x)) =
      (-c ^ 2) • ((w x y * u x y) •
        (K.amplitude x y • Finsupp.matrixUnit x y) +
        (w x y * u x y) • (K.amplitude y x • Finsupp.matrixUnit y x))
    module
  change (-c ^ 2) • ⁅⁅K.operator, Y⁆, X⁆ =
    (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
      (w x y * u x y) • K.oneParticleBondContact ℏ q x y
  rw [hcomm]
  simp only [hpair, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [show (∑ x : Site, ∑ y : Site, A y x) =
    ∑ x : Site, ∑ y : Site, A x y from Finset.sum_comm]
  module

end LocallyFiniteOperator
