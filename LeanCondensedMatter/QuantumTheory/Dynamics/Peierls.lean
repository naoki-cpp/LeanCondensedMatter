import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.Math.Geometry.SiteCoordinates
import LeanCondensedMatter.Math.Analysis.Calculus.AlgebraicDerivative
import LeanCondensedMatter.Math.Analysis.ConservationLaw.FluxBalanceLaw
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Peierls link Hamiltonians, bond currents, and contact operators

An ordinary one-particle endomorphism admits oriented Peierls link Hamiltonians, currents,
and the first source variation (contact operator). These algebraic operators and their weak
complex derivatives depend neither on fermionic statistics nor on a Fock-space representation.
Bounded and second-quantized realizations are defined downstream.

[Diez et al., Appendix B, Eqs. (B8)–(B9)](https://arxiv.org/pdf/1301.4400v2#page=9)
distinguish site-phase conjugation from assigning a vector-potential line integral to each
oriented bond. The diagonal conjugation below uses exact differences of site phases; it is
not an assertion about arbitrary magnetic flux.
-/

namespace QuantumTheory.PeierlsPhase

/-- The coefficient `i q / ℏ` fixed by the charge and phase convention. -/
noncomputable def peierlsCoupling (ℏ q : ℂ) : ℂ :=
  (Complex.I * q) / ℏ

/-- The phase exp(-c A) for a signed coupling c and link source A.
For physical charge q, c = i q / ℏ; the reverse orientation uses -c. -/
noncomputable def peierlsPhase (c A : ℂ) : ℂ :=
  Complex.exp (-c * A)

@[simp]
theorem peierlsPhase_zero (c : ℂ) : peierlsPhase c 0 = 1 := by
  simp [peierlsPhase]

/-- The scalar derivative applies at every source and to either signed orientation. -/
theorem hasDerivAt_peierlsPhase (c A : ℂ) :
    HasDerivAt (peierlsPhase c) (-c * peierlsPhase c A) A := by
  change HasDerivAt (fun z : ℂ => Complex.exp (-c * z))
    (-c * Complex.exp (-c * A)) A
  simpa only [mul_comm] using (hasDerivAt_const_mul (x := A) (-c)).cexp

end QuantumTheory.PeierlsPhase

namespace LinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumTheory.PeierlsPhase

variable {Site : Type*}

/-- The Peierls-normalized current is bilinear in the one-particle Hamiltonian
and the direction. Exact coordinate differences require neither finitely many
sites nor a choice of particle statistics. -/
noncomputable def oneParticleDirectionalCurrent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (geometry : Site → E) (ℏ q : ℂ) :
    ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) →ₗ[ℝ]
      ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :=
  let ad := (LieAlgebra.ad ℝ ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))).toLinearMap
  (ad.compl₁₂ LinearMap.id (SiteGeometry.directionalPosition geometry)).compr₂
    (((peierlsCoupling ℏ q) •
      (LinearMap.id : ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) →ₗ[ℂ] _)).restrictScalars ℝ)

/-- Mixed Peierls contact, the variation of the measured current along the source.
It is the negative mixed source derivative of the one-particle hopping, independent
of the choice of one-particle basis or Fock realization. -/
noncomputable def oneParticleMixedDirectionalContact {E : Type*} [AddCommGroup E] [Module ℝ E]
    (geometry : Site → E) (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :=
  let J := oneParticleDirectionalCurrent geometry ℏ q
  (J.compl₁₂ (-(J K)) LinearMap.id).flip

/-- The two oriented hopping terms on a link with opposite Peierls phases.

This is the link contribution, not the full hopping Hamiltonian. Link variables remain separate
from a uniform vector potential. Geometric link coordinates and their finite-lattice aggregation
are owned by `Lattice.GeometricCurrent`; response and conductivity
specializations remain downstream in `Fermionic.Transport`. -/
noncomputable def peierlsBondHamiltonian (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  peierlsPhase (peierlsCoupling ℏ q) A •
      (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y) +
    peierlsPhase (-peierlsCoupling ℏ q) A •
      (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)

@[simp]
theorem peierlsBondHamiltonian_zero (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) :
    K.peierlsBondHamiltonian ℏ q x y 0 =
      K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y +
        K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x := by
  simp [peierlsBondHamiltonian]

/-- An exact-difference Peierls source is diagonal conjugation of the
one-particle hopping operator. The diagonal phases are mutually inverse.
The arbitrary test f need not be a geometric coordinate or real-valued. -/
noncomputable def peierlsDiagonalHamiltonian
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q A : ℂ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  Finsupp.diagonalOperator (fun x => peierlsPhase (-peierlsCoupling ℏ q) (f x * A)) *
    (K * Finsupp.diagonalOperator (fun x => peierlsPhase (peierlsCoupling ℏ q) (f x * A)))

/-- The matrix entries of the exact-difference Peierls conjugation. -/
theorem peierlsDiagonalHamiltonian_entry
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q A : ℂ)
    (x y : Site) :
    K.peierlsDiagonalHamiltonian f ℏ q A (Finsupp.single y 1) x =
      peierlsPhase (peierlsCoupling ℏ q) ((f y - f x) * A) * K (Finsupp.single y 1) x := by
  unfold peierlsDiagonalHamiltonian
  rw [Finsupp.diagonalOperator_mul_mul_diagonalOperator_single_apply]
  unfold peierlsPhase
  rw [← Complex.exp_add]
  congr 2
  ring

@[simp]
theorem peierlsDiagonalHamiltonian_zero
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q : ℂ) :
    K.peierlsDiagonalHamiltonian f ℏ q 0 = K := by
  unfold peierlsDiagonalHamiltonian
  simp only [mul_zero, peierlsPhase_zero]
  change Finsupp.diagonalOperator (1 : Site → ℂ) *
    (K * Finsupp.diagonalOperator (1 : Site → ℂ)) = K
  simp only [map_one, one_mul, mul_one]

/-- The infinitesimal generator of exact-difference Peierls conjugation
is the negative current commutator. Only finite coordinates are needed
for algebraic differentiation against every linear functional. -/
theorem hasAlgebraicDerivAt_peierlsDiagonalHamiltonian_zero [Finite Site]
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q : ℂ) :
    HasAlgebraicDerivAt (K.peierlsDiagonalHamiltonian f ℏ q)
      ((-peierlsCoupling ℏ q) • ⁅K, Finsupp.diagonalOperator f⁆) 0 := by
  apply Finsupp.hasAlgebraicDerivAt_of_matrixEntries
  intro x y
  let c := -peierlsCoupling ℏ q * (f y - f x)
  have h : HasDerivAt (fun z : ℂ => Complex.exp (c * z)) c 0 := by
    simpa using (hasDerivAt_const_mul (x := (0 : ℂ)) c).cexp
  simpa only [c, peierlsDiagonalHamiltonian_entry, peierlsPhase,
    LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.lie_diagonalOperator_single_apply, mul_assoc] using
    h.mul_const (K (Finsupp.single y 1) x)

private theorem peierlsPhase_swap_difference (c a b A : ℂ) :
    peierlsPhase c ((a - b) * A) = peierlsPhase (-c) ((b - a) * A) := by
  unfold peierlsPhase
  congr 1
  ring

/-- On finite sites the exact-difference conjugation reproduces the oriented
Peierls link sum, including diagonal entries. Independent link sources are
not assumed to admit such a scalar potential. -/
theorem peierlsDiagonalHamiltonian_eq_bondSum [Fintype Site]
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q A : ℂ) :
    K.peierlsDiagonalHamiltonian f ℏ q A =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        K.peierlsBondHamiltonian ℏ q x y ((f y - f x) * A) := by
  let H := K.peierlsDiagonalHamiltonian f ℏ q A
  have hentry (x y : Site) : H (Finsupp.single y 1) x =
      peierlsPhase (peierlsCoupling ℏ q) ((f y - f x) * A) * K.amplitude x y :=
    K.peierlsDiagonalHamiltonian_entry f ℏ q A x y
  have hs (x y : Site) : peierlsPhase (peierlsCoupling ℏ q) ((f x - f y) * A) =
      peierlsPhase (-peierlsCoupling ℏ q) ((f y - f x) * A) :=
    peierlsPhase_swap_difference _ _ _ _
  change H = _
  calc
    H = (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (H (Finsupp.single y 1) x • Finsupp.matrixUnit x y +
          H (Finsupp.single x 1) y • Finsupp.matrixUnit y x) :=
      Finsupp.eq_half_sum_matrixUnit_add_swap H
    _ = _ := by
      refine congrArg (fun T : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) => (2 : ℂ)⁻¹ • T) ?_
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      simp only [hentry x y, hentry y x, hs x y, peierlsBondHamiltonian, smul_smul]


/-- The one-particle continuity-derived current on an oriented bond. -/
noncomputable def oneParticleBondCurrent (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  QuantumTheory.ConservationLaw.bondTransport (Complex.I / ℏ) K
    (q • (1 : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))) (fun i => Finsupp.matrixUnit i i) x y

/-- Coordinate expression of the general projected charge flux. -/
theorem oneParticleBondCurrent_eq_smul_bondOperator
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) (x y : Site) :
    K.oneParticleBondCurrent ℏ q x y = peierlsCoupling ℏ q • K.bondOperator x y := by
  unfold oneParticleBondCurrent QuantumTheory.ConservationLaw.bondTransport
  rw [map_smul, LinearMap.symmetrizedProduct_one_right, smul_smul,
    ← K.bondOperator_eq_projected x y]
  rw [show q * (Complex.I / ℏ) = peierlsCoupling ℏ q by
    unfold peierlsCoupling
    ring]

/-- Local charge continuity transported through any complex-linear Lie realization.
The incident set is finite even if the index type is infinite. No coordinate geometry,
bounded realization or particle statistics is required of the target. -/
theorem map_chargeContinuity {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (D : ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) →ₗ⁅ℂ⁆ B)
    (ℏ q : ℂ) (x : Site) (incident : Finset Site)
    (hincident : ∀ y ∉ incident, K.amplitude x y = 0 ∧ K.amplitude y x = 0) :
    (Complex.I / ℏ) • ⁅D K, q • D (Finsupp.matrixUnit x x)⁆ +
      ∑ y ∈ incident, D (K.oneParticleBondCurrent ℏ q x y) = 0 := by
  simp only [oneParticleBondCurrent_eq_smul_bondOperator, map_smul]
  rw [lie_smul, ← LieHom.map_lie D, K.lie_matrixUnit_self x incident hincident, map_neg, map_sum]
  simp only [smul_neg, smul_smul, Finset.smul_sum]
  rw [show (Complex.I / ℏ) * q = peierlsCoupling ℏ q by
    unfold peierlsCoupling
    ring, neg_add_cancel]

/-- The coordinate commutator with the Peierls normalization is the weighted
bond current on arbitrary scalar tests, before any Fock realization. -/
theorem oneParticleTestCurrent_eq_bondSum [Fintype Site]
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q : ℂ) :
    peierlsCoupling ℏ q • ⁅K, Finsupp.diagonalOperator f⁆ =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (f y - f x) • K.oneParticleBondCurrent ℏ q x y := by
  rw [Finsupp.lie_diagonalOperator_eq_bondSum,
    smul_comm (peierlsCoupling ℏ q) ((2 : ℂ)⁻¹)]
  congr 1
  simp only [oneParticleBondCurrent_eq_smul_bondOperator, bondOperator, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  exact smul_comm _ _ _

/-- The charge flux on exact finite-site differences is the full Heisenberg
evolution of the charge localizer. The tests are arbitrary complex-valued functions;
no spatial embedding, position coordinate, or statistics is needed. -/
noncomputable def oneParticleChargeFluxBalance [Fintype Site]
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) :
    ConservationLaw.FluxBalanceLaw
      ((Complex.I / ℏ) • (LieAlgebra.ad ℂ _ K))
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
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ConservationLaw.pairFlux_apply]
    change (Complex.I / ℏ) • ⁅K, q • Finsupp.diagonalOperator f⁆ = _
    rw [lie_smul, smul_smul, show (Complex.I / ℏ) * q = peierlsCoupling ℏ q by
      unfold peierlsCoupling
      ring]
    exact K.oneParticleTestCurrent_eq_bondSum f ℏ q

/-- Peierls-dependent one-particle current on an oriented bond, defined as the explicit negative
link-Hamiltonian derivative. -/
noncomputable def peierlsBondCurrentOperator (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  (peierlsCoupling ℏ q * peierlsPhase (peierlsCoupling ℏ q) A) •
      (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y) +
    ((-peierlsCoupling ℏ q) * peierlsPhase (-peierlsCoupling ℏ q) A) •
      (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)

/-- At every link source the Peierls current is the negative algebraic
derivative of the link Hamiltonian. -/
theorem hasAlgebraicDerivAt_peierlsBondHamiltonian
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) (x y : Site) (A : ℂ) :
    HasAlgebraicDerivAt (K.peierlsBondHamiltonian ℏ q x y)
      (-K.peierlsBondCurrentOperator ℏ q x y A) A := by
  have hf := hasAlgebraicDerivAt_smul_const
    (hasDerivAt_peierlsPhase (peierlsCoupling ℏ q) A)
    (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y)
  have hr := hasAlgebraicDerivAt_smul_const
    (hasDerivAt_peierlsPhase (-peierlsCoupling ℏ q) A)
    (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)
  unfold peierlsBondHamiltonian peierlsBondCurrentOperator
  convert hf.add hr using 1
  module

/-- Computing the bond current of the conjugated hopping gives precisely
the original source-dependent link current on exact differences. -/
theorem peierlsDiagonalHamiltonian_bondCurrent
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (f : Site → ℂ) (ℏ q A : ℂ)
    (x y : Site) :
    (K.peierlsDiagonalHamiltonian f ℏ q A).oneParticleBondCurrent ℏ q x y =
      K.peierlsBondCurrentOperator ℏ q x y ((f y - f x) * A) := by
  rw [oneParticleBondCurrent_eq_smul_bondOperator]
  unfold bondOperator peierlsBondCurrentOperator amplitude
  rw [peierlsDiagonalHamiltonian_entry, peierlsDiagonalHamiltonian_entry,
    peierlsPhase_swap_difference (peierlsCoupling ℏ q) (f x) (f y) A]
  module

/-- The zero-source contact equals minus the square of the coupling times
the zero-source link Hamiltonian: J'(0) = -H''(0). -/
noncomputable def oneParticleBondContact (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) :
    (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ) :=
  (-(peierlsCoupling ℏ q) ^ 2) • K.peierlsBondHamiltonian ℏ q x y 0

/-- At zero gauge field, the Peierls current family is the continuity-derived current. -/
@[simp]
theorem peierlsBondCurrentOperator_zero (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))
    (ℏ q : ℂ) (x y : Site) :
    K.peierlsBondCurrentOperator ℏ q x y 0 =
      K.oneParticleBondCurrent ℏ q x y := by
  rw [oneParticleBondCurrent_eq_smul_bondOperator]
  unfold peierlsBondCurrentOperator bondOperator
  simp [sub_eq_add_neg]

/-- The source derivative of the Peierls current is the one-particle contact operator. -/
theorem hasAlgebraicDerivAt_peierlsBondCurrentOperator_zero
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (ℏ q : ℂ) (x y : Site) :
    HasAlgebraicDerivAt (K.peierlsBondCurrentOperator ℏ q x y)
      (K.oneParticleBondContact ℏ q x y) 0 := by
  have hforward := hasAlgebraicDerivAt_smul_const
    ((hasDerivAt_peierlsPhase (peierlsCoupling ℏ q) 0).const_mul
      (peierlsCoupling ℏ q))
    (K.amplitude x y • Finsupp.matrixUnit (R := ℂ) x y)
  have hreverse := hasAlgebraicDerivAt_smul_const
    ((hasDerivAt_peierlsPhase (-peierlsCoupling ℏ q) 0).const_mul
      (-peierlsCoupling ℏ q))
    (K.amplitude y x • Finsupp.matrixUnit (R := ℂ) y x)
  unfold peierlsBondCurrentOperator oneParticleBondContact
  rw [peierlsBondHamiltonian_zero]
  convert hforward.add hreverse using 1
  simp only [peierlsPhase_zero, mul_one]
  module


/-- The mixed Peierls contact is the bond contact evaluated on products of
arbitrary test differences. Spatial position tests are only a special case. -/
theorem oneParticleMixedTestContact_eq_bondSum [Fintype Site]
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (measured source : Site → ℂ) (ℏ q : ℂ) :
    (-(peierlsCoupling ℏ q) ^ 2) •
        ⁅⁅K, Finsupp.diagonalOperator source⁆,
          Finsupp.diagonalOperator measured⁆ =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        ((measured y - measured x) * (source y - source x)) •
          K.oneParticleBondContact ℏ q x y := by
  rw [Finsupp.eq_half_sum_matrixUnit_add_swap
    ⁅⁅K, Finsupp.diagonalOperator source⁆, Finsupp.diagonalOperator measured⁆]
  simp only [Finsupp.lie_diagonalOperator_single_apply,
    oneParticleBondContact, peierlsBondHamiltonian_zero]
  rw [smul_comm (-(peierlsCoupling ℏ q) ^ 2) ((2 : ℂ)⁻¹)]
  congr 1
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  module

end LinearMap
