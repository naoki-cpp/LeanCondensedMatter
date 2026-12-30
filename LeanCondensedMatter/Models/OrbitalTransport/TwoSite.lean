import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import LeanCondensedMatter.Math.OperatorAlgebra.Conjugation.Euclidean
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.QuantumTheory.LinearResponse.Response.Symmetry
import LeanCondensedMatter.QuantumTheory.LinearResponse.TimeReversal
import LeanCondensedMatter.Transport.OnsagerCasimir
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact two-site, two-orbital continuity

Consider two spatial sites, each carrying the real orbitals `p_x`, `p_y`.
The basis order is `(0,x), (0,y), (1,x), (1,y)`. In units `ℏ = 1`:

* `H_cf = Δ σ_z` independently on both sites,
* `H_hop = -t` between equal orbitals on different sites,
* the internal orbital polarization is `L_z = σ_y` on either site, the
  generator of the full-angle rotation of the two real orbital basis functions.

The bond flux is derived from the hopping commutator, not postulated as an
independent observable. We apply the projector balance of Go et al.,
Phys. Rev. Research **2**, 033401 (2020), Appendix F, Eqs. (F1)–(F6),
https://doi.org/10.1103/PhysRevResearch.2.033401, to orbital rather than
spin polarization. Outgoing flux is the negative of their influx.
Both local Heisenberg equations contain an onsite
orbital torque. The two bond fluxes cancel because the hopping preserves the
total internal angular momentum.

This is a finite one-particle model, not a derivation of continuum
`r × p`, Wannier orbital angular momentum, or a unique bulk current density.
-/

namespace QuantumTheory.Models.OrbitalTransport.TwoSite

open scoped Matrix
open QuantumTheory.ConservationLaw

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A complex-linear observable in the four-state two-site/two-orbital basis. -/
abbrev OrbitalMatrix := Matrix (Fin 4) (Fin 4) ℂ

private abbrev siteOrbitalBasis : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv

/-- Onsite splitting between the two orbitals at each spatial site. -/
noncomputable def crystalField (Δ : ℝ) : OrbitalMatrix :=
  !![(Δ : ℂ), 0, 0, 0;
     0, -(Δ : ℂ), 0, 0;
     0, 0, (Δ : ℂ), 0;
     0, 0, 0, -(Δ : ℂ)]

/-- Orbital-preserving intersite hopping. -/
noncomputable def hopping (t : ℝ) : OrbitalMatrix :=
  !![0, 0, -(t : ℂ), 0;
     0, 0, 0, -(t : ℂ);
     -(t : ℂ), 0, 0, 0;
     0, -(t : ℂ), 0, 0]

/-- Hamiltonian with onsite crystal field and orbital-preserving hopping. -/
noncomputable def hamiltonian (Δ t : ℝ) : OrbitalMatrix :=
  crystalField Δ + hopping t

/-- Explicit two-site Hamiltonian is Hermitian for real hopping and splitting. -/
theorem hamiltonian_isHermitian (Δ hoppingStrength : ℝ) :
    (hamiltonian Δ hoppingStrength).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [hamiltonian, crystalField, hopping]

/-- Site-local angular momentum is the site projector tensor the shared
full-angle planar orbital observable, in the existing four-state basis. -/
noncomputable def localOrbitalMoment (site : Fin 2) : OrbitalMatrix :=
  Matrix.reindex siteOrbitalBasis siteOrbitalBasis
    (Matrix.kronecker
      (fun i j : Fin 2 => if i = site ∧ j = site then (1 : ℂ) else 0)
      QuantumTheory.planarOrbitalMatrix)

private theorem localOrbitalMoment_apply (site : Fin 2) (i j : Fin 4) :
    localOrbitalMoment site i j =
      if (siteOrbitalBasis.symm i).1 = site ∧ (siteOrbitalBasis.symm j).1 = site then
        QuantumTheory.planarOrbitalMatrix (siteOrbitalBasis.symm i).2 (siteOrbitalBasis.symm j).2
      else 0 := by
  change (if (siteOrbitalBasis.symm i).1 = site ∧
      (siteOrbitalBasis.symm j).1 = site then (1 : ℂ) else 0) *
    QuantumTheory.planarOrbitalMatrix (siteOrbitalBasis.symm i).2 (siteOrbitalBasis.symm j).2 = _
  split <;> simp

/-- Rotate the selected site by the common full-angle spatial rotation, acting
as the identity on the other site. -/
noncomputable def localOrbitalRotation (site : Fin 2) (θ : ℝ) : OrbitalMatrix :=
  fun i j =>
    if (siteOrbitalBasis.symm i).1 = site ∧ (siteOrbitalBasis.symm j).1 = site then
      Matrix.cartesianRotation 2 θ (siteOrbitalBasis.symm i).2.castSucc
        (siteOrbitalBasis.symm j).2.castSucc
    else (1 : OrbitalMatrix) i j

/-- The generator of the local orbital rotation is the site-local moment.
The derivative of the inactive block vanishes, and the active block is
identified by the shared Cartesian rotation theorem. -/
theorem localOrbitalRotation_generator (site : Fin 2) :
    (fun i j => (Complex.I * ((1 : ℝ) : ℂ)) • deriv (fun θ => localOrbitalRotation site θ i j) 0)
      = localOrbitalMoment site := by
  have hd (i j : Fin 4) : DifferentiableAt ℝ (fun θ => localOrbitalRotation site θ i j) 0 := by
    by_cases h : (siteOrbitalBasis.symm i).1 = site ∧ (siteOrbitalBasis.symm j).1 = site
    · simp only [localOrbitalRotation, ite_eq_left h, Matrix.cartesianRotation,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      fun_prop
    · simp only [localOrbitalRotation, ite_eq_right h]
      exact differentiableAt_const _
  ext i j
  rw [localOrbitalMoment_apply]
  by_cases h : (siteOrbitalBasis.symm i).1 = site ∧ (siteOrbitalBasis.symm j).1 = site
  · simp only [localOrbitalRotation, ite_eq_left h]
    rw [← QuantumTheory.cartesianAngularMomentum_eq_rotationGenerator]
    rfl
  · simp [localOrbitalRotation, h]

/-- Charge within the left two-orbital site, with q=1. -/
def chargeProjectorZero : OrbitalMatrix :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- The two site localizers act as the identity on the internal orbitals of the
selected site and as zero on the other site. -/
def siteProjector : Fin 2 → OrbitalMatrix :=
  ![chargeProjectorZero, 1 - chargeProjectorZero]

/-- Onsite crystal-field torque at the chosen site. -/
noncomputable def localTorque (Δ : ℝ) (site : Fin 2) : OrbitalMatrix :=
  heisenbergDerivation 1 (crystalField Δ) (localOrbitalMoment site)

/-- Orbital flux leaving the selected site through its only bond. -/
noncomputable def outgoingBondFlux (t : ℝ) (site : Fin 2) : OrbitalMatrix :=
  -heisenbergDerivation 1 (hopping t) (localOrbitalMoment site)

/-- Unit-charge flux from site zero to one, from the same hopping Hamiltonian. -/
noncomputable def chargeBondSource (t : ℝ) : OrbitalMatrix :=
  -heisenbergDerivation 1 (hopping t) chargeProjectorZero

/-- Explicit coordinates for evaluating the finite model, derived from the
site projector and shared orbital generator rather than defining new operators. -/
private theorem localOrbitalMoment_entries (site : Fin 2) :
    localOrbitalMoment site =
      if site = 0 then
        !![0, -Complex.I, 0, 0;
           Complex.I, 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, 0]
      else
        !![0, 0, 0, 0;
           0, 0, 0, 0;
           0, 0, 0, -Complex.I;
           0, 0, Complex.I, 0] := by
  fin_cases site <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [localOrbitalMoment_apply,
      show siteOrbitalBasis.symm 0 = (0, 0) by decide,
      show siteOrbitalBasis.symm 1 = (0, 1) by decide,
      show siteOrbitalBasis.symm 2 = (1, 0) by decide,
      show siteOrbitalBasis.symm 3 = (1, 1) by decide,
      QuantumTheory.planarOrbitalMatrix_eq_pauliY,
      InternalSpace.pauliY]

/-- The hopping preserves the total internal orbital angular momentum. -/
theorem hopping_commutes_totalOrbital (t : ℝ) :
    hopping t * (localOrbitalMoment 0 + localOrbitalMoment 1) =
      (localOrbitalMoment 0 + localOrbitalMoment 1) * hopping t := by
  simp only [localOrbitalMoment_entries, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hopping, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-- Hopping conservation makes the two outgoing orbital fluxes opposite. -/
theorem outgoingBondFlux_reverse (t : ℝ) :
    outgoingBondFlux t 1 = -outgoingBondFlux t 0 := by
  apply eq_neg_of_add_eq_zero_right
  unfold outgoingBondFlux
  rw [← neg_add, ← map_add, heisenbergDerivation_apply,
    LieRing.of_associative_ring_bracket, hopping_commutes_totalOrbital,
    sub_self, smul_zero, neg_zero]

/-- Local orbital balance for either site: derivative + outgoing flux = torque. -/
theorem orbital_continuity (Δ t : ℝ) (site : Fin 2) :
    heisenbergDerivation 1 (hamiltonian Δ t) (localOrbitalMoment site) +
      outgoingBondFlux t site = localTorque Δ site := by
  unfold hamiltonian outgoingBondFlux localTorque
  simp only [heisenbergDerivation_apply, add_lie, smul_add, add_neg_cancel_right]

/-- Explicit crystal-field torque on site zero, with no spin-orbit coupling. -/
theorem localTorque_zero_eq (Δ : ℝ) :
    localTorque Δ 0 =
      !![0, 2 * (Δ : ℂ), 0, 0;
         2 * (Δ : ℂ), 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  simp only [localTorque, heisenbergDerivation_apply, heisenbergScale,
    LieRing.of_associative_ring_bracket, Complex.ofReal_one, div_one, localOrbitalMoment_entries]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [crystalField] <;> ring_nf <;> simp

/-- In particular the site-zero torque is nonzero for nonzero splitting. -/
theorem localTorque_zero_ne_zero (Δ : ℝ) (hΔ : Δ ≠ 0) :
    localTorque Δ 0 ≠ 0 := by
  intro h
  rw [localTorque_zero_eq] at h
  have h01 := congrArg (fun M : OrbitalMatrix => M 0 1) h
  simp [hΔ] at h01

/-- Total orbital angular momentum changes only through the crystal-field
torques; the bond flux cancels between the two sites. -/
theorem totalOrbitalEvolution (Δ t : ℝ) :
    heisenbergDerivation 1 (hamiltonian Δ t) (localOrbitalMoment 0 + localOrbitalMoment 1) =
      localTorque Δ 0 + localTorque Δ 1 := by
  rw [map_add, ← orbital_continuity Δ t 0, ← orbital_continuity Δ t 1,
    outgoingBondFlux_reverse, add_add_add_comm, add_neg_cancel, add_zero]

section Reciprocity

open QuantumTheory.LinearResponse QuantumTheory.Transport
open ContinuousLinearMap
open scoped BigOperators

/-- Projecting the total moment on either side retains the moment at site zero. -/
private theorem chargeProjectorZero_totalOrbital :
    chargeProjectorZero * (localOrbitalMoment 0 + localOrbitalMoment 1) = localOrbitalMoment 0 ∧
    (localOrbitalMoment 0 + localOrbitalMoment 1) * chargeProjectorZero = localOrbitalMoment 0 := by
  simp only [localOrbitalMoment_entries, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [chargeProjectorZero, Matrix.mul_apply, Fin.sum_univ_four]

/-- The internal orbital moment is local: both site projections commute with it.
This is an internal-orbital statement, not a commutation rule for continuum angular momentum. -/
theorem siteProjector_commute_totalOrbital (site : Fin 2) :
    Commute (siteProjector site) (localOrbitalMoment 0 + localOrbitalMoment 1) := by
  have h : Commute chargeProjectorZero (localOrbitalMoment 0 + localOrbitalMoment 1) :=
    chargeProjectorZero_totalOrbital.1.trans chargeProjectorZero_totalOrbital.2.symm
  fin_cases site
  · exact h
  · exact (Commute.one_left _).sub_left h

/-- Choose the coordinate one at site zero and zero at site one (unit
separation). The orbital displacement is exactly the local orbital moment
at site zero, not a product of two many-body operators. -/
theorem orbitalDisplacement_eq :
    LinearMap.symmetrizedProduct (K := ℂ) chargeProjectorZero ((localOrbitalMoment 0) + (localOrbitalMoment 1)) =
      (localOrbitalMoment 0) := by
  exact (LinearMap.symmetrizedProduct_eq_mul_of_commutes (K := ℂ) _ _
    (siteProjector_commute_totalOrbital 0)).trans chargeProjectorZero_totalOrbital.1

/-- Because hopping conserves the total internal moment, the outgoing
orbital flux is the symmetric product of the charge flux and that moment.
This identifies the model vertex with the conventional current, not the
dipole derivative in the presence of crystal-field torque. -/
theorem outgoingBondFlux_zero_eq_conventionalCurrent (t : ℝ) :
    outgoingBondFlux t 0 = conventionalCurrent (chargeBondSource t)
      (localOrbitalMoment 0 + localOrbitalMoment 1) := by
  unfold outgoingBondFlux conventionalCurrent chargeBondSource
  conv_lhs => rw [← orbitalDisplacement_eq]
  have h : heisenbergDerivation 1 (hopping t) (localOrbitalMoment 0 + localOrbitalMoment 1) = 0 := by
    rw [heisenbergDerivation_apply, LieRing.of_associative_ring_bracket,
      hopping_commutes_totalOrbital, sub_self, smul_zero]
  rw [heisenbergDerivation_symmetrizedProduct, h, map_zero, add_zero, map_neg, LinearMap.neg_apply]

private theorem bondTransport_zero_one (t : ℝ) (m : OrbitalMatrix) :
    bondTransport (heisenbergScale 1) (hopping t) m siteProjector 0 1 =
      conventionalCurrent (chargeBondSource t) m := by
  have hP : ∑ y : Fin 2, siteProjector y = 1 := by
    rw [Fin.sum_univ_two]
    change chargeProjectorZero + (1 - chargeProjectorZero) = 1
    abel
  have h := sum_bondTransport_eq_neg_influx 1 (hopping t) m siteProjector hP 0
  rw [Fin.sum_univ_two, show bondTransport (heisenbergScale 1) (hopping t) m siteProjector 0 0 = 0 by
    simp [bondTransport], zero_add] at h
  change _ = LinearMap.symmetrizedProduct (K := ℂ)
    (-heisenbergDerivation 1 (hopping t) chargeProjectorZero) m
  rw [map_neg, LinearMap.neg_apply]
  exact h

/-- The orbital observable of the finite response channel is the general
projected outgoing bond transport between the two sites. -/
theorem outgoingBondFlux_zero_eq_bondTransport (t : ℝ) :
    outgoingBondFlux t 0 = bondTransport (heisenbergScale 1) (hopping t)
      (localOrbitalMoment 0 + localOrbitalMoment 1) siteProjector 0 1 := by
  rw [bondTransport_zero_one, outgoingBondFlux_zero_eq_conventionalCurrent]

/-- With unit charge, the same projected bond formula recovers the existing
electric source vertex, with the same outgoing sign. -/
theorem chargeBondSource_eq_bondTransport (t : ℝ) :
    chargeBondSource t = bondTransport (heisenbergScale 1) (hopping t) 1 siteProjector 0 1 := by
  rw [bondTransport_zero_one, LinearMap.symmetrizedProduct_one_right]

/-- The coordinate is one at site zero and zero at site one, so the
orbital dipole derivative is the onsite torque minus the outgoing current.
For nonzero splitting the extra term is nonzero by `localTorque_zero_ne_zero`. -/
theorem orbitalDipoleDerivative_eq (Δ t : ℝ) :
    dipoleDerivative 1 (hamiltonian Δ t) chargeProjectorZero
        (localOrbitalMoment 0 + localOrbitalMoment 1) =
      localTorque Δ 0 - conventionalCurrent (chargeBondSource t)
        (localOrbitalMoment 0 + localOrbitalMoment 1) := by
  rw [dipoleDerivative, orbitalDisplacement_eq, ← outgoingBondFlux_zero_eq_conventionalCurrent]
  exact eq_sub_of_add_eq (orbital_continuity Δ t 0)

/-- The one-particle Hilbert realization of the two real orbitals at two sites. -/
abbrev OneParticleSpace := EuclideanSpace ℂ (Fin 4)

private noncomputable def system (Δ t : ℝ) : BoundedFreeSystem OneParticleSpace where
  hamiltonian := ⟨(Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (hamiltonian Δ t), by
    apply IsSelfAdjoint.map (Matrix.toEuclideanCLM :
        OrbitalMatrix ≃⋆ₐ[ℂ] (OneParticleSpace →L[ℂ] OneParticleSpace))
    exact (hamiltonian_isHermitian Δ t).isSelfAdjoint⟩
  hbar := 1
  hbar_pos := by norm_num

private theorem hamiltonian_reverse (Δ t : ℝ) :
    (EuclideanSpace.coordinateConjugation (Fin 4)).conjugateOperator (system Δ t).hamiltonian.1 =
      (system Δ t).hamiltonian.1 := by
  change (EuclideanSpace.coordinateConjugation (Fin 4)).conjugateOperator ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (hamiltonian Δ t)) = _
  apply EuclideanSpace.coordinateConjugation_toEuclideanCLM
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hamiltonian, crystalField, hopping]

private noncomputable def displacementMatrix (i : Fin 2) : OrbitalMatrix :=
  if i = 0 then chargeProjectorZero else localOrbitalMoment 0

private noncomputable def displacement (i : Fin 2) : Observable OneParticleSpace :=
  ⟨(Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (displacementMatrix i), by
    apply IsSelfAdjoint.map (Matrix.toEuclideanCLM :
      OrbitalMatrix ≃⋆ₐ[ℂ] (OneParticleSpace →L[ℂ] OneParticleSpace))
    apply Matrix.IsHermitian.isSelfAdjoint
    apply Matrix.IsHermitian.ext
    intro a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [displacementMatrix, chargeProjectorZero, localOrbitalMoment_entries]⟩

private theorem displacement_reverse (i : Fin 2) :
    (EuclideanSpace.coordinateConjugation (Fin 4)).conjugateOperator (displacement i).1 =
      Complex.ofReal (if i = 0 then (1 : ℝ) else -1) • (displacement i).1 := by
  unfold displacement
  rw [← map_smul]
  apply EuclideanSpace.coordinateConjugation_toEuclideanCLM
  intro a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [displacementMatrix, chargeProjectorZero, localOrbitalMoment_entries]

/-- Microscopic Onsager data of the explicit two-site orbital Hamiltonian
in its finite Gibbs state, with charge and orbital displacement indices. -/
noncomputable def reciprocityData (Δ t β : ℝ) :
    KuboTimeReversalData Unit (Fin 2) OneParticleSpace where
  reverse := id
  system := fun _ => system Δ t
  hbar := 1
  system_hbar := fun _ => rfl
  density := fun _ => gibbsState (system Δ t).hamiltonian β
  density_stationary := fun _ => commute_gibbsState_op _ β (Commute.refl _)
  timeReversal := EuclideanSpace.coordinateConjugation (Fin 4)
  hamiltonian_reverse := fun _ => hamiltonian_reverse Δ t
  density_reverse _ := conjugateOperator_gibbsState_op (EuclideanSpace.coordinateConjugation (Fin 4))
    (system Δ t).hamiltonian (system Δ t).hamiltonian β (hamiltonian_reverse Δ t)
  observable := fun _ => displacement
  parity := fun i => if i = 0 then 1 else -1
  parity_sign := by intro i; split_ifs <;> simp
  observable_reverse := by
    intro m i
    exact displacement_reverse i

/-- Concrete orbital/charge and charge/orbital conjugate-force responses
for the two-site Gibbs model obey the negative exchange law. Coordinate one
is site zero; the measured orbital current is the derivative of its local
orbital moment, which equals the symmetric position/orbital displacement.
Both channels include the source-induced contact. The sign is the one for
global conjugate responses in Go et al., arXiv:2407.00517, Eqs. (4), (7)–(8).
This is a longitudinal two-site test of reciprocity, not a transverse
orbital Hall coefficient or a nonvanishing mixed-response result. -/
theorem orbitalChargeForceResponse_eq_neg_reverse
    (Δ t β : ℝ) (volume : PositiveVolume) (ω η : ℝ) (hη : 0 < η) :
    let data := reciprocityData Δ t β
    let sys := data.system ()
    let R := fun i j =>
      (ResponseChannel.ofDisplacement sys.hbar sys.hamiltonian.1
        (data.observable () i).1 (data.observable () j).1 1).infiniteTimeAdiabaticResponse
        (freePropagatorGroup sys) sys.hbar (data.density ()).expectation ω η
        (adiabaticIntegrable_of_bounded_pos sys _ _ _ ω η hη).lag /
          (volume.volume : ℂ)
    R 1 0 = -R 0 1 := by
  intro data sys R
  have h := data.displacementForceResponse_reverse volume ω η hη () 1 0
  change R 1 0 = Complex.ofReal ((-1 : ℝ) * 1) * R 0 1 at h
  simpa only [mul_one, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul] using h

private def orbitalSign (i : Fin 4) : ℂ := if i = 0 ∨ i = 2 then 1 else -1

/-- The unitary sign change of both $p_y$ orbitals, leaving the $p_x$ orbitals fixed. -/
noncomputable def orbitalParity : OneParticleSpace ≃ₗᵢ[ℂ] OneParticleSpace :=
  LinearIsometryEquiv.piLpCongrRight (p := 2)
    (fun i : Fin 4 => if i = 0 ∨ i = 2 then LinearIsometryEquiv.refl ℂ ℂ
      else LinearIsometryEquiv.neg ℂ)

private theorem orbitalParity_apply (x : OneParticleSpace) (i : Fin 4) :
    orbitalParity x i = orbitalSign i * x i := by
  simp only [orbitalParity, LinearIsometryEquiv.piLpCongrRight_apply]
  change (if i = 0 ∨ i = 2 then LinearIsometryEquiv.refl ℂ ℂ
    else LinearIsometryEquiv.neg ℂ) (x i) = _
  unfold orbitalSign
  split <;> simp_all

private theorem orbitalParity_conj_toEuclideanCLM (A B : OrbitalMatrix)
    (h : ∀ i j, orbitalSign i * A i j = B i j * orbitalSign j) :
    orbitalParity.conjStarAlgEquiv ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) A) =
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) B := by
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := orbitalParity.surjective y
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply]
  apply PiLp.ext
  intro i
  rw [orbitalParity_apply]
  change orbitalSign i * (∑ j, A i j * x j) = ∑ j, B i j * orbitalParity x j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [orbitalParity_apply, ← mul_assoc, h i j, mul_assoc]

/-- The crystal field and orbital-preserving hopping are even under the unitary orbital sign. -/
theorem orbitalParity_hamiltonian (Δ t : ℝ) :
    orbitalParity.conjStarAlgEquiv ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (hamiltonian Δ t)) =
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (hamiltonian Δ t) := by
  apply orbitalParity_conj_toEuclideanCLM
  intro i j
  fin_cases i <;> fin_cases j <;> simp [orbitalSign, hamiltonian, crystalField, hopping]

/-- The real orbital-sign symmetry preserves the charge source because
the hopping does not mix `p_x` with `p_y`. -/
theorem orbitalParity_chargeBondSource (t : ℝ) :
    orbitalParity.conjStarAlgEquiv ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (chargeBondSource t)) =
      (Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (chargeBondSource t) := by
  apply orbitalParity_conj_toEuclideanCLM
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitalSign, chargeBondSource, heisenbergDerivation_apply, heisenbergScale,
      LieRing.of_associative_ring_bracket, hopping,
      chargeProjectorZero]

/-- Orbital bond flux is odd under the same unitary orbital sign. -/
theorem orbitalParity_outgoingBondFlux (t : ℝ) :
    orbitalParity.conjStarAlgEquiv ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (outgoingBondFlux t 0)) =
      -((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (outgoingBondFlux t 0)) := by
  rw [← map_neg]
  apply orbitalParity_conj_toEuclideanCLM
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitalSign, outgoingBondFlux, heisenbergDerivation_apply, heisenbergScale,
      LieRing.of_associative_ring_bracket, hopping,
      localOrbitalMoment_entries]

private theorem orbitalParity_charge :
    orbitalParity.conjStarAlgEquiv (displacement 0).1 = (displacement 0).1 := by
  apply orbitalParity_conj_toEuclideanCLM
  intro i j
  fin_cases i <;> fin_cases j <;> simp [orbitalSign, displacementMatrix, chargeProjectorZero]

private theorem orbitalParity_orbital :
    orbitalParity.conjStarAlgEquiv (displacement 1).1 = -(displacement 1).1 := by
  change orbitalParity.conjStarAlgEquiv ((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (displacementMatrix 1)) =
    -((Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)) (displacementMatrix 1))
  rw [← map_neg]
  apply orbitalParity_conj_toEuclideanCLM
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [orbitalSign, displacementMatrix, localOrbitalMoment_entries]

/-- The orbital-preserving two-site Gibbs model has no mixed orbital-charge
displacement-force response at positive switching rate. The unitary that flips
the sign of each `p_y` component fixes the Hamiltonian and charge displacement
while reversing the orbital displacement. This vanishing includes the
source-induced contact; the negative Onsager exchange by itself would not
imply vanishing. Orbital-mixing hopping is not covered. -/
theorem orbitalChargeForceResponse_eq_zero
    (Δ t β : ℝ) (volume : PositiveVolume) (ω η : ℝ) (hη : 0 < η) :
    let data := reciprocityData Δ t β
    let sys := data.system ()
    let R := fun i j =>
      (ResponseChannel.ofDisplacement sys.hbar sys.hamiltonian.1
        (data.observable () i).1 (data.observable () j).1 1).infiniteTimeAdiabaticResponse
        (freePropagatorGroup sys) sys.hbar (data.density ()).expectation ω η
        (adiabaticIntegrable_of_bounded_pos sys _ _ _ ω η hη).lag /
          (volume.volume : ℂ)
    R 1 0 = 0 ∧ R 0 1 = 0 := by
  intro data sys R
  let ρ := gibbsState (system Δ t).hamiltonian β
  let Φ := orbitalParity.conjStarAlgEquiv
  let U := freePropagatorGroup (system Δ t)
  let A := (displacement 1).1
  let B := (displacement 0).1
  have hH : Φ (system Δ t).hamiltonian.1 = (system Δ t).hamiltonian.1 :=
    orbitalParity_hamiltonian Δ t
  have hρ : Φ ρ.op = ρ.op :=
    gibbsState_op_fixed_of_hamiltonian_fixed (system Δ t).hamiltonian β Φ
      orbitalParity.toContinuousLinearEquiv.conjContinuousAlgEquiv.continuous hH
  have hU := freePropagatorGroup_fixed_of_hamiltonian_fixed (system Δ t) Φ hH
  have hA : Φ A = -A := orbitalParity_orbital
  have hB : Φ B = B := orbitalParity_charge
  have hK (τ s : ℝ) :
      commutatorSusceptibility U (system Δ t).hbar ρ.expectation A B τ s = 0 := by
    have h := commutatorSusceptibility_symmetry U Φ hU (system Δ t).hbar
      ρ.expectation (ρ.expectation_conjStarAlgEquiv_of_fixed orbitalParity hρ) A B τ s
    rw [hA, hB] at h
    apply CharZero.neg_eq_self_iff.mp
    simpa only [commutatorSusceptibility, map_neg, neg_lie, mul_neg] using h
  have hi := (adiabaticIntegrable_of_bounded_pos (system Δ t) ρ.expectation A B ω η hη).integrable
  have hzero : MeasureTheory.Integrable (fun _ : ℝ => (0 : ℂ)) := by simp
  have hχ : adiabaticFrequencyDomainSusceptibility U (system Δ t).hbar
      ρ.expectation A B ω η hi = 0 := by
    simp only [adiabaticFrequencyDomainSusceptibility,
      adiabaticFrequencySusceptibilityIntegrand, retardedSusceptibility, hK, ite_self,
      mul_zero, MeasureTheory.integral_zero]
  have hR : R 1 0 = 0 := by
    dsimp only [R]
    rw [ResponseChannel.infiniteTimeAdiabaticResponse_of_displacement _ _
      (isStationary_expectation_of_commute_hamiltonian sys (data.density ())
        (data.density_stationary ())) _ _ _ _ hη]
    change (-(Complex.I * (ω : ℂ) - (η : ℂ)) *
      adiabaticFrequencyDomainSusceptibility U (system Δ t).hbar
        ρ.expectation A B ω η hi) / (volume.volume : ℂ) = 0
    rw [hχ, mul_zero, zero_div]
  have hreverse : R 1 0 = -R 0 1 :=
    orbitalChargeForceResponse_eq_neg_reverse Δ t β volume ω η hη
  exact ⟨hR, neg_eq_zero.mp (hreverse.symm.trans hR)⟩

end Reciprocity

end QuantumTheory.Models.OrbitalTransport.TwoSite
