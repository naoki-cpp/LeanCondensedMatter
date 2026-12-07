import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import LeanCondensedMatter.QuantumMechanics.SingleParticle.OrbitalAngularMomentum
import LeanCondensedMatter.QuantumTheory.ConservationLaw
import LeanCondensedMatter.QuantumTheory.Gibbs.State
import LeanCondensedMatter.Transport.Reciprocity.Kubo
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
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
independent observable. Both local Heisenberg equations contain an onsite
orbital torque. The two bond fluxes cancel because the hopping preserves the
total internal angular momentum.

This is a finite one-particle model, not a derivation of continuum
`r × p`, Wannier orbital angular momentum, or a unique bulk current density.
-/

namespace QuantumTheory.Models.OrbitalTransport.TwoSite

open scoped Matrix

/-- A complex-linear observable in the four-state two-site/two-orbital basis. -/
abbrev OrbitalMatrix := Matrix (Fin 4) (Fin 4) ℂ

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

/-- Local `L_z` at site zero in units `ℏ = 1`. -/
def orbitalZZero : OrbitalMatrix :=
  !![0, -Complex.I, 0, 0;
     Complex.I, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Local `L_z` at site one in units `ℏ = 1`. -/
def orbitalZOne : OrbitalMatrix :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, -Complex.I;
     0, 0, Complex.I, 0]

/-- Rotate the real orbital basis at one site while leaving the other site unchanged.
The columns are the coefficients of the pulled-back coordinate functions
`p_x(R_{-θ} x)` and `p_y(R_{-θ} x)`; hence this is the full-angle orbital
representation, not the half-angle spin representation. -/
noncomputable def localOrbitalRotation (site : Fin 2) (θ : ℝ) : OrbitalMatrix :=
  let a := QuantumMechanics.SingleParticle.inversePlanarRotation θ (1, 0)
  let b := QuantumMechanics.SingleParticle.inversePlanarRotation θ (0, 1)
  if site = 0 then
    !![(a.1 : ℂ), (a.2 : ℂ), 0, 0;
       (b.1 : ℂ), (b.2 : ℂ), 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1]
  else
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, (a.1 : ℂ), (a.2 : ℂ);
       0, 0, (b.1 : ℂ), (b.2 : ℂ)]

/-- The local orbital moments used in the continuity and reciprocity model are
the infinitesimal generators of rotations of its real orbital basis (`ℏ = 1`).
This is an internal orbital representation, not a claim about the full spatial
angular momentum of a hopping electron. -/
theorem localOrbitalRotation_generator (site : Fin 2) :
    (fun i j => Complex.I * deriv (fun θ : ℝ => localOrbitalRotation site θ i j) 0)
      = (if site = 0 then orbitalZZero else orbitalZOne) := by
  let D₁ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let D₂ := Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h₁ (x : ℝ × ℝ) :
      deriv (fun θ : ℝ =>
        ((QuantumMechanics.SingleParticle.inversePlanarRotation θ x).1 : ℂ)) 0 =
        (x.2 : ℂ) := by
    have h := QuantumMechanics.SingleParticle.hasDerivAt_planarRotationPullback_zero
      D₁ x D₁ D₁.hasFDerivAt 1
    simpa [D₁] using h.deriv
  have h₂ (x : ℝ × ℝ) :
      deriv (fun θ : ℝ =>
        ((QuantumMechanics.SingleParticle.inversePlanarRotation θ x).2 : ℂ)) 0 =
        -(x.1 : ℂ) := by
    have h := QuantumMechanics.SingleParticle.hasDerivAt_planarRotationPullback_zero
      D₂ x D₂ D₂.hasFDerivAt 1
    simpa [D₂] using h.deriv
  fin_cases site <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [localOrbitalRotation, orbitalZZero, orbitalZOne, h₁, h₂]

/-- Charge within the left two-orbital site, with q=1. -/
def chargeProjectorZero : OrbitalMatrix :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Crystal-field torque on a specified local orbital moment. -/
noncomputable def localTorque (Δ : ℝ) (L : OrbitalMatrix) : OrbitalMatrix :=
  Complex.I • (crystalField Δ * L - L * crystalField Δ)

/-- Outgoing orbital bond flux from site zero to site one. -/
noncomputable def bondFluxZeroToOne (t : ℝ) : OrbitalMatrix :=
  -Complex.I • (hopping t * orbitalZZero - orbitalZZero * hopping t)

/-- Outgoing orbital bond flux from site one to site zero. -/
noncomputable def bondFluxOneToZero (t : ℝ) : OrbitalMatrix :=
  -Complex.I • (hopping t * orbitalZOne - orbitalZOne * hopping t)

/-- The hopping does not change the total internal orbital moment. -/
theorem hopping_commutes_totalOrbital (t : ℝ) :
    hopping t * (orbitalZZero + orbitalZOne) =
      (orbitalZZero + orbitalZOne) * hopping t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hopping, orbitalZZero, orbitalZOne, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

/-- The two oriented bond fluxes are antisymmetric. -/
theorem bondFluxOneToZero_eq_neg (t : ℝ) :
    bondFluxOneToZero t = -bondFluxZeroToOne t := by
  have hsum :
      (hopping t * orbitalZZero - orbitalZZero * hopping t) +
        (hopping t * orbitalZOne - orbitalZOne * hopping t) = 0 := by
    calc
      _ = hopping t * (orbitalZZero + orbitalZOne) -
            (orbitalZZero + orbitalZOne) * hopping t := by
              rw [mul_add, add_mul]
              abel
      _ = 0 := sub_eq_zero.mpr (hopping_commutes_totalOrbital t)
  have hcomm :
      hopping t * orbitalZOne - orbitalZOne * hopping t =
        -(hopping t * orbitalZZero - orbitalZZero * hopping t) :=
    eq_neg_of_add_eq_zero_right hsum
  unfold bondFluxOneToZero bondFluxZeroToOne
  rw [hcomm]
  simp only [smul_neg]

/-- Site-zero local orbital balance: derivative + outgoing flux = local torque. -/
theorem continuity_zero (Δ t : ℝ) :
    Complex.I • (hamiltonian Δ t * orbitalZZero -
        orbitalZZero * hamiltonian Δ t) +
      bondFluxZeroToOne t = localTorque Δ orbitalZZero := by
  unfold hamiltonian bondFluxZeroToOne localTorque
  simp only [add_mul, mul_add]
  module

/-- Site-one local orbital balance: derivative + outgoing flux = local torque. -/
theorem continuity_one (Δ t : ℝ) :
    Complex.I • (hamiltonian Δ t * orbitalZOne -
        orbitalZOne * hamiltonian Δ t) +
      bondFluxOneToZero t = localTorque Δ orbitalZOne := by
  unfold hamiltonian bondFluxOneToZero localTorque
  simp only [add_mul, mul_add]
  module

/-- Explicit crystal-field torque on site zero, with no spin-orbit coupling. -/
theorem localTorque_zero_eq (Δ : ℝ) :
    localTorque Δ orbitalZZero =
      !![0, 2 * (Δ : ℂ), 0, 0;
         2 * (Δ : ℂ), 0, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [localTorque, crystalField, orbitalZZero] <;> ring_nf <;> simp

/-- In particular the site-zero torque is nonzero for nonzero splitting. -/
theorem localTorque_zero_ne_zero (Δ : ℝ) (hΔ : Δ ≠ 0) :
    localTorque Δ orbitalZZero ≠ 0 := by
  intro h
  rw [localTorque_zero_eq] at h
  have h01 := congrArg (fun M : OrbitalMatrix => M 0 1) h
  have hc : (Δ : ℂ) = 0 := by
    have htwo : (2 : ℂ) * (Δ : ℂ) = 0 := by simpa using h01
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  exact hΔ (Complex.ofReal_inj.mp hc)

/-- Total orbital angular momentum changes only through the crystal-field
torques; the bond flux cancels between the two sites. -/
theorem totalOrbitalEvolution (Δ t : ℝ) :
    Complex.I • (hamiltonian Δ t * (orbitalZZero + orbitalZOne) -
      (orbitalZZero + orbitalZOne) * hamiltonian Δ t) =
        localTorque Δ orbitalZZero + localTorque Δ orbitalZOne := by
  unfold hamiltonian localTorque
  rw [add_mul, mul_add, hopping_commutes_totalOrbital t]
  simp only [mul_add, add_mul, smul_add, smul_sub]
  module

section Reciprocity

attribute [local instance 100] LieRing.ofAssociativeRing

open QuantumTheory.LinearResponse QuantumTheory.Transport
open ContinuousLinearMap
open scoped BigOperators

/-- Choose the coordinate one at site zero and zero at site one (unit
separation). The orbital displacement is exactly the local orbital moment
at site zero, not a product of two many-body operators. -/
theorem orbitalDisplacement_eq :
    LinearMap.symmetrizedProduct (K := ℂ) chargeProjectorZero (orbitalZZero + orbitalZOne) =
      orbitalZZero := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.symmetrizedProduct_eq, chargeProjectorZero, orbitalZZero, orbitalZOne] <;> ring

/-- For the chosen site coordinate, the proper orbital current contains
the onsite crystal-field torque in addition to the oriented bond transport.
For nonzero splitting the extra term is nonzero by `localTorque_zero_ne_zero`. -/
theorem properOrbitalCurrent_eq :
    ∀ Δ t : ℝ,
      QuantumTheory.ConservationLaw.properCurrent 1 (hamiltonian Δ t)
        chargeProjectorZero (orbitalZZero + orbitalZOne) =
      localTorque Δ orbitalZZero - bondFluxZeroToOne t := by
  intro Δ t
  rw [QuantumTheory.ConservationLaw.properCurrent, orbitalDisplacement_eq]
  simp only [QuantumTheory.ConservationLaw.heisenbergEvolution_apply,
    QuantumTheory.ConservationLaw.heisenbergScale, Complex.ofReal_one, div_one,
    LieRing.of_associative_ring_bracket]
  exact eq_sub_of_add_eq (continuity_zero Δ t)

/-- The one-particle Hilbert realization of the two real orbitals at two sites. -/
abbrev OneParticleSpace := EuclideanSpace ℂ (Fin 4)

private noncomputable def matrixOperator :
    OrbitalMatrix ≃⋆ₐ[ℂ] (OneParticleSpace →L[ℂ] OneParticleSpace) :=
  Matrix.toEuclideanCLM

/-- Spinless time reversal is coordinatewise complex conjugation in the
real-orbital basis. -/
private noncomputable def timeReversal : OneParticleSpace ≃ₗᵢ⋆[ℂ] OneParticleSpace where
  toLinearEquiv :=
    { toFun := fun x => WithLp.toLp 2 (fun i => star (x i))
      invFun := fun x => WithLp.toLp 2 (fun i => star (x i))
      left_inv := by
        intro x
        apply PiLp.ext
        intro i
        exact star_star (x i)
      right_inv := by
        intro x
        apply PiLp.ext
        intro i
        exact star_star (x i)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro i
        exact star_add (x i) (y i)
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro i
        change star (c * x i) = star c * star (x i)
        rw [star_mul, mul_comm] }
  norm_map' := by
    intro x
    change ‖(WithLp.toLp 2 (fun i => star (x i)) : OneParticleSpace)‖ = ‖x‖
    simp [EuclideanSpace.norm_eq]

/-- Coordinate conjugation acts on the matrix realization by entrywise
conjugation (not adjunction). -/
private theorem conjugate_matrixOperator (A B : OrbitalMatrix)
    (h : ∀ i j, star (A i j) = B i j) :
    timeReversal.conjugateOperator (matrixOperator A) = matrixOperator B := by
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  change star (∑ j, A i j * star (x j)) = ∑ j, B i j * x j
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [star_mul, star_star, h i j, mul_comm]

private noncomputable def system (Δ t : ℝ) : BoundedFreeSystem OneParticleSpace where
  hamiltonian := ⟨matrixOperator (hamiltonian Δ t), by
    apply IsSelfAdjoint.map matrixOperator
    apply Matrix.IsHermitian.isSelfAdjoint
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hamiltonian, crystalField, hopping]⟩
  hbar := 1
  hbar_pos := by norm_num

private theorem hamiltonian_reverse (Δ t : ℝ) :
    timeReversal.conjugateOperator (system Δ t).hamiltonian.1 =
      (system Δ t).hamiltonian.1 := by
  change timeReversal.conjugateOperator (matrixOperator (hamiltonian Δ t)) = _
  apply conjugate_matrixOperator
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hamiltonian, crystalField, hopping]

private noncomputable def displacement (i : Fin 2) : Observable OneParticleSpace :=
  if i = 0 then
    ⟨matrixOperator chargeProjectorZero, by
      apply IsSelfAdjoint.map matrixOperator
      apply Matrix.IsHermitian.isSelfAdjoint
      apply Matrix.IsHermitian.ext
      intro a b
      fin_cases a <;> fin_cases b <;> simp [chargeProjectorZero]⟩
  else
    ⟨matrixOperator orbitalZZero, by
      apply IsSelfAdjoint.map matrixOperator
      apply Matrix.IsHermitian.isSelfAdjoint
      apply Matrix.IsHermitian.ext
      intro a b
      fin_cases a <;> fin_cases b <;> simp [orbitalZZero]⟩

private theorem displacement_reverse (i : Fin 2) :
    timeReversal.conjugateOperator (displacement i).1 =
      Complex.ofReal (if i = 0 then (1 : ℝ) else -1) • (displacement i).1 := by
  fin_cases i
  · have h : timeReversal.conjugateOperator (matrixOperator chargeProjectorZero) =
        matrixOperator chargeProjectorZero := by
      apply conjugate_matrixOperator
      intro a b
      fin_cases a <;> fin_cases b <;> simp [chargeProjectorZero]
    simpa [displacement] using h
  · have h : timeReversal.conjugateOperator (matrixOperator orbitalZZero) =
        matrixOperator (-orbitalZZero) := by
      apply conjugate_matrixOperator
      intro a b
      fin_cases a <;> fin_cases b <;> simp [orbitalZZero]
    simpa [displacement] using h

/-- Stationarity and antiunitary invariance of the finite Gibbs density
follow from the energy eigenvector identities, including degeneracies.
Keep the Hilbert space abstract here to avoid unfolding the concrete
coordinate representation during the spectral proof. -/
private theorem gibbsState_invariant
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [Nontrivial K] [FiniteDimensional ℂ K]
    (H : Observable K) (Θ : K ≃ₗᵢ⋆[ℂ] K)
    (hT : Θ.conjugateOperator H.1 = H.1) (β : ℝ) :
    Commute H.1 (gibbsState H β).op ∧
      Θ.conjugateOperator (gibbsState H β).op = (gibbsState H β).op := by
  let ρ := gibbsState H β
  let b := H.2.isSymmetric.eigenvectorBasis rfl
  let E := H.2.isSymmetric.eigenvalues rfl
  have hE (i : Fin (Module.finrank ℂ K)) :
      H.1 (b i) = (E i : ℂ) • b i :=
    H.2.isSymmetric.apply_eigenvectorBasis rfl i
  let c (i : Fin (Module.finrank ℂ K)) : ℂ :=
    ((((gibbsOp_isTraceClass H β).realTrace
      (gibbsOp_isPositive H β).isSelfAdjoint)⁻¹ : ℝ) • (Real.exp (-β * E i) : ℂ))
  have hc (i : Fin (Module.finrank ℂ K)) : (starRingEnd ℂ) (c i) = c i := by
    dsimp only [c]
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul, map_mul]
    exact congrArg₂ (fun a b : ℂ => a * b)
      (Complex.conj_ofReal _) (Complex.conj_ofReal _)
  have hρ (i : Fin (Module.finrank ℂ K)) :
      ρ.op (b i) = c i • b i :=
    gibbsState_apply_eigenvector H β (hE i)
  constructor
  · change H.1 * ρ.op = ρ.op * H.1
    rw [← ContinuousLinearMap.coe_inj]
    apply b.toBasis.ext
    intro i
    change H.1 (ρ.op (b i)) = ρ.op (H.1 (b i))
    simp only [hρ i, hE i, map_smul, smul_smul]
    rw [mul_comm]
  · change Θ.conjugateOperator ρ.op = ρ.op
    rw [← ContinuousLinearMap.coe_inj]
    apply b.toBasis.ext
    intro i
    change Θ.conjugateOperator ρ.op (b i) = ρ.op (b i)
    have hH := congrArg (fun A : K →L[ℂ] K => A (b i)) hT
    change Θ (H.1 (Θ.symm (b i))) = H.1 (b i) at hH
    have he : H.1 (Θ.symm (b i)) = (E i : ℂ) • Θ.symm (b i) := by
      apply Θ.injective
      rw [hH, hE i, map_smulₛₗ, Θ.apply_symm_apply]
      rw [show (starRingEnd ℂ) (E i : ℂ) = (E i : ℂ) from Complex.conj_ofReal _]
    have hp : ρ.op (Θ.symm (b i)) = c i • Θ.symm (b i) :=
      gibbsState_apply_eigenvector H β he
    rw [LinearIsometryEquiv.conjugateOperator_apply, hp, map_smulₛₗ,
      Θ.apply_symm_apply, hc i, hρ i]

/-- Microscopic Onsager data of the explicit two-site orbital Hamiltonian
in its finite Gibbs state, with charge and orbital displacement indices. -/
noncomputable def reciprocityData (Δ t β : ℝ) :
    KuboTimeReversalData Unit (Fin 2) OneParticleSpace where
  reverse := id
  system := fun _ => system Δ t
  hbar := 1
  system_hbar := fun _ => rfl
  density := fun _ => gibbsState (system Δ t).hamiltonian β
  density_stationary := fun _ => (gibbsState_invariant (system Δ t).hamiltonian
    timeReversal (hamiltonian_reverse Δ t) β).1
  timeReversal := timeReversal
  hamiltonian_reverse := fun _ => hamiltonian_reverse Δ t
  density_reverse := fun _ => (gibbsState_invariant (system Δ t).hamiltonian
    timeReversal (hamiltonian_reverse Δ t) β).2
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
Both channels include the source-induced contact. This is a longitudinal
two-site test of reciprocity, not a transverse orbital Hall coefficient or
a nonvanishing mixed-response result. -/
theorem orbitalChargeForceResponse_eq_neg_reverse
    (Δ t β : ℝ) (volume : PositiveVolume) (ω η : ℝ) (hη : 0 < η) :
    let data := reciprocityData Δ t β
    let sys := data.system ()
    let R := fun i j =>
      (ResponseChannel.ofDisplacement sys.hbar sys.hamiltonian.1
        (data.observable () i).1 (data.observable () j).1 1).infiniteTimeAdiabaticResponse
        (freePropagatorGroup sys) sys.hbar (data.density ()).toNormalizedExpectation ω η /
          (volume.volume : ℂ)
    R 1 0 = -R 0 1 := by
  intro data sys R
  have h := data.displacementForceResponse_reverse volume ω η hη () 1 0
  change R 1 0 = ((data.parity 1 * data.parity 0 : ℝ) : ℂ) * R 0 1 at h
  have hsign : ((data.parity 1 * data.parity 0 : ℝ) : ℂ) = -1 := by
    change Complex.ofReal ((-1 : ℝ) * 1) = -1
    norm_num
  rw [hsign, neg_one_mul] at h
  exact h

end Reciprocity

end QuantumTheory.Models.OrbitalTransport.TwoSite
