import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.Math.Algebra.SymmetrizedProduct
import LeanCondensedMatter.Models.RashbaExchange.RealSpaceHopping
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.FiniteHilbertRealization
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.OneParticleResponse
import LeanCondensedMatter.QuantumTheory.Dynamics.Position

set_option linter.style.header false

/-! # Centered open 2 × 3 Rashba benchmark

The same geometry and parameters as the numerical reference, with one electron
in a lowest-energy orbital. The spectral theorem orders the energies in
descending order, so the last index is occupied. The spin observable uses
`spinScale = 1` in the API `S_z = spinScale * σ_z / 2`, i.e. physical
spin `σ_z / 2` as in the reference. No bulk or DC limit is taken.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.SpinfulModes QuantumTheory.LinearResponse
open SecondQuantization SecondQuantization.Fermionic SecondQuantization.Fermionic.Transport
open SecondQuantization.Fermionic.AlgebraicFock (finiteSecondQuantization
  finiteSecondQuantization_ofAlgebraic)

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace RectangleBenchmark

/-- Spatial sites of the open two-by-three rectangle. -/
abbrev Site := RectangularSite 2 3

/-- One-particle Hilbert space including the two spin modes at each spatial site. -/
abbrev OneParticleSpace := EuclideanSpace ℂ (SpinfulMode Site)

/-- Center the open rectangle at (1/2, 1). -/
def geometry : Site → (ℝ × ℝ) := fun x => (((ofLex x).1.val : ℝ) - 1 / 2, ((ofLex x).2.val : ℝ) - 1)

/-- With unit spacing and hbar these give hopping t = 1 and SOC c = 1/2. -/
def params : HamiltonianParameters := ⟨1 / 2, 1, 1 / 2, by norm_num⟩

/-- The actual finite Hermitian hopping used in both Hilbert-space realizations. -/
def hopping : (SpinfulMode Site →₀ ℂ) →ₗ[ℂ] (SpinfulMode Site →₀ ℂ) :=
  realSpaceRashbaHopping geometry (rectangularRashbaBonds params 1 1)
    (fun _ => 4) (fun _ => 1 / 2)

theorem hopping_isSelfAdjoint : IsSelfAdjoint (boundedOneBodyOperator hopping) :=
  realSpaceRashbaHamiltonian_isSelfAdjoint geometry (rectangularRashbaBonds params 1 1)
    (fun _ => 4) (fun _ => 1 / 2)

/-- Actual one-particle Hamiltonian of the centered rectangle. -/
def system : BoundedFreeSystem OneParticleSpace :=
  finiteHoppingOneParticleFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)

/-- The final index of the descending finite spectral ordering. -/
def occupied : Fin (Module.finrank ℂ OneParticleSpace) :=
  have h : 1 ≤ Module.finrank ℂ OneParticleSpace := Module.finrank_pos
  ⟨Module.finrank ℂ OneParticleSpace - 1, by omega⟩

/-- The selected energy really is minimal among the entire one-particle spectrum. -/
theorem occupied_energy_min (i : Fin (Module.finrank ℂ OneParticleSpace)) :
    (EnergyEigenbasisLehmannData.ofSingleOccupied system occupied).energy occupied ≤
      (EnergyEigenbasisLehmannData.ofSingleOccupied system occupied).energy i := by
  exact system.hamiltonian.2.isSymmetric.eigenvalues_antitone rfl (Nat.le_sub_one_of_lt i.isLt)

local notation "Fock" => Common.FiniteHilbertFock (Occupation (SpinfulMode Site))
local notation "Xy" => SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.snd ℝ ℝ ℝ)
local notation "Sz" => spinOneBodyLinear (Site := Site) 1 (SpinHalf.cartesianBasisVector InternalSpace.PauliAxis.z)

private abbrev many := finiteHoppingFreeSystem hopping hopping_isSelfAdjoint 1 (by norm_num)

/-- One-body x-directed charge source, with unit charge and ℏ. -/
def chargeSourceX : Module.End ℂ (SpinfulMode Site →₀ ℂ) :=
  ConservationLaw.heisenbergDerivation 1 hopping
    (SiteGeometry.directionalPosition (spinfulGeometry geometry) (LinearMap.fst ℝ ℝ ℝ))

/-- Symmetrized y spin displacement, formed before the Fock lift.
Its derivative is the proper current [Shi et al., Eq. (5)](https://arxiv.org/pdf/cond-mat/0503505#page=2). -/
def spinDisplacementY : Module.End ℂ (SpinfulMode Site →₀ ℂ) :=
  LinearMap.symmetrizedProduct (K := ℂ) Xy Sz

/-! ### Site-spin coordinates of the finite matrix certificate

These entries use the same site-first order and parameter values as
`scripts/rashba_proper_spin_certificate.py`. They identify the matrices;
they do not certify the characteristic polynomial or a nonzero conductivity. -/

/-- Oriented contribution to the reference matrix `M = 2H`: a forward bond,
or half the diagonal onsite term. The reverse contribution is its adjoint. -/
def referenceForwardEntry (u v : Site) (a b : Fin 2) : ℂ :=
  if u = v then
    if a = b then (if a = 0 then 9 else 7) / 2 else 0
  else if ((ofLex u).1.val = (ofLex v).1.val + 1 ∧ (ofLex u).2 = (ofLex v).2) ∨
      ((ofLex u).1 = (ofLex v).1 ∧ (ofLex u).2.val = (ofLex v).2.val + 1) then
    if a = b then -2 else
      Complex.I * ((ofLex u).2.val - (ofLex v).2.val : ℂ) +
      (if a = 0 then -1 else 1) * ((ofLex u).1.val - (ofLex v).1.val : ℂ)
  else 0

private theorem twice_forwardAmplitude_eq (u v : Site) (a b : Fin 2) :
    2 * realSpaceRashbaForwardAmplitude geometry (rectangularRashbaBonds params 1 1)
        (fun _ => 4) (fun _ => 1 / 2) (toLex (u, a)) (toLex (v, b)) =
      referenceForwardEntry u v a b := by
  classical
  by_cases huv : u = v
  · subst v
    fin_cases a <;> fin_cases b <;>
      norm_num [realSpaceRashbaForwardAmplitude, referenceForwardEntry, Matrix.one_apply, InternalSpace.pauliZ]
  · by_cases hb : ((ofLex u).1.val = (ofLex v).1.val + 1 ∧ (ofLex u).2 = (ofLex v).2) ∨
        ((ofLex u).1 = (ofLex v).1 ∧ (ofLex u).2.val = (ofLex v).2.val + 1)
    · fin_cases a <;> fin_cases b <;>
        norm_num [realSpaceRashbaForwardAmplitude, referenceForwardEntry, rectangularRashbaBonds,
          huv, hb, rashbaBondBlock, params, geometry, Matrix.one_apply, InternalSpace.pauliX,
          InternalSpace.pauliY, Prod.fst_sub, Prod.snd_sub, Complex.I_mul_I] <;>
        ring_nf <;> simp [Complex.I_sq]
      all_goals ring
    · simp [realSpaceRashbaForwardAmplitude, rectangularRashbaBonds, referenceForwardEntry, huv, hb]


/-- The certificate's reference matrix is exactly twice the realized hopping,
including reverse conjugation and the full onsite term. -/
theorem twice_hopping_amplitude_eq (u v : Site) (a b : Fin 2) :
    2 * hopping.toFinsuppMatrix (toLex (u, a)) (toLex (v, b)) =
      referenceForwardEntry u v a b + star (referenceForwardEntry v u b a) := by
  let A : Matrix (SpinfulMode Site) (SpinfulMode Site) ℂ :=
    realSpaceRashbaForwardAmplitude geometry (rectangularRashbaBonds params 1 1) (fun _ => 4) (fun _ => 1 / 2)
  rw [hopping, realSpaceRashbaHopping, LinearMap.ofFiniteMatrix_apply (A + star A) _ _]
  simp only [Matrix.add_apply, Matrix.star_apply, mul_add]
  dsimp only [A]
  rw [← twice_forwardAmplitude_eq u v a b, ← twice_forwardAmplitude_eq v u b a]
  simp

/-- Charge source entry of the reference matrix: the commutator multiplies
the hopping by the oriented column-minus-row position difference. -/
theorem chargeSourceX_amplitude_eq (u v : Site) (a b : Fin 2) :
    chargeSourceX.toFinsuppMatrix (toLex (u, a)) (toLex (v, b)) =
      Complex.I * ((ofLex v).1.val - (ofLex u).1.val : ℂ) *
        hopping.toFinsuppMatrix (toLex (u, a)) (toLex (v, b)) := by
  change (ConservationLaw.heisenbergScale 1) *
    (⁅hopping, Finsupp.diagonalOperator
        (fun k : SpinfulMode Site => ((geometry (ofLex k).1).1 : ℂ))⁆
      (Finsupp.single (toLex (v, b)) 1) (toLex (u, a))) = _
  rw [Finsupp.lie_diagonalOperator_single_apply]
  simp [ConservationLaw.heisenbergScale, geometry, LinearMap.toFinsuppMatrix, Matrix.of_apply]
  ring

/-- Entry of the centered spin displacement in the site-spin basis. -/
theorem spinDisplacementY_amplitude_eq (u v : Site) (a b : Fin 2) :
    spinDisplacementY.toFinsuppMatrix (toLex (u, a)) (toLex (v, b)) =
      if u = v ∧ a = b then
        ((ofLex u).2.val - 1 : ℂ) * (if a = 0 then 1 / 2 else -(1 / 2))
      else 0 := by
  classical
  let dy : SpinfulMode Site → ℂ := fun k => ((geometry (ofLex k).1).2 : ℂ)
  let S := spinOneBodyLinear (Site := Site) 1 (SpinHalf.cartesianBasisVector InternalSpace.PauliAxis.z)
  have hS : S (Finsupp.single (toLex (v, b)) 1) (toLex (u, a)) =
      if u = v then ((1 / 2 : ℂ) • InternalSpace.pauliZ) a b else 0 := by
    change Finsupp.blockDiagonalLinear toLex
        (fun _ : Site => SpinHalf.spinMatrix 1 (SpinHalf.cartesianBasisVector InternalSpace.PauliAxis.z))
        (Finsupp.single (toLex (v, b)) 1) (toLex (u, a)) = _
    rw [Finsupp.blockDiagonalLinear_entry, SpinHalf.spinMatrix_cartesianBasisVector]
    norm_num [InternalSpace.pauliBasis]
  change (LinearMap.symmetrizedProduct (K := ℂ) (Finsupp.diagonalOperator dy) S
    (Finsupp.single (toLex (v, b)) 1)) (toLex (u, a)) = _
  rw [LinearMap.symmetrizedProduct_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.add_apply,
    Finsupp.diagonalOperator_apply, Finsupp.diagonalOperator_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul, hS]
  by_cases he : u = v
  · subst v
    fin_cases a <;> fin_cases b <;> norm_num [dy, geometry, InternalSpace.pauliZ] <;> ring
  · simp [he]

private def occupiedExpectation : (Fock →L[ℂ] Fock) →L[ℂ] ℂ :=
  let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
  let ψ : ↥(Metric.sphere (0 : OneParticleSpace) 1) :=
    ⟨data.basis occupied, by simpa only [Metric.mem_sphere, dist_zero_right] using
      data.basis.orthonormal.1 occupied⟩
  (QuantumTheory.pure (H := Fock) (oneParticleFockState (Site := SpinfulMode Site) ψ)).expectation

/-- Evaluate a contact-inclusive channel in the selected one-electron state
at the benchmark volume, frequency and positive switching rate. -/
def channelConductivity (channel : ResponseChannel Fock) : ℂ :=
  QuantumTheory.Transport.finiteVolumeConductivityFromVectorPotential
    ⟨6, by norm_num⟩ (7 / 10) (1 / 5) (Or.inr (by norm_num))
    (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) 1 occupiedExpectation (7 / 10) (1 / 5)
      (adiabaticIntegrable_of_bounded_pos many _ _ _ _ _ (by norm_num)).lag)

/-- Proper spin conductivity for y flow, z spin and x electric source, including
the Peierls contact term. -/
def conductivityYX : ℂ :=
  channelConductivity (ResponseChannel.ofDisplacement 1 many.hamiltonian.1
    (boundedOneBodyOperator spinDisplacementY) (boundedOneBodyOperator chargeSourceX) 1)

/-- The same physical benchmark splits into the one-body conventional spin
current and torque dipole, each with its own source-induced contact. -/
theorem conductivityYX_eq_conventional_add_torqueDipole :
    let F := boundedOneBodyOperator (Site := SpinfulMode Site)
    let j := fun k => F (ConservationLaw.conventionalCurrent
      (ConservationLaw.heisenbergDerivation 1 k Xy) Sz)
    let Pτ := fun k => F (LinearMap.symmetrizedProduct (K := ℂ)
      Xy (ConservationLaw.heisenbergDerivation 1 k Sz))
    conductivityYX =
      channelConductivity
        { measured := j hopping, source := F chargeSourceX, observableVariation := j (-chargeSourceX) } +
      channelConductivity
        { measured := Pτ hopping, source := F chargeSourceX, observableVariation := Pτ (-chargeSourceX) } := by
  exact QuantumTheory.Transport.properCurrentConductivity_eq_transport_add_sourceMoment
    ⟨6, by norm_num⟩ many occupiedExpectation boundedOneBodyOperator hopping Xy Sz chargeSourceX rfl
    (7 / 10) (1 / 5) (by norm_num)

/-- The actual benchmark conductivity is the one-particle Lehmann response
of the centered displacement and geometric charge source. -/
theorem conductivityYX_eq_finiteLehmannTable :
    let F := Common.finiteHilbertOperatorAlgEquiv (Config := SpinfulMode Site)
    let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
    conductivityYX = -finiteLehmannTableResponse 1 (7 / 10) (1 / 5)
      (finiteLehmannTableOfEigenbasis system data (F spinDisplacementY) (F chargeSourceX)) / 6 := by
  intro F data
  have h := displacementConductivity_oneParticleFock_eq_finiteLehmannTable
    ⟨6, by norm_num⟩ system many (boundedOneBodyOperator_apply_oneParticle hopping) rfl data occupied
    (by simp [data])
    (F spinDisplacementY) (F chargeSourceX) (7 / 10) (1 / 5) (by norm_num)
  have lift (A : Module.End ℂ (SpinfulMode Site →₀ ℂ)) :
      finiteSecondQuantization (F A) = boundedOneBodyOperator A := finiteSecondQuantization_ofAlgebraic A
  dsimp only at h
  rw [lift spinDisplacementY, lift chargeSourceX] at h
  exact h

private theorem singleOccupied_lehmann {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : FiniteLehmannTable ι) (k : ι)
    (hp : ∀ j, T.probability j = if j = k then 1 else 0) (z : ℂ) (hz : z.im ≠ 0) :
    -finiteLehmannTableComplexEnergyResponse T z =
      ∑ n, (T.matrixA k n * T.matrixB n k /
        (((T.energy k - T.energy n : ℝ) : ℂ) + z) -
        T.matrixA n k * T.matrixB k n /
        (((T.energy n - T.energy k : ℝ) : ℂ) + z)) := by
  classical
  have _hz0 : z ≠ 0 := fun h => hz (by rw [h, Complex.zero_im])
  let w := fun m n => T.matrixA m n * T.matrixB n m /
    (((T.energy m - T.energy n : ℝ) : ℂ) + z)
  have ht (m n : ι) : T.transitionNumerator m n /
      (((T.energy m - T.energy n : ℝ) : ℂ) + z) =
      (if n = k then w m n else 0) - (if m = k then w m n else 0) := by
    by_cases hm : m = k <;> by_cases hn : n = k <;>
      simp [FiniteLehmannTable.transitionNumerator, hp, hm, hn, w, neg_div]
  rw [finiteLehmannTableComplexEnergyResponse_eq_sum _ _ (by
    intro i j he
    exact hz (by simpa using congrArg Complex.im he)), Fintype.sum_prod_type]
  simp_rw [ht, Finset.sum_sub_distrib, neg_sub]
  simp [Finset.sum_ite_irrel, w]

/-- The actual finite proper-current response as the two ordered contractions of the
single occupied orbital. No simple-spectrum hypothesis is needed for this step;
the factors in the denominators are in the physical `H` energy units. -/
theorem conductivityYX_eq_occupied_resolvent_sum :
    let F := Common.finiteHilbertOperatorAlgEquiv (Config := SpinfulMode Site)
    let data := EnergyEigenbasisLehmannData.ofSingleOccupied system occupied
    let T := finiteLehmannTableOfEigenbasis system data (F spinDisplacementY) (F chargeSourceX)
    let z : ℂ := 7 / 10 + Complex.I * (1 / 5)
    have _hz : z.im ≠ 0 := by norm_num [z]
    conductivityYX = (∑ n, (T.matrixA occupied n * T.matrixB n occupied /
        (((T.energy occupied - T.energy n : ℝ) : ℂ) + z) -
        T.matrixA n occupied * T.matrixB occupied n /
        (((T.energy n - T.energy occupied : ℝ) : ℂ) + z))) / 6 := by
  intro F data T z _hz
  have hp (j) : T.probability j = if j = occupied then 1 else 0 := rfl
  have hz : ((1 : ℝ) : ℂ) * ((7 / 10 : ℝ) : ℂ) +
      Complex.I * (((1 : ℝ) : ℂ) * ((1 / 5 : ℝ) : ℂ)) = z := by norm_num [z]
  have e := finiteLehmannTableResponse_eq_complexEnergyResponse 1 (7 / 10) (1 / 5) T one_ne_zero
  rw [hz] at e
  calc
    conductivityYX = -finiteLehmannTableResponse 1 (7 / 10) (1 / 5) T / 6 :=
      conductivityYX_eq_finiteLehmannTable
    _ = _ := by rw [e, singleOccupied_lehmann T occupied hp z _hz]

end RectangleBenchmark
end
end QuantumTheory.Models.RashbaExchange
