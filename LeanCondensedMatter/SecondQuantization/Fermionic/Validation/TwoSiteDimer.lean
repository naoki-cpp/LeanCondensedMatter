import LeanCondensedMatter.QuantumTheory.Dynamics.Free
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.PeierlsContact

set_option linter.style.header false

/-!
# Two-site dimer transport validation

The conjugate hopping amplitudes define the bounded Hamiltonian on the full two-site fermionic
Fock space. The oriented current and its Peierls contact use the same bond at `ℏ = q = 1`.
The zero-hopping and zero-charge checks are finite-operator identities.
-/

namespace SecondQuantization
namespace Fermionic
namespace Validation

open _root_.SecondQuantization.Fermionic.Lattice

open QuantumTheory.LinearResponse

noncomputable section

/-- Two-site type used by the finite tight-binding dimer validation. -/
abbrev TwoSite := Fin 2

/-- Hermitian two-site dimer hopping with oriented amplitudes `t` and `star t` and no on-site
terms. -/
noncomputable def twoSiteDimerHopping (t : ℂ) : (TwoSite →₀ ℂ) →ₗ[ℂ] (TwoSite →₀ ℂ) :=
  LinearMap.ofFiniteMatrix <| Matrix.of fun x y =>
    if y = 0 then (if x = 1 then t else 0) else (if x = 0 then star t else 0)


/-- Full finite-dimensional fermionic Fock space of the two-site dimer. -/
abbrev TwoSiteHilbertFock := Common.FiniteHilbertFock (Occupation TwoSite)

/-- The dimer hopping amplitudes form a Hermitian one-particle matrix. -/
theorem twoSiteDimerHopping_isHermitian (t : ℂ) :
    (twoSiteDimerHopping t).toFinsuppMatrix.IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro y x
  fin_cases x <;> fin_cases y <;>
    simp [LinearMap.ofFiniteMatrix_apply, twoSiteDimerHopping]

/-- Bounded second-quantized two-site hopping Hamiltonian
` t |1⟩⟨0| + star t |0⟩⟨1| ` on the finite Fock space. -/
noncomputable def twoSiteDimerHamiltonian (t : ℂ) :
    TwoSiteHilbertFock →L[ℂ] TwoSiteHilbertFock :=
  t • boundedOneBodyOperator (Finsupp.matrixUnit 1 0) +
    star t • boundedOneBodyOperator (Finsupp.matrixUnit 0 1)

/-- The bounded dimer Hamiltonian uses exactly the matrix entries of the hopping operator. -/
theorem twoSiteDimerHamiltonian_eq_hoppingAmplitudes (t : ℂ) :
    twoSiteDimerHamiltonian t =
      (twoSiteDimerHopping t).toFinsuppMatrix 1 0 • boundedOneBodyOperator (Finsupp.matrixUnit 1 0) +
        (twoSiteDimerHopping t).toFinsuppMatrix 0 1 • boundedOneBodyOperator (Finsupp.matrixUnit 0 1) := by
  simp [twoSiteDimerHamiltonian, LinearMap.ofFiniteMatrix_apply, twoSiteDimerHopping]

/-- Conjugate hopping amplitudes make the bounded dimer Hamiltonian self-adjoint. -/
theorem twoSiteDimerHamiltonian_selfAdjoint (t : ℂ) :
    IsSelfAdjoint (twoSiteDimerHamiltonian t) := by
  rw [isSelfAdjoint_iff]
  simp [twoSiteDimerHamiltonian, add_comm]

/-- Bounded free system defined by the two-site dimer Hamiltonian, with `ℏ = 1`. -/
noncomputable def twoSiteDimerSystem (t : ℂ) :
    BoundedFreeSystem TwoSiteHilbertFock where
  hamiltonian := ⟨twoSiteDimerHamiltonian t, twoSiteDimerHamiltonian_selfAdjoint t⟩
  hbar := 1
  hbar_pos := by norm_num

/-- Explicit bounded current supplied by the oriented dimer bond at `ℏ = q = 1`. -/
noncomputable def twoSiteDimerCurrent (t : ℂ) :
    TwoSiteHilbertFock →L[ℂ] TwoSiteHilbertFock :=
  boundedBondCurrent (1 : ℂ) (1 : ℂ) (twoSiteDimerHopping t) 0 1

/-- Explicit bounded Peierls contact supplied by the same oriented dimer bond at `ℏ = q = 1`. -/
noncomputable def twoSiteDimerContact (t : ℂ) :
    TwoSiteHilbertFock →L[ℂ] TwoSiteHilbertFock :=
  boundedBondContact (twoSiteDimerHopping t) (1 : ℂ) (1 : ℂ) 0 1

/-- Hermiticity of the hopping model makes the supplied dimer current self-adjoint. -/
theorem twoSiteDimerCurrent_selfAdjoint (t : ℂ) :
    IsSelfAdjoint (twoSiteDimerCurrent t) := by
  simpa only [twoSiteDimerCurrent, Complex.ofReal_one] using isSelfAdjoint_boundedBondCurrent_ofReal
    (twoSiteDimerHopping t) (twoSiteDimerHopping_isHermitian t) 1 1 0 1

/-! ## Zero-hopping and zero-charge checks

All zero-parameter results below are finite-operator identities, not singular frequency,
broadening, or thermodynamic limits.
-/

section ZeroParameterChecks

open QuantumTheory.PeierlsPhase

/-- Turning off the hopping removes the bounded dimer Hamiltonian. -/
@[simp]
theorem twoSiteDimerHamiltonian_zero :
    twoSiteDimerHamiltonian 0 = 0 := by
  simp [twoSiteDimerHamiltonian]

/-- Turning off the hopping removes the continuity-derived dimer current. -/
@[simp]
theorem twoSiteDimerCurrent_zero_hopping :
    twoSiteDimerCurrent 0 = 0 := by
  simp [twoSiteDimerCurrent, boundedBondCurrent_eq_matrixUnit, twoSiteDimerHopping,
    LinearMap.ofFiniteMatrix_apply]

/-- Turning off the hopping also removes the Peierls contact operator. -/
@[simp]
theorem twoSiteDimerContact_zero_hopping :
    twoSiteDimerContact 0 = 0 := by
  unfold twoSiteDimerContact boundedBondContact
  simp [LinearMap.oneParticleBondContact, LinearMap.peierlsBondHamiltonian_zero, twoSiteDimerHopping,
    LinearMap.ofFiniteMatrix_apply, peierlsCoupling]

/-- At zero charge, the dimer bond carries no Peierls current. -/
@[simp]
theorem twoSiteDimerBondCurrent_zero_charge (t : ℂ) :
    boundedBondCurrent (1 : ℂ) 0 (twoSiteDimerHopping t) 0 1 = 0 := by
  simp [boundedBondCurrent_eq_matrixUnit, peierlsCoupling]

/-- At zero charge, the source derivative of the Peierls current also vanishes. -/
@[simp]
theorem twoSiteDimerBondContact_zero_charge (t : ℂ) :
    boundedBondContact (twoSiteDimerHopping t) (1 : ℂ) 0 0 1 = 0 := by
  simp [boundedBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero, peierlsCoupling]

end ZeroParameterChecks

end
end Validation
end Fermionic
end SecondQuantization
