import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Occupation

set_option linter.style.header false

/-!
# Fermionic occupation-diagonal operators

The single-mode and total number operators, the free Hamiltonian and the density-density
interaction Hamiltonian are diagonal in the occupation basis. The sums run over the finite set
of occupied modes `n` (or `n × n`), so none of these operators requires `[Fintype Mode]`.

These are algebraic, basis-diagonal operators on `OccupationFock Mode`. Self-adjointness, spectral
theory, completed-space realizations, and general non-diagonal quartic interactions are separate
concerns.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*}

/-! ## Single-mode occupation projector -/

open scoped Classical in
private theorem occupation_indicator (n : Occupation Mode) (i : Mode) :
    Common.OccupationBasis.occupation n i = if i ∈ n then 1 else 0 := rfl

/-- The single-mode number operator is the diagonal projector onto occupations containing `i`. -/
noncomputable def numberOperator (i : Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator fun n : Occupation Mode => (Common.OccupationBasis.occupation n i : ℂ)

/-- Occupation-basis vectors have number eigenvalue zero or one. -/
theorem numberOperator_basisState [DecidableEq Mode] (i : Mode) (n : Occupation Mode) :
    numberOperator i (basisState n) = if i ∈ n then basisState n else 0 := by
  change Finsupp.diagonalOperator _ (Common.basisState n) = _
  rw [Finsupp.diagonalOperator_single]
  by_cases hi : i ∈ n <;> simp [occupation_indicator, hi, basisState]

/-- **`Nᵢ` is idempotent**: its diagonal occupation eigenvalues are zero or one. -/
theorem numberOperator_comp_self (i : Mode) :
    numberOperator i * numberOperator i = numberOperator i := by
  classical
  refine Finsupp.basisSingleOne.ext fun n => ?_
  change numberOperator i (numberOperator i (basisState n)) = numberOperator i (basisState n)
  by_cases hi : i ∈ n <;> simp [numberOperator_basisState, hi]

/-! ## Total particle number and Hamiltonians -/

/-- **The total number operator**, `N := Σᵢ Nᵢ` — the `Finsupp.diagonalOperator` with eigenvalue
`n.card` (the total particle number) at each occupation state `n`. -/
noncomputable def totalNumberOperator : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator fun n : Occupation Mode => (particleNumber n : ℂ)

theorem totalNumberOperator_basisState (n : Occupation Mode) :
    totalNumberOperator (basisState n) = (particleNumber n : ℂ) • basisState n :=
  Finsupp.diagonalOperator_single _ n

/-- The sharp particle-number subspace is exactly the eigenspace of the total number
operator at that particle number. The range of the existing coordinate projection
contains all linear combinations of the corresponding occupation configurations,
not just the individual basis states. -/
theorem eigenspace_totalNumberOperator (N : ℕ) :
    Module.End.eigenspace (totalNumberOperator (Mode := Mode)) (N : ℂ) =
      LinearMap.range (Finsupp.fiberProjection (R := ℂ)
        (fun n : Occupation Mode => particleNumber n) N) :=
  Finsupp.eigenspace_diagonalOperator_eq_range_fiberProjection
    particleNumber (fun k : ℕ => (k : ℂ)) Nat.cast_injective N

/-- **The free Hamiltonian's real occupation energy**, `E(n) := Σᵢ∈n ε(i)`.
This is the canonical eigenvalue function shared by the algebraic Hamiltonian, imaginary-time
evolution, Gibbs constructions, and completed-space realization. -/
noncomputable def fermionEnergy (ε : Mode → ℝ) (n : Occupation Mode) : ℝ :=
  Common.occupationEnergy ε n

/-- Each occupied fermionic mode contributes its one-particle energy exactly once. -/
theorem fermionEnergy_eq_sum (ε : Mode → ℝ) (n : Occupation Mode) :
    fermionEnergy ε n = ∑ i ∈ n, ε i := by
  refine Finset.sum_congr (s₂ := n) rfl fun i hi => ?_
  simp [occupation_indicator, hi]

section OccupationUpdate

variable [DecidableEq Mode]

/-- Occupying an empty mode adds `ε i` to the configuration energy, with no sign restriction. -/
theorem fermionEnergy_insertOccupation_of_not_mem {ε : Mode → ℝ} {i : Mode}
    {n : Occupation Mode} (h : i ∉ n) :
    fermionEnergy ε (insertOccupation i n) = fermionEnergy ε n + ε i := by
  rw [fermionEnergy_eq_sum, fermionEnergy_eq_sum, insertOccupation, Finset.sum_insert h, add_comm]

/-- Vacating an occupied mode subtracts `ε i` from the configuration energy. -/
theorem fermionEnergy_removeOccupation_of_mem {ε : Mode → ℝ} {i : Mode}
    {n : Occupation Mode} (h : i ∈ n) :
    fermionEnergy ε (removeOccupation i n) = fermionEnergy ε n - ε i := by
  apply eq_sub_iff_add_eq.mpr
  rw [← fermionEnergy_insertOccupation_of_not_mem (by simp [removeOccupation])]
  simp [insertOccupation, removeOccupation, Finset.insert_erase h]

/-- The change from the toggled occupation to the original one is `+ε i` when
the original occupation contains `i`, and `−ε i` otherwise. This is the
occupation-basis energy gap underlying the two commutator signs in
Dereziński, §5.7, Theorem 18(2,4). No order or sign on the dispersion is needed. -/
theorem fermionEnergy_eq_toggleOccupation_add (ε : Mode → ℝ) (i : Mode) (n : Occupation Mode) :
    fermionEnergy ε n = fermionEnergy ε (toggleOccupation i n) + (if i ∈ n then ε i else -ε i) := by
  by_cases hi : i ∈ n
  · simp [hi, fermionEnergy_removeOccupation_of_mem hi]
  · simp [hi, fermionEnergy_insertOccupation_of_not_mem hi]

end OccupationUpdate

/-- **The free (non-interacting) Hamiltonian** for a dispersion `ε : Mode → ℝ`,
`H₀ := Σᵢ ε(i) Nᵢ` — the `Finsupp.diagonalOperator` with eigenvalue `fermionEnergy ε n` at each
occupation state `n`. -/
noncomputable def freeHamiltonian (ε : Mode → ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator fun n : Occupation Mode => (fermionEnergy ε n : ℂ)

theorem freeHamiltonian_basisState (ε : Mode → ℝ) (n : Occupation Mode) :
    freeHamiltonian ε (basisState n) = (fermionEnergy ε n : ℂ) • basisState n :=
  Finsupp.diagonalOperator_single _ n

/-- Occupation-diagonal density-density term `∑ᵢⱼ Vᵢⱼ Nᵢ Nⱼ` over ordered mode pairs,
including equal modes, with no factor of one half. Off-diagonal pairs contribute
`Vᵢⱼ + Vⱼᵢ`; `Vᵢᵢ Nᵢ` is a one-body term because `Nᵢ² = Nᵢ`. For the on-site term of
Hubbard (1963), Eq. (10), use different spin modes at the same site with
`V↑↓ = V↓↑ = U/2`, not an equal-mode entry. This is diagonal in occupations;
it does not model the general four-index interaction of Eq. (6). -/
noncomputable def densityDensityInteractionHamiltonian (V : Mode → Mode → ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator fun n : Occupation Mode => (∑ i ∈ n, ∑ j ∈ n, (V i j : ℂ))

theorem densityDensityInteractionHamiltonian_basisState (V : Mode → Mode → ℝ) (n : Occupation Mode) :
    densityDensityInteractionHamiltonian V (basisState n) =
      (∑ i ∈ n, ∑ j ∈ n, (V i j : ℂ)) • basisState n :=
  Finsupp.diagonalOperator_single _ n

end Fermionic
end SecondQuantization
