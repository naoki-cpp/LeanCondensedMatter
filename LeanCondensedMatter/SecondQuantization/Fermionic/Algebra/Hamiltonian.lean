import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Occupation

set_option linter.style.header false

/-!
# Fermionic occupation-diagonal operators

The single-mode and total-number operators, free, and density-density interaction Hamiltonians are defined as
`Finsupp.diagonalOperator`s whose eigenvalues are occupation-dependent scalars. Since each
`n : Occupation Mode := Finset Mode` is finite regardless of whether `Mode` is, the defining sums
run over `n` (or `n × n`), not over all of `Mode`; none of the three definitions therefore needs
`[Fintype Mode]`.

These are algebraic, basis-diagonal operators on `OccupationFock Mode`. Self-adjointness, spectral
theory, completed-space realizations, and general non-diagonal quartic interactions are separate
concerns.
-/

namespace SecondQuantization
namespace Fermionic

variable {Mode : Type*}

/-! ## Single-mode occupation projector -/

section NumberOperator

variable [DecidableEq Mode]

/-- The single-mode number operator is the diagonal projector onto occupations containing `i`. -/
noncomputable def numberOperator (i : Mode) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator (fun n : Occupation Mode => if i ∈ n then (1 : ℂ) else 0)

/-- Occupation-basis vectors have number eigenvalue zero or one. -/
theorem numberOperator_basisState (i : Mode) (n : Occupation Mode) :
    numberOperator i (basisState n) = if i ∈ n then basisState n else 0 := by
  change Finsupp.diagonalOperator _ (Common.basisState n) = _
  rw [Finsupp.diagonalOperator_single]
  by_cases hi : i ∈ n <;> simp [hi, basisState]

/-- **`Nᵢ` is idempotent**: its diagonal occupation eigenvalues are zero or one. -/
theorem numberOperator_comp_self (i : Mode) :
    numberOperator i * numberOperator i = numberOperator i := by
  simp only [numberOperator, ← map_mul]
  congr 1
  funext n
  by_cases hi : i ∈ n <;> simp [hi]

end NumberOperator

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
        (fun n : Occupation Mode => particleNumber n) N) := by
  exact Finsupp.eigenspace_diagonalOperator_eq_range_fiberProjection
    (fun n : Occupation Mode => particleNumber n) (fun k : ℕ => (k : ℂ))
    (fun {m k} h => by
      change (m : ℂ) = (k : ℂ) at h
      exact_mod_cast h) N

/-- **The free Hamiltonian's real occupation energy**, `E(n) := Σᵢ∈n ε(i)`.
This is the canonical eigenvalue function shared by the algebraic Hamiltonian, imaginary-time
evolution, Gibbs constructions, and completed-space realization. -/
noncomputable def fermionEnergy (ε : Mode → ℝ) (n : Occupation Mode) : ℝ :=
  Common.occupationEnergy ε n

/-- Fermionic free energy is the sum over the occupied mode set. -/
theorem fermionEnergy_eq_sum (ε : Mode → ℝ) (n : Occupation Mode) :
    fermionEnergy ε n = ∑ i ∈ n, ε i := by
  classical
  change (∑ i ∈ n, ((if i ∈ n then (1 : ℕ) else 0 : ℕ) : ℝ) * ε i) =
    ∑ i ∈ n, ε i
  apply Finset.sum_congr rfl
  intro i hi
  simp [hi]

section OccupationUpdate

variable [DecidableEq Mode]

/-- Inserting an unoccupied mode raises the free energy by that mode's one-particle energy. -/
theorem fermionEnergy_insertOccupation_of_not_mem {ε : Mode → ℝ} {i : Mode}
    {n : Occupation Mode} (h : i ∉ n) :
    fermionEnergy ε (insertOccupation i n) = fermionEnergy ε n + ε i := by
  rw [fermionEnergy_eq_sum, fermionEnergy_eq_sum]
  unfold insertOccupation
  rw [Finset.sum_insert h, add_comm]

/-- Removing an occupied mode lowers the free energy by that mode's one-particle energy. -/
theorem fermionEnergy_removeOccupation_of_mem {ε : Mode → ℝ} {i : Mode}
    {n : Occupation Mode} (h : i ∈ n) :
    fermionEnergy ε (removeOccupation i n) = fermionEnergy ε n - ε i := by
  rw [fermionEnergy_eq_sum, fermionEnergy_eq_sum]
  unfold removeOccupation
  have hsum : ε i + ∑ x ∈ n.erase i, ε x = ∑ x ∈ n, ε x :=
    Finset.add_sum_erase n ε h
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using hsum)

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

/-- **A density-density interaction Hamiltonian** for a coupling `V : Mode → Mode → ℝ`,
`H_int := Σᵢⱼ V(i,j) Nᵢ Nⱼ` — the `Finsupp.diagonalOperator` with eigenvalue `Σᵢ∈n Σⱼ∈n V(i,j)` at
each occupation state `n`, matching `Nᵢ Nⱼ`'s eigenvalue `[i ∈ n] · [j ∈ n]` on occupation numbers.

**Summation convention, fixed explicitly since it is not forced by the physics alone:** the sum
runs over *every* ordered pair `(i, j) : Mode × Mode`, including `i = j` (contributing `V(i,i) Nᵢ`,
since `Nᵢ² = Nᵢ` on occupation numbers), with **no `1/2` prefactor** and **no assumption that `V`
is symmetric**. Consequently, for symmetric `V` this double-counts each unordered pair `{i, j}`
with `i ≠ j` (contributing `V(i,j) + V(j,i) = 2V(i,j)`) relative to the more common physics
convention `H_int = ½ Σᵢⱼ V(i,j) Nᵢ Nⱼ` (summed the same way) or `Σ_{i<j} V(i,j) Nᵢ Nⱼ`. Callers
building a specific physical model must choose `V` (and, if matching a `½ Σ` convention, halve it)
accordingly — this file makes no claim about which convention `V` follows.

This interaction is diagonal in the occupation-number basis (as `interactionHamiltonian_basisState`
shows) and hence commutes with `freeHamiltonian` and `numberOperator`. It therefore represents a
restricted density-density interaction rather than a general quartic operator
`Σᵢⱼₖₗ V(i,j,k,l) cᵢ† cⱼ† cₖ cₗ`. -/
noncomputable def interactionHamiltonian (V : Mode → Mode → ℝ) :
    OccupationFock Mode →ₗ[ℂ] OccupationFock Mode :=
  Finsupp.diagonalOperator fun n : Occupation Mode => (∑ i ∈ n, ∑ j ∈ n, (V i j : ℂ))

theorem interactionHamiltonian_basisState (V : Mode → Mode → ℝ) (n : Occupation Mode) :
    interactionHamiltonian V (basisState n) =
      (∑ i ∈ n, ∑ j ∈ n, (V i j : ℂ)) • basisState n :=
  Finsupp.diagonalOperator_single _ n

end Fermionic
end SecondQuantization
