import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable

set_option linter.style.header false

/-!
# Clean Rashba response on a finite line of momenta

For momenta `(0,p)` and zero exchange the two fixed spin-x states diagonalize
every sampled Hamiltonian. The labels denote spin, not energy order: they do not
switch at a negative momentum or at a crossing. The measured vertex is the
conventional y current of z spin, and the source is the signed x charge current.
Only vertical interband transitions enter the finite Lehmann sum. No continuum
density of states, scattering, volume factor, or observable contact is included.
-/

namespace QuantumTheory.Models.RashbaExchange.CollinearGrid

open QuantumTheory.LinearResponse InternalSpace

noncomputable section

private def frame : PauliMatrix := !![1, 1; -1, 1]

private def inFrame (M : PauliMatrix) : PauliMatrix :=
  (1 / 2 : ℂ) • (frame.conjTranspose * M * frame)

private def energy (m α p : ℝ) (s : Fin 2) : ℝ :=
  kineticEnergy ⟨m, α, 0⟩ 0 p + if s = 0 then -(α * p) else α * p

private def measured (m α p h : ℝ) : PauliMatrix :=
  ConservationLaw.conventionalCurrent (velocityOperator ⟨m, α, 0⟩ 1 0 p)
    ((h / 2 : ℂ) • pauliZ)

private def source (m α p q : ℝ) : PauliMatrix :=
  (q : ℂ) • velocityOperator ⟨m, α, 0⟩ 0 0 p

private theorem measured_entry (m α p h : ℝ) :
    inFrame (measured m α p h) = ((p / m * h / 2 : ℝ) : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inFrame, measured, ConservationLaw.conventionalCurrent,
      LinearMap.symmetrizedProduct_eq, velocityOperator, frame, pauliX, pauliZ,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring

private theorem source_entry (m α p q : ℝ) :
    inFrame (source m α p q) = -((q * α : ℝ) : ℂ) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inFrame, source, velocityOperator, frame, pauliY,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring

variable {κ : Type*} [DecidableEq κ]

private def entry (M : κ → PauliMatrix) (i j : κ × Fin 2) : ℂ :=
  if i.1 = j.1 then inFrame (M i.1) i.2 j.2 else 0

/-- The one-particle spectral table for fixed spin-x populations. Physical occupations
must be chosen by the caller (nonnegative and of total mass one for a density matrix).
Physical mass is positive; real mass in this algebraic formula uses totalized division. -/
def table (m α q h : ℝ) (p : κ → ℝ) (f : κ × Fin 2 → ℝ) : FiniteLehmannTable (κ × Fin 2) where
  energy i := energy m α (p i.1) i.2
  probability := f
  matrixA := entry fun k => measured m α (p k) h
  matrixB := entry fun k => source m α (p k) q

/-- The actual sampled Hamiltonian and both physical vertices use one orthogonal
frame, including at degeneracy. The factor of two is each column's squared norm. -/
theorem table_eigenframe (m α q h : ℝ) (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (k : κ) :
    let t := table m α q h p f
    ∃ S : PauliMatrix, S.conjTranspose * S = (2 : ℂ) • 1 ∧
      hamiltonian ⟨m, α, 0⟩ 0 (p k) * S =
        S * Matrix.diagonal (fun b => (t.energy (k, b) : ℂ)) ∧
      (∀ a b, t.matrixA (k, a) (k, b) =
        ((1 / 2 : ℂ) • (S.conjTranspose * ConservationLaw.conventionalCurrent
          (velocityOperator ⟨m, α, 0⟩ 1 0 (p k)) ((h / 2 : ℂ) • pauliZ) * S)) a b) ∧
      (∀ a b, t.matrixB (k, a) (k, b) =
        ((1 / 2 : ℂ) • (S.conjTranspose * ((q : ℂ) • velocityOperator ⟨m, α, 0⟩ 0 0 (p k)) * S)) a b) := by
  refine ⟨frame, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [frame, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [table, frame, energy, hamiltonian, pauliCombination_eq_components, rashbaPauliCoefficients,
        pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal, Fin.sum_univ_two]; ring
  all_goals intro a b; simp only [table, entry, ite_true]; rfl

/-- Each momentum contributes two ordered poles with the *same* residue. It vanishes
at equal spin populations, zero momentum, zero charge, or zero Rashba coupling. The
identity is algebraic at a pole; a retarded response uses positive imaginary part. -/
theorem spectralResponse [Fintype κ] (m α q h : ℝ) (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (z : ℂ) :
    finiteLehmannTableComplexEnergyResponse (table m α q h p f) z =
      ∑ k, let r := Complex.I * (((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α / 2 : ℝ) : ℂ)
           let g := ((2 * α * p k : ℝ) : ℂ)
           r / (-g + z) + r / (g + z) := by
  classical
  let t := table m α q h p f
  let term (i j : κ × Fin 2) :=
    t.transitionNumerator i j / (((t.energy i - t.energy j : ℝ) : ℂ) + z)
  change (∑ ij : (κ × Fin 2) × (κ × Fin 2), term ij.1 ij.2) = _
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  trans ∑ a : Fin 2, ∑ b : Fin 2, term (k, a) (k, b)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_eq_single k
    · intro l _ hl
      simp [term, t, FiniteLehmannTable.transitionNumerator, table, entry, hl]
    · simp
  · simp [term, t, FiniteLehmannTable.transitionNumerator, table, entry, measured_entry,
      source_entry, energy, Fin.sum_univ_two, pauliX, pauliY]
    ring

end
end QuantumTheory.Models.RashbaExchange.CollinearGrid
