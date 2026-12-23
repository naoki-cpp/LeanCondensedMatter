import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.Transport.FiniteConductivityTable

set_option linter.style.header false

/-!
# Exact two-momentum transverse spin response

Sample `p = (0,0),(0,1)` at unit mass, Rashba velocity, charge and spin scale, without
exchange. The lower orbital of the second sample is occupied. The two coincident energies
at the first sample remain separate. Work in an explicit spin basis rather than choosing
vectors from the spectral theorem. This finite, clean conventional-current calculation sets
the contact to zero; it does not take a zero-width, continuum or thermodynamic limit.
-/

namespace QuantumTheory.Models.RashbaExchange.TwoMomentumBenchmark

open QuantumTheory.LinearResponse InternalSpace

noncomputable section

private abbrev params : HamiltonianParameters := ⟨1, 1, 0⟩
private def py (k : Fin 2) : ℝ := if k = 0 then 0 else 1

/-- Columns are the spin basis at zero momentum and the ordered lower/upper `σₓ`
eigenvectors at nonzero momentum. We leave the latter unnormalized to keep exact
rational arithmetic: the two squared norms in that block are both two. -/
private def frame (k : Fin 2) : PauliMatrix :=
  if k = 0 then 1 else !![1, 1; -1, 1]

private def normSq (k : Fin 2) : ℝ := if k = 0 then 1 else 2

private def energy (k b : Fin 2) : ℝ :=
  if k = 0 then 0 else if b = 0 then -(1 / 2) else 3 / 2

/-- Orthogonal equal-norm columns and diagonalization of the *model Hamiltonian*,
including the scalar kinetic energy shift. -/
private theorem frame_spectral (k : Fin 2) :
    (frame k).conjTranspose * frame k = (normSq k : ℂ) • (1 : PauliMatrix) ∧
    hamiltonian params 0 (py k) * frame k =
      frame k * Matrix.diagonal (fun b => (energy k b : ℂ)) := by
  constructor <;> ext i j <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [frame, normSq, energy, hamiltonian, kineticEnergy, py, params,
      pauliCombination_eq_components, rashbaPauliCoefficients, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Matrix.diagonal, Matrix.one_apply, Fin.sum_univ_two]

/-- In each block this is exactly conjugation by its normalized eigenframe. -/
private def inFrame (k : Fin 2) (M : PauliMatrix) : PauliMatrix :=
  ((normSq k : ℂ)⁻¹) • ((frame k).conjTranspose * M * frame k)

private def measured (k : Fin 2) : PauliMatrix :=
  ConservationLaw.conventionalCurrent (velocityOperator params 1 0 (py k)) ((1 / 2 : ℂ) • pauliZ)

private def source (k : Fin 2) : PauliMatrix := velocityOperator params 0 0 (py k)

private def entry (M : Fin 2 → PauliMatrix) (i j : Fin 2 × Fin 2) : ℂ :=
  if i.1 = j.1 then inFrame i.1 (M i.1) i.2 j.2 else 0

/-- Four spectral orbitals, one occupied. Measured and source entries use the actual
velocity vertices in the same basis that diagonalizes the Hamiltonian. -/
def table : FiniteLehmannTable (Fin 2 × Fin 2) where
  energy i := energy i.1 i.2
  probability i := if i = (1, 0) then 1 else 0
  matrixA := entry measured
  matrixB := entry source

/-- Each momentum block of the table is supported by an actual orthogonal eigenframe
of the sampled Hamiltonian. Both columns in a block have the same positive squared
norm `c`, so the two current tables use precisely the normalized matrix elements. -/
theorem table_eigenframe (k : Fin 2) :
    let p : ℝ := if k = 0 then 0 else 1
    let h : HamiltonianParameters := ⟨1, 1, 0⟩
    ∃ (S : PauliMatrix) (c : ℝ), 0 < c ∧
      S.conjTranspose * S = (c : ℂ) • 1 ∧
      hamiltonian h 0 p * S = S * Matrix.diagonal (fun b => (table.energy (k, b) : ℂ)) ∧
      (∀ a b, table.matrixA (k, a) (k, b) =
        ((c : ℂ)⁻¹ • (S.conjTranspose * ConservationLaw.conventionalCurrent
          (velocityOperator h 1 0 p) ((1 / 2 : ℂ) • pauliZ) * S)) a b) ∧
      (∀ a b, table.matrixB (k, a) (k, b) =
        ((c : ℂ)⁻¹ • (S.conjTranspose * velocityOperator h 0 0 p * S)) a b) := by
  refine ⟨frame k, normSq k, ?_, (frame_spectral k).1, (frame_spectral k).2, ?_, ?_⟩
  · fin_cases k <;> norm_num [normSq]
  all_goals intro a b; simp only [table, entry, ite_true]; rfl

private theorem measured_entry (k : Fin 2) :
    inFrame k (measured k) = if k = 0 then 0 else (1 / 2 : ℂ) • pauliX := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [inFrame, measured, ConservationLaw.conventionalCurrent,
      LinearMap.symmetrizedProduct_eq, velocityOperator, py, params, frame, normSq,
      pauliX, pauliZ, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]

private theorem source_entry (k : Fin 2) : inFrame k (source k) = -pauliY := by
  ext i j
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    norm_num [inFrame, source, velocityOperator, py, params, frame, normSq,
      pauliY, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring

/-- Only the two oppositely ordered transitions at nonzero momentum contribute.
The source sign is that of unit signed charge. Division is totalized at a pole;
a pole value in this identity is not a physical limit. -/
theorem spectralResponse (z : ℂ) :
    finiteLehmannTableComplexEnergyResponse table z =
      (Complex.I / 2) / (-2 + z) + (Complex.I / 2) / (2 + z) := by
  classical
  simp [finiteLehmannTableComplexEnergyResponse, FiniteLehmannTable.transitionNumerator,
    table, entry, measured_entry, source_entry, energy, Fintype.sum_prod_type,
    Fin.sum_univ_two, pauliX, pauliY]
  ring

/-- At `ω = η = ℏ = V = 1`, the retarded response and its electric-field
normalization are nonzero. No contact or multiplicity factor is added. -/
theorem response_at_unit_rate :
    finiteLehmannTableResponse 1 1 1 table = (3 - Complex.I) / 10 ∧
      Transport.finiteConductivityTableValue ⟨1, by norm_num⟩ 1 1 1 ⟨table, 0⟩ =
        -(2 + Complex.I) / 10 := by
  simp only [Transport.finiteConductivityTableValue, Transport.finiteVolumeConductivityFromVectorPotential,
    Transport.finiteVolumeConductivityNormalization, Transport.adiabaticElectricFieldFactor,
    add_zero, Complex.ofReal_one, one_mul, mul_one, ← div_eq_mul_inv]
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ one_ne_zero, spectralResponse]
  norm_num [Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

end
end QuantumTheory.Models.RashbaExchange.TwoMomentumBenchmark
