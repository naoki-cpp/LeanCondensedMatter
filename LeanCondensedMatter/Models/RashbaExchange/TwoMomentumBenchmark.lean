import LeanCondensedMatter.Models.RashbaExchange.CollinearGrid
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

private def py (k : Fin 2) : ℝ := if k = 0 then 0 else 1
private def occupation (i : Fin 2 × Fin 2) : ℝ := if i = (1, 0) then 1 else 0

/-- The lower spin-x orbital of the positive-momentum sample is occupied. -/
def table : FiniteLehmannTable (Fin 2 × Fin 2) :=
  CollinearGrid.table 1 1 1 1 py occupation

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
  obtain ⟨S, hS, hH, hJ, hB⟩ := CollinearGrid.table_eigenframe 1 1 1 1 py occupation k
  refine ⟨S, 2, by norm_num, ?_, ?_, ?_, ?_⟩
  · simpa using hS
  · exact hH
  · simpa [table, py, one_div] using hJ
  · simpa [table, py, one_div] using hB

/-- Only the two oppositely ordered transitions at nonzero momentum contribute.
The source sign is that of unit signed charge. Division is totalized at a pole;
a pole value in this identity is not a physical limit. -/
theorem spectralResponse (z : ℂ) :
    finiteLehmannTableComplexEnergyResponse table z =
      (Complex.I / 2) / (-2 + z) + (Complex.I / 2) / (2 + z) := by
  rw [table, CollinearGrid.spectralResponse]
  norm_num [py, occupation, Fin.sum_univ_two]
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

/-- With the same sample and occupation, the clean response at zero drive frequency
is real at every positive switching rate. Its limit is not the totalized value at
simultaneously zero frequency and zero switching. -/
theorem zero_frequency_conductivity (η : ℝ) (hη : 0 < η) :
    Transport.finiteConductivityTableValue ⟨1, by norm_num⟩ 1 0 η ⟨table, 0⟩ =
      ((-1 / (4 + η ^ 2) : ℝ) : ℂ) := by
  rw [table, CollinearGrid.conductivity_zero_frequency _ _ _ _ _ _ _ _ _ (by norm_num) hη]
  norm_num [py, occupation, Fin.sum_univ_two]

open Filter Topology in
/-- Positive switching tends to zero at fixed zero driving frequency. -/
theorem tendsto_zero_frequency_conductivity :
    Tendsto (fun η : ℝ =>
      Transport.finiteConductivityTableValue ⟨1, by norm_num⟩ 1 0 η ⟨table, 0⟩)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 4 : ℂ)) := by
  have ht := CollinearGrid.tendsto_conductivity_zero_frequency
    ⟨1, by norm_num⟩ 1 1 1 1 1 py occupation (by norm_num)
  norm_num [table, py, occupation, Fin.sum_univ_two] at ht ⊢
  exact ht

end
end QuantumTheory.Models.RashbaExchange.TwoMomentumBenchmark
