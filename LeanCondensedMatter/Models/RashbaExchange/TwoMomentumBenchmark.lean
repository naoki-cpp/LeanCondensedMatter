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
    let h : HamiltonianParameters := ⟨1, 1, 0, one_ne_zero⟩
    ∃ (S : PauliMatrix) (c : ℝ) (hc : 0 < c),
      have _hc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
      S.conjTranspose * S = (c : ℂ) • 1 ∧
      hamiltonian h 0 p * S = S * Matrix.diagonal (fun b => (table.energy (k, b) : ℂ)) ∧
      (∀ a b, table.matrixA (k, a) (k, b) =
        ((c : ℂ)⁻¹ • (S.conjTranspose * ConservationLaw.conventionalCurrent
          (velocityOperator h 1 0 p) ((1 / 2 : ℂ) • pauliZ) * S)) a b) ∧
      (∀ a b, table.matrixB (k, a) (k, b) =
        ((c : ℂ)⁻¹ • (S.conjTranspose * velocityOperator h 0 0 p * S)) a b) := by
  obtain ⟨S, hS, hH, hJ, hB⟩ := CollinearGrid.table_eigenframe 1 1 1 1 py occupation k
  refine ⟨S, 2, by norm_num, ?_⟩
  intro hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hS
  · exact hH
  · simpa [table, py, one_div] using hJ
  · simpa [table, py, one_div] using hB

private theorem regular_pair (z : ℂ)
    (hz : ∀ i j, ((table.energy i - table.energy j : ℝ) : ℂ) + z ≠ 0) :
    -2 + z ≠ 0 ∧ 2 + z ≠ 0 := by
  let e := kineticEnergy ⟨1, 1, 0, one_ne_zero⟩ 0 1
  have hm := hz (1, 0) (1, 1)
  have hp := hz (1, 1) (1, 0)
  change ((e + -(1 * 1) - (e + 1 * 1) : ℝ) : ℂ) + z ≠ 0 at hm
  change ((e + 1 * 1 - (e + -(1 * 1)) : ℝ) : ℂ) + z ≠ 0 at hp
  rw [show e + -(1 * 1) - (e + 1 * 1) = -2 by ring] at hm
  rw [show e + 1 * 1 - (e + -(1 * 1)) = 2 by ring] at hp
  simpa using And.intro hm hp

/-- Only the two oppositely ordered transitions at nonzero momentum contribute.
The source sign is that of unit signed charge. The complex energy lies
outside the finite transition spectrum. -/
theorem spectralResponse (z : ℂ)
    (hz : ∀ i j, ((table.energy i - table.energy j : ℝ) : ℂ) + z ≠ 0) :
    finiteLehmannTableComplexEnergyResponse table z =
      have _hm := (regular_pair z hz).1
      have _hp := (regular_pair z hz).2
      (Complex.I / 2) / (-2 + z) + (Complex.I / 2) / (2 + z) := by
  obtain ⟨hm, hp⟩ := regular_pair z hz
  have hz0 : z ≠ 0 := by simpa using hz (0, 0) (0, 0)
  have _hminus (k : Fin 2) : -((2 * 1 * py k : ℝ) : ℂ) + z ≠ 0 := by
    fin_cases k <;> norm_num [py, hz0, hm]
  have _hplus (k : Fin 2) : ((2 * 1 * py k : ℝ) : ℂ) + z ≠ 0 := by
    fin_cases k <;> norm_num [py, hz0, hp]
  rw [table, CollinearGrid.spectralResponse 1 1 1 1 py occupation z hz]
  have _hm0 : -(0 : ℂ) + z ≠ 0 := by simpa using hz0
  have _hp0 : (0 : ℂ) + z ≠ 0 := by simpa using hz0
  have g0 : ((2 * 1 * py 0 : ℝ) : ℂ) = 0 := by norm_num [py]
  have g1 : ((2 * 1 * py 1 : ℝ) : ℂ) = 2 := by norm_num [py]
  simp only [Fin.sum_univ_two, g0, g1]
  norm_num [py, occupation]
  rw [show Complex.I * (1 / 2) = Complex.I / 2 by ring]

/-- At `ω = η = ℏ = V = 1`, the retarded response and its electric-field
normalization are nonzero. No contact or multiplicity factor is added. -/
theorem response_at_unit_rate :
    finiteLehmannTableResponse 1 1 1 table = (3 - Complex.I) / 10 ∧
      Transport.finiteConductivityTableValue ⟨1, by norm_num⟩ 1 1 1 (Or.inr one_ne_zero) ⟨table, 0⟩ =
        -(2 + Complex.I) / 10 := by
  have hz (i j) : ((table.energy i - table.energy j : ℝ) : ℂ) + (1 + Complex.I) ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  obtain ⟨_hminus, _hplus⟩ := regular_pair _ hz
  have _hm : -1 + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  have _hp : 3 + Complex.I ≠ 0 := by
    intro h
    simpa using congrArg Complex.im h
  simp only [Transport.finiteConductivityTableValue, Transport.finiteVolumeConductivityFromVectorPotential,
    Transport.finiteVolumeConductivityNormalization, Transport.adiabaticElectricFieldFactor,
    add_zero, Complex.ofReal_one, one_mul, mul_one, ← div_eq_mul_inv]
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ one_ne_zero]
  simp only [Complex.ofReal_one, mul_one]
  rw [spectralResponse _ hz]
  norm_num [Complex.ext_iff, Complex.div_re, Complex.div_im, Complex.normSq_apply]

/-- With the same sample and occupation, the clean response at zero drive frequency
is real at every positive switching rate. The right-hand limit uses only those rates. -/
theorem zero_frequency_conductivity (η : ℝ) (hη : 0 < η) :
    Transport.finiteConductivityTableValue ⟨1, by norm_num⟩ 1 0 η (Or.inr hη.ne') ⟨table, 0⟩ =
      ((-1 / (4 + η ^ 2) : ℝ) : ℂ) := by
  rw [table, CollinearGrid.conductivity_zero_frequency _ 1 1 1 1 1 η py occupation (by norm_num) hη]
  rw [← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  have p₀ : py 0 = 0 := by norm_num [py]
  have p₁ : py 1 = 1 := by norm_num [py]
  simp only [Fin.sum_univ_two, p₀, p₁]
  norm_num [occupation]

open Filter Topology in
/-- Positive switching tends to zero at fixed zero driving frequency. -/
theorem tendsto_zero_frequency_conductivity :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      Transport.finiteConductivityTableValue ⟨1, by norm_num⟩ 1 0 η.1 (Or.inr (ne_of_gt η.2))
        ⟨table, 0⟩)
      (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds (-1 / 4 : ℂ)) := by
  have _hd (η : ℝ) : ((4 + η ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : ContinuousAt (fun η : ℝ => ((-1 / (4 + η ^ 2) : ℝ) : ℂ)) 0 := by
    fun_prop (disch := norm_num)
  have ht : Tendsto (fun η : ℝ => ((-1 / (4 + η ^ 2) : ℝ) : ℂ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1 / 4 : ℂ)) := by
    simpa using hc.continuousWithinAt (s := Set.Ioi 0) |>.tendsto
  exact (ht.comp tendsto_comap).congr'
    (Eventually.of_forall fun η => (zero_frequency_conductivity η.1 η.2).symm)

end
end QuantumTheory.Models.RashbaExchange.TwoMomentumBenchmark
