import LeanCondensedMatter.Models.RashbaExchange.HelicityGrid
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable

import LeanCondensedMatter.Transport.FiniteConductivityTable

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

/-- If the lower helicity has the fixed spin-x label 0 at every sampled
momentum, the line and two-dimensional spectral calculations agree without
relabeling occupations. For negative αp the two labels are interchanged. -/
theorem spectralResponse_eq_helicity_of_pos [Fintype κ] (m α q h : ℝ) (p : κ → ℝ)
    (f : κ × Fin 2 → ℝ) (hp : ∀ k, 0 < α * p k) (z : ℂ) :
    finiteLehmannTableComplexEnergyResponse (table m α q h p f) z =
      finiteLehmannTableComplexEnergyResponse
        (HelicityGrid.table m α q h (fun k => (0, p k)) f) z := by
  have hE (k : κ) : spinOrbitEnergy ⟨m, α, 0⟩ 0 (p k) = α * p k := by
    unfold spinOrbitEnergy spinOrbitEnergySq
    rw [show α ^ 2 * (0 ^ 2 + p k ^ 2) + 0 ^ 2 = (α * p k) ^ 2 by ring,
      Real.sqrt_sq (hp k).le]
  rw [spectralResponse, HelicityGrid.spectralResponse m α q h (fun k => (0, p k)) f
    (fun k => (hE k).symm ▸ (hp k).ne') z]
  apply Finset.sum_congr rfl
  intro k _
  simp only [hE, div_self (hp k).ne', mul_one]
  push_cast
  ring

open Filter Topology

/-- Exact zero-frequency conductivity at positive switching rate. Combining the two
ordered poles cancels the electric-field factor. The remaining denominator is the
sum of squared band separation and squared switching energy. -/
theorem conductivity_zero_frequency [Fintype κ] (V : Transport.PositiveVolume)
    (m α q h hbar η : ℝ) (p : κ → ℝ) (f : κ × Fin 2 → ℝ)
    (hh : 0 < hbar) (hη : 0 < η) :
    Transport.finiteConductivityTableValue V hbar 0 η ⟨table m α q h p f, 0⟩ =
      ∑ k, ((-hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) /
        (V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2)) : ℝ) : ℂ) := by
  rw [Transport.finiteConductivityTableValue, add_zero,
    finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ hh.ne', spectralResponse]
  simp only [Complex.ofReal_zero, mul_zero, zero_add,
    Transport.finiteVolumeConductivityFromVectorPotential, Finset.sum_mul,
    Transport.finiteVolumeConductivityNormalization, Transport.adiabaticElectricFieldFactor,
    add_zero]
  apply Finset.sum_congr rfl
  intro k _
  let g : ℝ := 2 * α * p k
  let c : ℝ := (f (k, 0) - f (k, 1)) * (p k / m) * h * q * α
  change (Complex.I * ((c / 2 : ℝ) : ℂ) /
    (-(g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) +
    Complex.I * ((c / 2 : ℝ) : ℂ) /
    ((g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))) *
    ((V.volume : ℂ) * -(η : ℂ))⁻¹ =
    ((-hbar * c / (V.volume * (g ^ 2 + (hbar * η) ^ 2)) : ℝ) : ℂ)
  have hm : -(g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)) ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    simp [Complex.mul_im] at hi
    exact hi.elim hh.ne' hη.ne'
  have hp : (g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)) ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    simp [Complex.mul_im] at hi
    exact hi.elim hh.ne' hη.ne'
  have he : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  rw [div_add_div _ _ hm hp]
  have hprod : (-(g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) *
      ((g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) =
        -((g : ℂ) ^ 2 + ((hbar : ℂ) * (η : ℂ)) ^ 2) := by
    linear_combination ((hbar : ℂ) * (η : ℂ)) ^ 2 * Complex.I_sq
  rw [hprod]
  have hnum : Complex.I * ((c / 2 : ℝ) : ℂ) *
        ((g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) +
      (-(g : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) *
        (Complex.I * ((c / 2 : ℝ) : ℂ)) =
      -((c : ℂ) * (hbar : ℂ) * (η : ℂ)) := by
    push_cast
    linear_combination ((c : ℂ) * (hbar : ℂ) * (η : ℂ)) * Complex.I_sq
  rw [hnum]
  push_cast
  simp only [neg_div, div_neg, neg_neg]
  rw [← div_eq_mul_inv, div_div]
  let D : ℂ := (g : ℂ) ^ 2 + ((hbar : ℂ) * (η : ℂ)) ^ 2
  change (c : ℂ) * (hbar : ℂ) * (η : ℂ) / (D * ((V.volume : ℂ) * -(η : ℂ))) =
    (-(hbar : ℂ) * (c : ℂ)) / ((V.volume : ℂ) * D)
  rw [show D * ((V.volume : ℂ) * -(η : ℂ)) =
    -(((V.volume : ℂ) * D) * (η : ℂ)) by ring, div_neg, mul_div_mul_right _ _ he]
  ring

/-- At fixed zero driving frequency the finite clean table has a complex limit as the
switching rate decreases to zero. An exactly degenerate block has zero residue and
contributes zero before and after the limit. This is not a thermodynamic or
disordered steady-state limit. -/
theorem tendsto_conductivity_zero_frequency [Fintype κ] (V : Transport.PositiveVolume)
    (m α q h hbar : ℝ) (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (hh : 0 < hbar) :
    Tendsto (fun η : ℝ =>
      Transport.finiteConductivityTableValue V hbar 0 η ⟨table m α q h p f, 0⟩)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ k, if 2 * α * p k = 0 then 0 else ((-hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) /
        (V.volume * (2 * α * p k) ^ 2) : ℝ) : ℂ))) := by
  let term (k : κ) (η : ℝ) : ℂ :=
    ((-hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) /
      (V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2)) : ℝ) : ℂ)
  refine (tendsto_finsetSum (f := term) _ (fun k _ => ?_)).congr' ?_
  · by_cases hg : 2 * α * p k = 0
    · rw [ite_eq_left hg]
      rcases mul_eq_zero.mp hg with hα | hp
      · have hα' : α = 0 := (mul_eq_zero.mp hα).resolve_left (by norm_num)
        simp [term, hα']
      · simp [term, hp]
    · rw [ite_eq_right hg]
      have hd : V.volume * (2 * α * p k) ^ 2 ≠ 0 :=
        mul_ne_zero V.volume_pos.ne' (pow_ne_zero _ hg)
      let den (η : ℝ) := V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2)
      have hden : ContinuousAt den 0 := by dsimp [den]; fun_prop
      have hd0 : den 0 ≠ 0 := by simpa [den] using hd
      have hn : ContinuousAt (fun _ : ℝ =>
          -hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α)) 0 :=
        continuousAt_const
      have hc : ContinuousAt (term k) 0 :=
        Complex.continuous_ofReal.continuousAt.comp (hn.div hden hd0)
      simpa only [term, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with η hη
    exact (conductivity_zero_frequency V m α q h hbar η p f hh hη).symm

end
end QuantumTheory.Models.RashbaExchange.CollinearGrid
