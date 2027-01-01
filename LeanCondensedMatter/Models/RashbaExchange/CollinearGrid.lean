import LeanCondensedMatter.Math.Analysis.Lorentzian.Kernel
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import LeanCondensedMatter.Models.RashbaExchange.HelicityGrid
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import LeanCondensedMatter.Transport.FiniteConductivityTable
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent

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

private def energy (m α p : ℝ) [NeZero m] (s : Fin 2) : ℝ :=
  kineticEnergy ⟨m, α, 0, NeZero.ne m⟩ 0 p + if s = 0 then -(α * p) else α * p

private def measured (m α p h : ℝ) [NeZero m] : PauliMatrix :=
  ConservationLaw.conventionalCurrent (velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 1 0 p)
    ((h / 2 : ℂ) • pauliZ)

private def source (m α p q : ℝ) [NeZero m] : PauliMatrix :=
  (q : ℂ) • velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 0 0 p

private theorem measured_entry (m α p h : ℝ) [NeZero m] :
    inFrame (measured m α p h) = ((p / m * h / 2 : ℝ) : ℂ) • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [inFrame, measured, ConservationLaw.conventionalCurrent,
      LinearMap.symmetrizedProduct_eq, velocityOperator, frame, pauliX, pauliZ,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] <;> ring

private theorem source_entry (m α p q : ℝ) [NeZero m] :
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
The effective mass may have either sign and must be nonzero. -/
def table (m α q h : ℝ) [NeZero m] (p : κ → ℝ) (f : κ × Fin 2 → ℝ) : FiniteLehmannTable (κ × Fin 2) where
  energy i := energy m α (p i.1) i.2
  probability := f
  matrixA := entry fun k => measured m α (p k) h
  matrixB := entry fun k => source m α (p k) q

/-- The actual sampled Hamiltonian and both physical vertices use one orthogonal
frame, including at degeneracy. The factor of two is each column's squared norm. -/
theorem table_eigenframe (m α q h : ℝ) [NeZero m] (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (k : κ) :
    let t := table m α q h p f
    ∃ S : PauliMatrix, S.conjTranspose * S = (2 : ℂ) • 1 ∧
      hamiltonian ⟨m, α, 0, NeZero.ne m⟩ 0 (p k) * S =
        S * Matrix.diagonal (fun b => (t.energy (k, b) : ℂ)) ∧
      (∀ a b, t.matrixA (k, a) (k, b) =
        ((1 / 2 : ℂ) • (S.conjTranspose * ConservationLaw.conventionalCurrent
          (velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 1 0 (p k)) ((h / 2 : ℂ) • pauliZ) * S)) a b) ∧
      (∀ a b, t.matrixB (k, a) (k, b) =
        ((1 / 2 : ℂ) • (S.conjTranspose * ((q : ℂ) • velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 0 0 (p k)) * S)) a b) := by
  refine ⟨frame, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [frame, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [table, frame, energy, hamiltonian, pauliCombination_eq_components, rashbaPauliCoefficients,
        pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal, Fin.sum_univ_two]; ring
  all_goals intro a b; simp only [table, entry, ite_true]; rfl

private theorem verticalGaps (m α q h : ℝ) [NeZero m] (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (z : ℂ) (k : κ) :
    let t := table m α q h p f
    let g := ((2 * α * p k : ℝ) : ℂ)
    ((t.energy (k, 0) - t.energy (k, 1) : ℝ) : ℂ) + z = -g + z ∧
      ((t.energy (k, 1) - t.energy (k, 0) : ℝ) : ℂ) + z = g + z := by
  dsimp only
  constructor <;> simp [table, energy] <;> ring

/-- Each momentum contributes two ordered poles with the *same* residue. It vanishes
at equal spin populations, zero momentum, zero charge, or zero Rashba coupling. The
resolvent is evaluated off the finite transition spectrum. -/
theorem spectralResponse [Fintype κ] (m α q h : ℝ) [NeZero m] (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (z : ℂ)
    (hz : ∀ i j, ((((table m α q h p f).energy i - (table m α q h p f).energy j : ℝ) : ℂ) + z) ≠ 0) :
    finiteLehmannTableComplexEnergyResponse (table m α q h p f) z =
      ∑ k, let r := Complex.I * (((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α / 2 : ℝ) : ℂ)
           let g := ((2 * α * p k : ℝ) : ℂ)
           have _hm := (verticalGaps m α q h p f z k).1.symm.trans_ne (hz (k, 0) (k, 1))
           have _hp := (verticalGaps m α q h p f z k).2.symm.trans_ne (hz (k, 1) (k, 0))
           r / (-g + z) + r / (g + z) := by
  classical
  have _hm (k : κ) : -((2 * α * p k : ℝ) : ℂ) + z ≠ 0 :=
    (verticalGaps m α q h p f z k).1.symm.trans_ne (hz (k, 0) (k, 1))
  have _hp (k : κ) : ((2 * α * p k : ℝ) : ℂ) + z ≠ 0 :=
    (verticalGaps m α q h p f z k).2.symm.trans_ne (hz (k, 1) (k, 0))
  let t := table m α q h p f
  let term (i j : κ × Fin 2) :=
    t.transitionNumerator i j / (((t.energy i - t.energy j : ℝ) : ℂ) + z)
  rw [finiteLehmannTableComplexEnergyResponse_eq_sum _ _ hz]
  trans ∑ k, ∑ a, ∑ b, term (k, a) (k, b)
  · refine Fintype.sum_prod_eq_sum_diagonal_blocks (Equiv.refl (κ × Fin 2)) term ?_
    intro k l hl a b
    have hzero : t.transitionNumerator (k, a) (l, b) = 0 := by
      simp [t, FiniteLehmannTable.transitionNumerator, table, entry, hl]
    simp only [Equiv.refl_apply, term, hzero, zero_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  let r := Complex.I * (((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α / 2 : ℝ) : ℂ)
  let g := ((2 * α * p k : ℝ) : ℂ)
  have hdiag (i : κ × Fin 2) : t.transitionNumerator i i = 0 := by
    simp [FiniteLehmannTable.transitionNumerator]
  have h01 : t.transitionNumerator (k, 0) (k, 1) = r := by
    simp [t, FiniteLehmannTable.transitionNumerator, table, entry, measured_entry,
      source_entry, pauliX, pauliY, r]
    ring
  have h10 : t.transitionNumerator (k, 1) (k, 0) = r := by
    simp [t, FiniteLehmannTable.transitionNumerator, table, entry, measured_entry,
      source_entry, pauliX, pauliY, r]
    ring
  have g01 : ((t.energy (k, 0) - t.energy (k, 1) : ℝ) : ℂ) + z = -g + z :=
    (verticalGaps m α q h p f z k).1
  have g10 : ((t.energy (k, 1) - t.energy (k, 0) : ℝ) : ℂ) + z = g + z :=
    (verticalGaps m α q h p f z k).2
  simp only [Fin.sum_univ_two, term, hdiag, zero_div, zero_add, add_zero, h01, h10, g01, g10]
  rfl

private theorem lineEnergy (m α p : ℝ) [NeZero m] (hp : 0 < α * p) :
    spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ 0 p = α * p := by
  unfold spinOrbitEnergy spinOrbitEnergySq
  rw [show α ^ 2 * (0 ^ 2 + p ^ 2) + 0 ^ 2 = (α * p) ^ 2 by ring,
    Real.sqrt_sq hp.le]

/-- If the lower helicity has the fixed spin-x label 0 at every sampled
momentum, the line and two-dimensional spectral calculations agree without
relabeling occupations. For negative αp the two labels are interchanged. -/
theorem spectralResponse_eq_helicity_of_pos [Fintype κ] (m α q h : ℝ) [NeZero m] (p : κ → ℝ)
    (f : κ × Fin 2 → ℝ) (hp : ∀ k, 0 < α * p k) (z : ℂ)
    (hz : ∀ i j, (((table m α q h p f).energy i - (table m α q h p f).energy j : ℝ) : ℂ) + z ≠ 0) :
    finiteLehmannTableComplexEnergyResponse (table m α q h p f) z =
      finiteLehmannTableComplexEnergyResponse
        (HelicityGrid.table m α q h (fun k => (0, p k)) f
          (fun k => (lineEnergy m α _ (hp k)).trans_ne (hp k).ne')) z := by
  let H : HamiltonianParameters := ⟨m, α, 0, NeZero.ne m⟩
  have hE (k : κ) := lineEnergy m α _ (hp k)
  have hg (k : κ) := (hE k).trans_ne (hp k).ne'
  let t := HelicityGrid.table m α q h (fun k => (0, p k)) f hg
  have he (i : κ × Fin 2) : t.energy i = (table m α q h p f).energy i := by
    let a := kineticEnergy H 0 (p i.1)
    change (if i.2 = 0 then a - spinOrbitEnergy H 0 (p i.1) else
      a + spinOrbitEnergy H 0 (p i.1)) = a + if i.2 = 0 then -(α * p i.1) else α * p i.1
    rw [show spinOrbitEnergy H 0 (p i.1) = α * p i.1 from hE _]
    split <;> ring
  have ht (i j) : ((t.energy i - t.energy j : ℝ) : ℂ) + z ≠ 0 := by
    rw [he, he]
    exact hz i j
  have _hminus (k : κ) := (verticalGaps m α q h p f z k).1.symm.trans_ne (hz (k, 0) (k, 1))
  have _hplus (k : κ) := (verticalGaps m α q h p f z k).2.symm.trans_ne (hz (k, 1) (k, 0))
  have _hm (k : κ) : -(2 * (spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ 0 (p k) : ℂ)) + z ≠ 0 := by
    simpa [hE, mul_assoc] using _hminus k
  have _hp (k : κ) : 2 * (spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ 0 (p k) : ℂ) + z ≠ 0 := by
    simpa [hE, mul_assoc] using _hplus k
  rw [spectralResponse m α q h p f z hz,
    HelicityGrid.spectralResponse m α q h (fun k => (0, p k)) f hg z ht]
  apply Finset.sum_congr rfl
  intro k _
  have hgap : 2 * ((α * p k : ℝ) : ℂ) = ((2 * α * p k : ℝ) : ℂ) := by
    push_cast
    ring
  have _hm' : -(2 * ((α * p k : ℝ) : ℂ)) + z ≠ 0 := by
    rw [hgap]
    exact _hminus k
  have _hp' : 2 * ((α * p k : ℝ) : ℂ) + z ≠ 0 := by
    rw [hgap]
    exact _hplus k
  have hαp : α * p k ≠ 0 := (hp k).ne'
  simp only [hE, div_self hαp, mul_one, hgap]

open Filter Topology

/-- Exact zero-frequency conductivity at positive switching rate. Combining the two
ordered poles cancels the electric-field factor. The remaining denominator is the
sum of squared band separation and squared switching energy. -/
theorem conductivity_zero_frequency [Fintype κ] (V : Transport.PositiveVolume)
    (m α q h hbar η : ℝ) [NeZero m] (p : κ → ℝ) (f : κ × Fin 2 → ℝ)
    (hh : 0 < hbar) (hη : 0 < η) :
    Transport.finiteConductivityTableValue V hbar (hscale := ⟨hh.ne'⟩) 0 η (Or.inr hη.ne') ⟨table m α q h p f, 0⟩ =
      ∑ k, ((-hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) /
        (V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2)) : ℝ) : ℂ) := by
  have hΓ := (mul_pos hh hη).ne'
  have hz (d : ℝ) : (d : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I ≠ 0 := by
    simpa [spectralParameterOfRegulator] using
      spectralParameterOfRegulator_sub_real_ne_zero d (hbar * η) 0 hΓ
  rw [Transport.finiteConductivityTableValue, add_zero,
    finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ hh.ne',
    Complex.ofReal_zero, mul_zero, zero_add, ← Complex.ofReal_mul, mul_comm Complex.I,
    spectralResponse m α q h p f _ (fun _ _ => hz _)]
  rw [Transport.finiteVolumeConductivityFromVectorPotential, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  let g : ℝ := 2 * α * p k
  let c : ℝ := (f (k, 0) - f (k, 1)) * (p k / m) * h * q * α
  let r := Complex.I * ((c / 2 : ℝ) : ℂ)
  have hm : -(g : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I ≠ 0 := by
    simpa only [Complex.ofReal_neg] using hz (-g)
  have _hp := hz g
  have _hd : g ^ 2 + (hbar * η) ^ 2 ≠ 0 := by positivity
  have _hd' : (hbar * η) ^ 2 + g ^ 2 ≠ 0 := (add_comm _ _).trans_ne _hd
  have hr : r * (-2 * Complex.I) = (c : ℂ) := by
    dsimp [r]
    push_cast
    linear_combination -(c : ℂ) * Complex.I_sq
  change (r / (-(g : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I) +
    r / ((g : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I)) *
    Transport.finiteVolumeConductivityNormalization V 0 η (Or.inr hη.ne') =
    ((-hbar * c / (V.volume * (g ^ 2 + (hbar * η) ^ 2)) : ℝ) : ℂ)
  have hneg : -(g : ℂ) + ((hbar * η : ℝ) : ℂ) * Complex.I =
      -((g : ℂ) - ((hbar * η : ℝ) : ℂ) * Complex.I) := by ring
  have _ha := neg_ne_zero.mp (hneg.symm.trans_ne hm)
  rw [hneg, div_neg, add_comm, ← sub_eq_add_neg, div_eq_mul_inv r, div_eq_mul_inv r, ← mul_sub,
    Lorentzian.inv_add_I_sub_inv_sub_I_eq_spectralKernel g _ hΓ, ← mul_assoc, hr]
  have hresponse : (c : ℂ) * Lorentzian.spectralKernel g (hbar * η) =
      Transport.adiabaticElectricFieldFactor 0 η * ((-hbar * c / (g ^ 2 + (hbar * η) ^ 2) : ℝ) : ℂ) := by
    rw [Lorentzian.spectralKernel, ite_eq_right hΓ, add_comm ((hbar * η) ^ 2),
      Transport.adiabaticElectricFieldFactor]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_zero, Complex.ofReal_neg,
      mul_zero, add_zero, ← mul_div_assoc]
    apply congrArg (fun z : ℂ => z / ((g ^ 2 + (hbar * η) ^ 2 : ℝ) : ℂ))
    ring
  rw [hresponse, Transport.finiteVolumeConductivityNormalization_cancel_factor V 0 η (Or.inr hη.ne'),
    ← Complex.ofReal_div, div_div, mul_comm _ V.volume]

/-- At fixed zero driving frequency the finite clean table has a complex limit as the
switching rate decreases to zero. An exactly degenerate block has zero residue and
contributes zero before and after the limit. This is not a thermodynamic or
disordered steady-state limit. -/
theorem tendsto_conductivity_zero_frequency [Fintype κ] (V : Transport.PositiveVolume)
    (m α q h hbar : ℝ) [NeZero m] (p : κ → ℝ) (f : κ × Fin 2 → ℝ) (hh : 0 < hbar) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      Transport.finiteConductivityTableValue V hbar (hscale := ⟨hh.ne'⟩) 0 η.1 (Or.inr (ne_of_gt η.2))
        ⟨table m α q h p f, 0⟩)
      Filter.atBot (nhds (∑ k, if hg : 2 * α * p k = 0 then 0 else
        have _hd : V.volume * (2 * α * p k) ^ 2 ≠ 0 :=
          mul_ne_zero V.volume_pos.ne' (pow_ne_zero _ hg)
        ((-hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) /
          (V.volume * (2 * α * p k) ^ 2) : ℝ) : ℂ))) := by
  let term (k : κ) (η : ℝ) : ℂ :=
    if hg : 2 * α * p k = 0 then 0 else
      have _hd : V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2) ≠ 0 :=
        mul_ne_zero V.volume_pos.ne'
          (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hg) (sq_nonneg _)).ne'
      ((-hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) /
        (V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2)) : ℝ) : ℂ)
  have hη : Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) atBot (nhdsWithin 0 (Set.Ioi 0)) :=
    (tendsto_Ioi_atBot (a := (0 : ℝ))).mp tendsto_id
  refine ((tendsto_finsetSum (f := term) _ (fun k _ => ?_)).comp hη).congr' ?_
  · by_cases hg : 2 * α * p k = 0
    · simp only [term, dite_eq_left hg]
      exact tendsto_const_nhds
    · have hd : V.volume * (2 * α * p k) ^ 2 ≠ 0 :=
        mul_ne_zero V.volume_pos.ne' (pow_ne_zero _ hg)
      simp only [dite_eq_right hg]
      let den (η : ℝ) := V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2)
      have hden : ContinuousAt den 0 := by dsimp [den]; fun_prop
      have hd0 : den 0 ≠ 0 := by simpa [den] using hd
      have hn : ContinuousAt (fun _ : ℝ =>
          -hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α)) 0 :=
        continuousAt_const
      have hc : ContinuousAt (term k) 0 := by
        simp only [term, dite_eq_right hg]
        exact Complex.continuous_ofReal.continuousAt.comp (hn.div hden hd0)
      simpa only [term, dite_eq_right hg, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  · filter_upwards with η'
    rcases η' with ⟨η, hη⟩
    dsimp only [Function.comp_apply]
    have _hd (k : κ) : V.volume * ((2 * α * p k) ^ 2 + (hbar * η) ^ 2) ≠ 0 :=
      mul_ne_zero V.volume_pos.ne'
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hh hη))).ne'
    rw [conductivity_zero_frequency V m α q h hbar η p f hh hη]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hg : 2 * α * p k = 0
    · have hnum : -hbar * ((f (k, 0) - f (k, 1)) * (p k / m) * h * q * α) = 0 := by
        rcases mul_eq_zero.mp hg with hα | hp
        · have hα' : α = 0 := (mul_eq_zero.mp hα).resolve_left (by norm_num)
          simp [hα']
        · simp [hp]
      simp only [term, dite_eq_left hg, hnum, zero_div, Complex.ofReal_zero]
    · simp only [term, dite_eq_right hg]

end
end QuantumTheory.Models.RashbaExchange.CollinearGrid
