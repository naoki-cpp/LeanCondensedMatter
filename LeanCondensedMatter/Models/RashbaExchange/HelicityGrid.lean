import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.QuantumTheory.Dynamics.ConservationLaw
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Finite two-dimensional clean Rashba spin Hall benchmark

Physical momenta, zero exchange, signed charge, conventional y current of z spin,
and fixed vertices (no contact). The helicity frame changes with both momentum
coordinates, and lower/upper are energy labels, not fixed spin labels. Compare
Sinova et al., [Phys. Rev. Lett. 92, 126603](https://doi.org/10.1103/PhysRevLett.92.126603).
This is the unaveraged finite response to the vector-potential source. To obtain a
conductivity one also needs volume and electric-field normalization. The mass may
have either sign and must be nonzero. No continuum universal value is assumed.
-/

namespace QuantumTheory.Models.RashbaExchange.HelicityGrid

open InternalSpace QuantumTheory.LinearResponse

noncomputable section

private abbrev E (m α : ℝ) [NeZero m] (p : ℝ × ℝ) := spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ p.1 p.2

private def phase (m α : ℝ) [NeZero m] (p : ℝ × ℝ) (_hg : E m α p ≠ 0) : ℂ :=
  ⟨α * p.2 / E m α p, α * p.1 / E m α p⟩

private theorem unit_phase (m α : ℝ) [NeZero m] (p : ℝ × ℝ) (hg : E m α p ≠ 0) :
    (starRingEnd ℂ) (phase m α p hg) * phase m α p hg = 1 := by
  have h := spinOrbitEnergy_sq (HamiltonianParameters.mk m α 0 (NeZero.ne m)) p.1 p.2
  change E m α p ^ 2 = α ^ 2 * (p.1 ^ 2 + p.2 ^ 2) + 0 ^ 2 at h
  apply Complex.ext
  · simp [phase, Complex.mul_re]
    field_simp [hg]
    nlinarith only [h]
  · simp [phase, Complex.mul_im]
    ring

private def frame (u : ℂ) : PauliMatrix := !![-u, u; 1, 1]

private def inFrame (u : ℂ) (A : PauliMatrix) : PauliMatrix :=
  (1 / 2 : ℂ) • ((frame u).conjTranspose * A * frame u)

private theorem frame_norm (u : ℂ) (hu : (starRingEnd ℂ) u * u = 1) :
    (frame u).conjTranspose * frame u = (2 : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, hu]

private theorem frame_eigen (m α : ℝ) [NeZero m] (p : ℝ × ℝ) (hg : E m α p ≠ 0) :
    let u := phase m α p hg
    let ε := kineticEnergy ⟨m, α, 0, NeZero.ne m⟩ p.1 p.2
    hamiltonian ⟨m, α, 0, NeZero.ne m⟩ p.1 p.2 * frame u =
      frame u * Matrix.diagonal (fun b => ((if b = 0 then ε - E m α p else ε + E m α p : ℝ) : ℂ)) := by
  let u := phase m α p hg
  let e := E m α p
  have hu : (starRingEnd ℂ) u * u = 1 := unit_phase m α p hg
  have hz : (e : ℂ) * u = ((α * p.2 : ℝ) : ℂ) + ((α * p.1 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [u, phase, Complex.mul_re, Complex.mul_im] <;>
      dsimp [e] <;> field_simp [hg]
  have hz' := congrArg star hz
  have hM : hamiltonian ⟨m, α, 0, NeZero.ne m⟩ p.1 p.2 =
      !![((kineticEnergy ⟨m, α, 0, NeZero.ne m⟩ p.1 p.2 : ℝ) : ℂ), (e : ℂ) * u;
        (e : ℂ) * (starRingEnd ℂ) u, ((kineticEnergy ⟨m, α, 0, NeZero.ne m⟩ p.1 p.2 : ℝ) : ℂ)] := by
    have hc : (e : ℂ) * (starRingEnd ℂ) u = ((α * p.2 : ℝ) : ℂ) - ((α * p.1 : ℝ) : ℂ) * Complex.I := by
      simpa [Complex.star_def, mul_comm, sub_eq_add_neg] using hz'
    rw [hz, hc]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [hamiltonian, pauliCombination_eq_components, rashbaPauliCoefficients,
        pauliX, pauliY, pauliZ, Matrix.one_apply]
    ring
  intro u' ε
  rw [hM]
  change !![(ε : ℂ), (e : ℂ) * u; (e : ℂ) * (starRingEnd ℂ) u, (ε : ℂ)] * frame u =
    frame u * Matrix.diagonal (fun b => ((if b = 0 then ε - e else ε + e : ℝ) : ℂ))
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal, mul_assoc, hu] <;> ring

private def measured (m α h : ℝ) [NeZero m] (p : ℝ × ℝ) : PauliMatrix :=
  ConservationLaw.conventionalCurrent (velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 1 p.1 p.2) ((h / 2 : ℂ) • pauliZ)

private def source (m α q : ℝ) [NeZero m] (p : ℝ × ℝ) : PauliMatrix :=
  (q : ℂ) • velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 0 p.1 p.2

private theorem measured_form (m α h : ℝ) [NeZero m] (p : ℝ × ℝ) :
    measured m α h p = ((p.2 / m * h / 2 : ℝ) : ℂ) • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [measured, ConservationLaw.conventionalCurrent, LinearMap.symmetrizedProduct_eq,
      velocityOperator, pauliZ, pauliX, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;> ring

private theorem measured_off (u : ℂ) (hu : (starRingEnd ℂ) u * u = 1) (c : ℂ) :
    inFrame u (c • pauliZ) 0 1 = -c ∧ inFrame u (c • pauliZ) 1 0 = -c := by
  constructor <;>
    norm_num [inFrame, frame, pauliZ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    linear_combination -(c / 2) * hu

private theorem source_off (u : ℂ) (hu : (starRingEnd ℂ) u * u = 1) (a v q : ℂ) :
    let B := q • (v • (1 : PauliMatrix) - a • pauliY)
    inFrame u B 0 1 = -Complex.I * q * a * ((u + (starRingEnd ℂ) u) / 2) ∧
      inFrame u B 1 0 = Complex.I * q * a * ((u + (starRingEnd ℂ) u) / 2) := by
  constructor <;>
    norm_num [inFrame, frame, pauliY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    linear_combination -(q * v / 2) * hu

variable {κ : Type*} [DecidableEq κ]

private def entry (u : κ → ℂ) (A : κ → PauliMatrix) (i j : κ × Fin 2) : ℂ :=
  if i.1 = j.1 then inFrame (u i.1) (A i.1) i.2 j.2 else 0

/-- Lower/upper band occupations of a noninteracting sampled plane. At every
nondegenerate momentum the columns of the frame diagonalize the actual Hamiltonian.
A physical many-mode occupation is between zero and one; a single-particle
density additionally has unit total occupation. -/
def table (m α q h : ℝ) [NeZero m] (p : κ → ℝ × ℝ) (f : κ × Fin 2 → ℝ)
    (hg : ∀ k, spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 ≠ 0) :
    FiniteLehmannTable (κ × Fin 2) where
  energy i := let k := p i.1; let ε := kineticEnergy ⟨m, α, 0, NeZero.ne m⟩ k.1 k.2
              if i.2 = 0 then ε - E m α k else ε + E m α k
  probability := f
  matrixA := entry (fun k => phase m α (p k) (hg k)) (fun k => measured m α h (p k))
  matrixB := entry (fun k => phase m α (p k) (hg k)) (fun k => source m α q (p k))

/-- The frame underlying the finite table is complete (each column has squared norm 2)
and diagonalizes the model. Nondegeneracy is pointwise and no common global gauge
or distinct energies at different momenta are required. -/
theorem table_eigenframe (m α q h : ℝ) [NeZero m] (p : κ → ℝ × ℝ) (f : κ × Fin 2 → ℝ) (k : κ)
    (hg : ∀ k, spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 ≠ 0) :
    let t := table m α q h p f hg
    ∃ S : PauliMatrix, S.conjTranspose * S = (2 : ℂ) • 1 ∧
      hamiltonian ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 * S = S * Matrix.diagonal (fun b => (t.energy (k, b) : ℂ)) ∧
      (∀ a b, t.matrixA (k, a) (k, b) = ((1 / 2 : ℂ) • (S.conjTranspose *
        ConservationLaw.conventionalCurrent (velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 1 (p k).1 (p k).2)
          ((h / 2 : ℂ) • pauliZ) * S)) a b) ∧
      (∀ a b, t.matrixB (k, a) (k, b) = ((1 / 2 : ℂ) • (S.conjTranspose *
        ((q : ℂ) • velocityOperator ⟨m, α, 0, NeZero.ne m⟩ 0 (p k).1 (p k).2) * S)) a b) := by
  exact ⟨_, frame_norm _ (unit_phase m α _ (hg k)), frame_eigen m α _ (hg k),
    fun a b => by simp [table, entry, inFrame, measured], fun a b => by simp [table, entry, inFrame, source]⟩

private theorem verticalGaps (m α q h : ℝ) [NeZero m] (p : κ → ℝ × ℝ) (f : κ × Fin 2 → ℝ)
    (hg : ∀ k, spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 ≠ 0) (z : ℂ) (k : κ) :
    let t := table m α q h p f hg
    let g := 2 * (spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 : ℂ)
    ((t.energy (k, 0) - t.energy (k, 1) : ℝ) : ℂ) + z = -g + z ∧
      ((t.energy (k, 1) - t.energy (k, 0) : ℝ) : ℂ) + z = g + z := by
  dsimp only
  constructor <;> simp [table, E] <;> ring

/-- Finite clean complex-energy response, measured first. Both opposite interband
poles have the same residue, proportional to pᵧ²/E. For the
retarded evaluation take Im z > 0; no dc or continuum limit is used. -/
theorem spectralResponse [Fintype κ] (m α q h : ℝ) [NeZero m] (p : κ → ℝ × ℝ) (f : κ × Fin 2 → ℝ)
    (hg : ∀ k, spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 ≠ 0) (z : ℂ)
    (hz : ∀ i j, ((((table m α q h p f hg).energy i - (table m α q h p f hg).energy j : ℝ) : ℂ) + z) ≠ 0) :
    finiteLehmannTableComplexEnergyResponse (table m α q h p f hg) z =
      ∑ k, let e := spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2
           let r := Complex.I * (((f (k, 0) - f (k, 1)) * ((p k).2 / m) * h * q * α *
             (α * (p k).2 / e) / 2 : ℝ) : ℂ)
           have _hm := (verticalGaps m α q h p f hg z k).1.symm.trans_ne (hz (k, 0) (k, 1))
           have _hp := (verticalGaps m α q h p f hg z k).2.symm.trans_ne (hz (k, 1) (k, 0))
           r / (-(2 * (e : ℂ)) + z) + r / (2 * (e : ℂ) + z) := by
  classical
  have _hm (k : κ) : -(2 * (spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 : ℂ)) + z ≠ 0 :=
    (verticalGaps m α q h p f hg z k).1.symm.trans_ne (hz (k, 0) (k, 1))
  have _hp (k : κ) : 2 * (spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2 : ℂ) + z ≠ 0 :=
    (verticalGaps m α q h p f hg z k).2.symm.trans_ne (hz (k, 1) (k, 0))
  let t := table m α q h p f hg
  let term (i j : κ × Fin 2) :=
    t.transitionNumerator i j / (((t.energy i - t.energy j : ℝ) : ℂ) + z)
  rw [finiteLehmannTableComplexEnergyResponse_eq_sum _ _ hz]
  change (∑ ij : (κ × Fin 2) × (κ × Fin 2), term ij.1 ij.2) = _
  simp only [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  trans ∑ a : Fin 2, ∑ b : Fin 2, term (k, a) (k, b)
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_eq_single k
    · intro l _ hl
      have hzero (b : Fin 2) : t.transitionNumerator (k, a) (l, b) = 0 := by
        simp [t, FiniteLehmannTable.transitionNumerator, table, entry, hl]
      simp only [term, hzero, zero_div, Finset.sum_const_zero]
    · simp
  let u := phase m α (p k) (hg k)
  have hu : (starRingEnd ℂ) u * u = 1 := unit_phase m α _ (hg k)
  have hU : (u + (starRingEnd ℂ) u) / 2 = ((α * (p k).2 / E m α (p k) : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [u, phase, Complex.div_ofNat_re, Complex.div_ofNat_im]
  have hA := measured_off u hu (((p k).2 / m * h / 2 : ℝ) : ℂ)
  have hB := source_off u hu (α : ℂ) (((p k).1 / m : ℝ) : ℂ) (q : ℂ)
  rw [hU] at hB
  let c : ℂ := ((p k).2 / m * h / 2 : ℝ)
  let v : ℂ := (α * (p k).2 / E m α (p k) : ℝ)
  have A01 : t.matrixA (k, 0) (k, 1) = -c := by
    simpa only [t, table, entry, ite_true, measured_form, u, c] using hA.1
  have A10 : t.matrixA (k, 1) (k, 0) = -c := by
    simpa only [t, table, entry, ite_true, measured_form, u, c] using hA.2
  have B01 : t.matrixB (k, 0) (k, 1) = -Complex.I * q * α * v := by
    simpa only [t, table, entry, ite_true, source, velocityOperator, u, v] using hB.1
  have B10 : t.matrixB (k, 1) (k, 0) = Complex.I * q * α * v := by
    simpa only [t, table, entry, ite_true, source, velocityOperator, u, v] using hB.2
  let e := spinOrbitEnergy ⟨m, α, 0, NeZero.ne m⟩ (p k).1 (p k).2
  let r := Complex.I * (((f (k, 0) - f (k, 1)) * ((p k).2 / m) * h * q * α *
    (α * (p k).2 / e) / 2 : ℝ) : ℂ)
  let g := 2 * (e : ℂ)
  have hdiag (i : κ × Fin 2) : t.transitionNumerator i i = 0 := by
    simp [FiniteLehmannTable.transitionNumerator]
  have h01 : t.transitionNumerator (k, 0) (k, 1) = r := by
    simp only [FiniteLehmannTable.transitionNumerator, A01, B10]
    simp [t, table, c, v, E, r, e]
    ring
  have h10 : t.transitionNumerator (k, 1) (k, 0) = r := by
    simp only [FiniteLehmannTable.transitionNumerator, A10, B01]
    simp [t, table, c, v, E, r, e]
    ring
  have g01 : ((t.energy (k, 0) - t.energy (k, 1) : ℝ) : ℂ) + z = -g + z :=
    (verticalGaps m α q h p f hg z k).1
  have g10 : ((t.energy (k, 1) - t.energy (k, 0) : ℝ) : ℂ) + z = g + z :=
    (verticalGaps m α q h p f hg z k).2
  simp only [Fin.sum_univ_two, term, hdiag, zero_div, zero_add, add_zero, h01, h10, g01, g10]
  rfl

end
end QuantumTheory.Models.RashbaExchange.HelicityGrid
