import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Dispersion
import LeanCondensedMatter.Models.RashbaExchange.Model.Interband
import LeanCondensedMatter.Models.RashbaExchange.Model.Spectral
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Onoda–Sugimoto–Nagaosa fixed-p_z avoided crossing

Use the clean part of [Eq. (2), Fig. 1](https://arxiv.org/pdf/cond-mat/0605580#page=2)
and [Eq. (10b), Fig. 2](https://arxiv.org/pdf/0712.0210#page=4).
At fixed longitudinal physical momentum p_z, the in-plane p is measured
from the unperturbed crossing. Thus p = ℏ(k − k₀) in wave-vector coordinates
and the velocity is ∂H/∂pᵢ with no additional ℏ factor.
The existing Rashba–exchange API realizes the same matrix with independent
physical parameter names; the impurity potential and its average are not part
of the clean band model.

The papers label the lower energy branch ε₊ and the upper ε₋ in the
definition of E_res; Lean's `TwoBand.bandSign` is the sign of the energy
relative to the scalar term and therefore has the opposite sign.
The extrema below are for the quadratic continuum model on the full
momentum plane. A local or cutoff model need not contain the minimizing circle.
-/

namespace QuantumTheory.Models.MassiveDirac.Onoda

open QuantumTheory.TwoBand

noncomputable section

/-- Slice parameters of the clean avoided crossing, with positive gap and effective mass. -/
structure Slice where
  /-- Fixed longitudinal physical momentum; this labels the independently supplied slice data. -/
  longitudinalMomentum : ℝ
  /-- In-plane coefficient v in Eq. (2), in velocity units. -/
  velocity : ℝ
  /-- Positive half-splitting Δ₀ at p = 0, entering the Hamiltonian as −Δ₀ σ_z. -/
  halfGap : ℝ
  halfGap_pos : 0 < halfGap
  /-- Isotropic effective mass m in the scalar term p²/(2m). -/
  effectiveMass : ℝ
  effectiveMass_pos : 0 < effectiveMass

namespace Slice

variable (s : Slice)

/-- Eq. (2) in the canonical Rashba–exchange coefficients:
α_R = −v, Δ = −Δ₀, m_eff = m. The p_z label is held fixed. -/
def toRashba : RashbaExchange.HamiltonianParameters :=
  ⟨s.effectiveMass, -s.velocity, -s.halfGap⟩

/-- The clean paper Hamiltonian is the scalar parabolic term plus the existing Dirac
matrix. The in-plane Pauli coefficients rotate by +π/2, giving
v (pₓ σᵧ − pᵧ σₓ) with no change of momentum orientation. -/
theorem hamiltonian_eq_parabolic_add_dirac (px py : ℝ) :
    RashbaExchange.hamiltonian s.toRashba px py =
      (((px ^ 2 + py ^ 2) / (2 * s.effectiveMass) : ℝ) : ℂ) • (1 : Matrix2) +
        MassiveDirac.hamiltonian s.velocity (-s.halfGap) (-py) px := by
  simp [RashbaExchange.hamiltonian, RashbaExchange.rashbaPauliCoefficients,
    RashbaExchange.kineticEnergy, toRashba, InternalSpace.pauliCombination_eq_components,
    MassiveDirac.hamiltonian]

private theorem spinOrbitEnergy_eq (px py : ℝ) :
    RashbaExchange.spinOrbitEnergy s.toRashba px py =
      energy s.velocity (-s.halfGap) (-py) px := by
  unfold RashbaExchange.spinOrbitEnergy energy
  congr 1
  simp only [RashbaExchange.spinOrbitEnergySq, toRashba, energySq, neg_sq]
  ring

/-- The scalar term shifts the two pure-Dirac energies by the same amount. -/
theorem bandEnergy_eq_parabolic_add_dirac (b : TwoBand) (px py : ℝ) :
    RashbaExchange.bandEnergy s.toRashba b px py =
      RashbaExchange.kineticEnergy s.toRashba px py +
        MassiveDirac.bandEnergy b s.velocity (-s.halfGap) (-py) px := by
  rw [RashbaExchange.bandEnergy, spinOrbitEnergy_eq, MassiveDirac.bandEnergy]

/-- The eigenprojectors of the full quadratic model are those of the rotated cone.
The scalar term does not enter the spectral projector at any momentum. -/
theorem bandProjector_eq_dirac (b : TwoBand) (px py : ℝ) :
    RashbaExchange.bandProjector s.toRashba b px py =
      MassiveDirac.bandProjector b s.velocity (-s.halfGap) (-py) px := by
  simp only [RashbaExchange.bandProjector, MassiveDirac.bandProjector, spinOrbitEnergy_eq]
  simp [RashbaExchange.spinHamiltonian, RashbaExchange.rashbaPauliCoefficients, toRashba,
    MassiveDirac.hamiltonian_eq_pauliCombination, InternalSpace.pauliCombination_eq_components,
    diracPauliCoefficients]

/-- The scalar identity velocity terms drop out of the interband force trace.
The rotation preserves the orientation; the mass to use is −Δ₀, not Δ₀.
With the paper's reversed band index this gives the sign of
[Eq. (11)](https://arxiv.org/pdf/0712.0210#page=4). -/
theorem forceMatrixBerryCurvature_eq_dirac (b : TwoBand) (px py : ℝ) :
    RashbaExchange.forceMatrixBerryCurvature s.toRashba b px py =
      MassiveDirac.berryCurvature b s.velocity (-s.halfGap) (-py) px := by
  have hE : RashbaExchange.spinOrbitEnergy s.toRashba px py ≠ 0 := by
    rw [spinOrbitEnergy_eq]
    exact (energy_pos_of_mass_ne_zero _ _ _ _ (neg_ne_zero.mpr s.halfGap_pos.ne')).ne'
  rw [RashbaExchange.forceMatrixBerryCurvature_eq_berryCurvature _ _ _ _ hE,
    RashbaExchange.berryCurvature, spinOrbitEnergy_eq]
  simp [MassiveDirac.berryCurvature, toRashba]

/-- E_res in Fig. 1: the upper edge at p = 0 measured from the lower-band bottom. -/
def resonanceEnergy : ℝ :=
  s.halfGap - RashbaExchange.lowerBandMinimum s.toRashba

/-- The two exact resonance energies depend on whether the lower minimum is at the
crossing momentum or at finite radius. The equality case uses the first branch. -/
theorem resonanceEnergy_eq :
    s.resonanceEnergy =
      let L := s.effectiveMass * s.velocity ^ 2
      if L ≤ s.halfGap then 2 * s.halfGap else (L + s.halfGap) ^ 2 / (2 * L) := by
  let L := s.effectiveMass * s.velocity ^ 2
  simp only [resonanceEnergy, RashbaExchange.lowerBandMinimum, toRashba, neg_sq, abs_neg,
    abs_of_pos s.halfGap_pos]
  change s.halfGap - (if L ≤ s.halfGap then -s.halfGap else
    -(L ^ 2 + s.halfGap ^ 2) / (2 * L)) =
      (if L ≤ s.halfGap then 2 * s.halfGap else (L + s.halfGap) ^ 2 / (2 * L))
  by_cases hL : L ≤ s.halfGap
  · rw [ite_eq_left hL, ite_eq_left hL]
    ring
  · have hpos : 0 < L := s.halfGap_pos.trans (lt_of_not_ge hL)
    rw [ite_eq_right hL, ite_eq_right hL]
    field_simp [hpos.ne'] <;> ring

/-- The upper band has a state strictly below the Fermi level exactly above E_res,
with energies measured from the lower-band bottom. -/
theorem exists_upperBandEnergy_lt_iff (fermiEnergy : ℝ) :
    (∃ px py, RashbaExchange.bandEnergy s.toRashba .upper px py -
      RashbaExchange.lowerBandMinimum s.toRashba < fermiEnergy) ↔
      s.resonanceEnergy < fermiEnergy := by
  have hEdge := RashbaExchange.isLeast_upperBandEnergy s.toRashba
    (show 0 < s.toRashba.effectiveMass from s.effectiveMass_pos)
  have hgap : |s.toRashba.exchangeSplitting| = s.halfGap := by
    simp [toRashba, abs_of_pos s.halfGap_pos]
  rw [hgap] at hEdge
  constructor
  · rintro ⟨px, py, h⟩
    have hle := hEdge.2 ⟨(px, py), rfl⟩
    exact (sub_le_sub_right hle _).trans_lt h
  · intro h
    obtain ⟨⟨px, py⟩, hE⟩ := hEdge.1
    change RashbaExchange.bandEnergy s.toRashba .upper px py = s.halfGap at hE
    exact ⟨px, py, by rw [hE]; exact h⟩

/-- With the lower-band bottom as energy zero, the lower energy at the avoided crossing
is E_res − 2Δ₀, the lower endpoint of the paper's resonance window. -/
theorem lowerBandEnergy_zero_sub_minimum :
    RashbaExchange.bandEnergy s.toRashba .lower 0 0 -
      RashbaExchange.lowerBandMinimum s.toRashba = s.resonanceEnergy - 2 * s.halfGap := by
  simp [resonanceEnergy, RashbaExchange.bandEnergy, RashbaExchange.kineticEnergy,
    RashbaExchange.spinOrbitEnergy_zero_zero, toRashba, abs_of_pos s.halfGap_pos]
  ring

end Slice
end
end QuantumTheory.Models.MassiveDirac.Onoda
