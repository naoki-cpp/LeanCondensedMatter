import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import LeanCondensedMatter.Models.MassiveDirac.Model.Spectral
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Interband
import LeanCondensedMatter.Models.RashbaExchange.Model.Spectral
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Rashba exchange and the rotated massive Dirac cone

At physical momentum (pₓ,pᵧ), the traceless part is a Dirac Hamiltonian at
(−pᵧ,pₓ) with velocity −α_R and signed mass Δ. The scalar dispersion shifts
both energies, hence the chemical potential used for the comparison.

For the fixed-p_z avoided crossing in [Onoda et al., Eq. (2)](https://arxiv.org/pdf/cond-mat/0605580#page=2)
and [Eq. (10b)](https://arxiv.org/pdf/0712.0210#page=4), take α_R = −v and
Δ = −Δ₀. This identifies the matrix coefficients independently of the
microscopic origin of the gap. The paper labels the lower branch ε₊ and the
upper ε₋, opposite to the sign of the energy relative to the scalar term.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.TwoBand

noncomputable section

variable (p : HamiltonianParameters)

private theorem spinHamiltonian_eq_dirac (px py : ℝ) :
    spinHamiltonian p px py =
      MassiveDirac.hamiltonian (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
  rw [spinHamiltonian, MassiveDirac.hamiltonian_eq_pauliCombination]
  congr 1
  funext a
  cases a <;> simp [rashbaPauliCoefficients, MassiveDirac.diracPauliCoefficients]

/-- The parabolic dispersion adds a scalar to the rotated Dirac Hamiltonian. -/
theorem hamiltonian_eq_parabolic_add_dirac (px py : ℝ) :
    hamiltonian p px py =
      (kineticEnergy p px py : ℂ) • (1 : InternalSpace.PauliMatrix) +
        MassiveDirac.hamiltonian (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
  rw [← spinHamiltonian_eq_dirac]
  rfl

/-- At finite nonzero mass the two full matrices agree only at the origin. -/
theorem hamiltonian_eq_dirac_iff (px py : ℝ) :
    hamiltonian p px py =
      MassiveDirac.hamiltonian (-p.rashbaVelocity) p.exchangeSplitting (-py) px ↔
        px = 0 ∧ py = 0 := by
  rw [hamiltonian_eq_parabolic_add_dirac, add_eq_right]
  constructor
  · intro h
    have h00 := congrArg (fun A : InternalSpace.PauliMatrix => (A 0 0).re) h
    have hz : kineticEnergy p px py = 0 := by
      simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.zero_apply, Complex.ofReal_re, Complex.zero_re] using h00
    unfold kineticEnergy at hz
    exact sq_add_sq_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right
      (mul_ne_zero (by norm_num) p.effectiveMass_ne_zero))
  · rintro ⟨rfl, rfl⟩
    simp [kineticEnergy]

open Filter Topology in
/-- At fixed velocity, splitting and momentum the positive infinite-mass limit
removes the scalar term. This pointwise limit does not exchange a limit and an integral. -/
theorem tendsto_hamiltonian_atTop_effectiveMass (α Δ px py : ℝ) :
    Tendsto (fun m : {m : ℝ // 0 < m} =>
      hamiltonian ⟨m.val, α, Δ, m.property.ne'⟩ px py)
      (comap Subtype.val atTop) (𝓝 (MassiveDirac.hamiltonian (-α) Δ (-py) px)) := by
  have hm : Tendsto (fun m : {m : ℝ // 0 < m} => m.val)
      (comap Subtype.val atTop) atTop := tendsto_comap
  have hk : Tendsto (fun m : {m : ℝ // 0 < m} => (px ^ 2 + py ^ 2) / (2 * m.val))
      (comap Subtype.val atTop) (𝓝 0) :=
    (hm.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_div_atTop _
  let D := MassiveDirac.hamiltonian (-α) Δ (-py) px
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hk
  refine Tendsto.congr' ?_ (show Tendsto (fun m : {m : ℝ // 0 < m} =>
    (((px ^ 2 + py ^ 2) / (2 * m.val) : ℝ) : ℂ) • (1 : InternalSpace.PauliMatrix) + D)
    (comap Subtype.val atTop) (𝓝 D) from
    by simpa using (hc.smul_const (1 : InternalSpace.PauliMatrix)).add_const D)
  refine Eventually.of_forall fun m => ?_
  exact (hamiltonian_eq_parabolic_add_dirac ⟨m.val, α, Δ, m.property.ne'⟩ px py).symm

private theorem spinOrbitEnergy_eq_dirac (px py : ℝ) :
    spinOrbitEnergy p px py =
      MassiveDirac.energy (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
  unfold spinOrbitEnergy MassiveDirac.energy
  congr 1
  simp only [spinOrbitEnergySq, MassiveDirac.energySq, neg_sq]
  ring

/-- The scalar term shifts both Dirac energies equally. -/
theorem bandEnergy_eq_parabolic_add_dirac (b : TwoBand) (px py : ℝ) :
    bandEnergy p b px py = kineticEnergy p px py +
      MassiveDirac.bandEnergy b (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
  rw [bandEnergy, spinOrbitEnergy_eq_dirac, MassiveDirac.bandEnergy]

/-- The strict Fermi step on the cone uses a momentum-dependent chemical potential. -/
theorem zeroTemperatureOccupation_eq_dirac (b : TwoBand) (px py μ : ℝ) :
    zeroTemperatureOccupation μ (bandEnergy p b px py) =
      zeroTemperatureOccupation (μ - kineticEnergy p px py)
        (MassiveDirac.bandEnergy b (-p.rashbaVelocity) p.exchangeSplitting (-py) px) := by
  rw [bandEnergy_eq_parabolic_add_dirac]
  simp only [zeroTemperatureOccupation, lt_sub_iff_add_lt']

/-- Away from degeneracy the scalar dispersion leaves the band projectors unchanged. -/
theorem bandProjector_eq_dirac (b : TwoBand) (px py : ℝ) (hE : spinOrbitEnergy p px py ≠ 0) :
    bandProjector p b px py =
      MassiveDirac.bandProjector b (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
  have hD : MassiveDirac.energy (-p.rashbaVelocity) p.exchangeSplitting (-py) px ≠ 0 := by
    rwa [← spinOrbitEnergy_eq_dirac]
  have hs : bandSign b / spinOrbitEnergy p px py =
      bandSign b / MassiveDirac.energy (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
    rw [div_eq_div_iff hE hD, spinOrbitEnergy_eq_dirac]
  rw [bandProjector, MassiveDirac.bandProjector, spinHamiltonian_eq_dirac, hs]

/-- The scalar velocities drop out of the interband trace. The momentum
rotation preserves orientation, so the signed Dirac mass is Δ. -/
theorem forceMatrixBerryCurvature_eq_dirac (b : TwoBand) (px py : ℝ)
    (hE : spinOrbitEnergy p px py ≠ 0) :
    forceMatrixBerryCurvature p b px py =
      MassiveDirac.berryCurvature b (-p.rashbaVelocity) p.exchangeSplitting (-py) px := by
  have hD : MassiveDirac.energy (-p.rashbaVelocity) p.exchangeSplitting (-py) px ≠ 0 := by
    rwa [← spinOrbitEnergy_eq_dirac]
  rw [forceMatrixBerryCurvature_eq_berryCurvature _ _ _ _ hE, berryCurvature,
    MassiveDirac.berryCurvature, neg_sq]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  rw [div_eq_div_iff (mul_ne_zero h2 (pow_ne_zero 3 hE)) (mul_ne_zero h2 (pow_ne_zero 3 hD)),
    spinOrbitEnergy_eq_dirac]

end
end QuantumTheory.Models.RashbaExchange
