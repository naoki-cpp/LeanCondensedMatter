import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Math.RingTheory.Idempotents.WeightedSum
import LeanCondensedMatter.Transport.Resolvent.Basic

set_option linter.style.header false

/-!
# Spectral action of regulated resolvents

For a bounded self-adjoint Hamiltonian, a resolvent at `E + iγ` with nonzero signed regulator acts
diagonally on every Hamiltonian eigenvector and admits finite projector expansions.
The representation-independent resolvent/eigenvector
theorem is owned by `OperatorTheory.Spectral.Resolvent`; this module owns its generic regulated
transport specialization. Physical retarded/advanced branches are specialized locally by consumers
with `γ = ±η`.

No eigenbasis response data, trace, occupation integral, contact cancellation, zero-broadening
limit, or conductivity claim is made here.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

variable {H : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A real scalar spectral value shifts only the real part of the inverse denominator. -/
theorem scalarResolventCoefficient_spectralParameter
    (side : SpectralSide) (energy eigenvalue broadening : ℝ) (hb : broadening ≠ 0) :
    scalarResolventCoefficient (spectralParameter side energy broadening) eigenvalue =
      (spectralParameter side (energy - eigenvalue) broadening)⁻¹ := by
  rw [scalarResolventCoefficient_eq_inv (spectralParameter side energy broadening) _ (spectralParameterOfRegulator_sub_real_ne_zero
    energy (side.regulator broadening) eigenvalue (side.regulator_ne_zero hb))]
  congr 1
  apply Complex.ext <;> simp

/-- Real separation bounds the inverse spectral denominator for either sign of broadening. -/
theorem norm_inv_spectralParameter_le_inv
    (side : SpectralSide) (energy broadening margin : ℝ)
    (hmargin : 0 < margin) (hsep : margin ≤ |energy|) :
    ‖(spectralParameter side energy broadening)⁻¹‖ ≤ margin⁻¹ := by
  have _hne : spectralParameter side energy broadening ≠ 0 := by
    intro he
    exact (abs_pos.mp (hmargin.trans_le hsep)) (by simpa using congrArg Complex.re he)
  have hden : margin ≤ ‖spectralParameter side energy broadening‖ :=
    hsep.trans (by simpa using Complex.abs_re_le_norm (spectralParameter side energy broadening))
  rw [norm_inv]
  exact (inv_le_inv₀ (hmargin.trans_le hden) hmargin).2 hden

/-- Finite spectral sum of scalar resolvent coefficients against supplied projectors.
This algebraic candidate is defined even at poles; equality with the analytic
resolvent requires a spectral resolution and a resolvent-set hypothesis. -/
noncomputable def spectralProjectorResolvent
    {ι A : Type*} [Fintype ι] [AddCommMonoid A] [Module ℂ A]
    (z : ℂ) (P : ι → A) (eigenvalue : ι → ℝ) : A :=
  ∑ i, scalarResolventCoefficient z (eigenvalue i) • P i

/-- The scalar Green function `(z - ε)⁻¹` (Geng et al., arXiv:2105.12461, after
Eq. (14)) is continuous along any joint path avoiding the pole at the evaluation point.
In particular a nonzero imaginary regulator permits real-part resonance. -/
theorem continuousAt_scalarResolventCoefficient
    {α : Type*} [TopologicalSpace α] {x : α} {z : α → ℂ} {ε : α → ℝ}
    (hz : ContinuousAt z x) (hε : ContinuousAt ε x) (hne : z x ≠ (ε x : ℂ)) :
    ContinuousAt (fun y => scalarResolventCoefficient (z y) (ε y)) x := by
  have hd := hz.sub hε.ofReal
  refine (hd.inv₀ (sub_ne_zero.mpr hne)).congr ?_
  filter_upwards [hd.eventually_ne (sub_ne_zero.mpr hne)] with y hy
  exact (scalarResolventCoefficient_eq_inv _ _ hy).symm

/-- Off the pole either spectral side tends to the ordinary real-energy resolvent. -/
theorem tendsto_scalarResolventCoefficient_spectralParameter_zero
    (side : SpectralSide) (probeEnergy eigenvalue : ℝ)
    (hprobe : probeEnergy ≠ eigenvalue) :
    Filter.Tendsto
      (fun broadening : ℝ =>
        scalarResolventCoefficient (spectralParameter side probeEnergy broadening) eigenvalue)
      (nhds 0) (nhds (scalarResolventCoefficient (probeEnergy : ℂ) eigenvalue)) := by
  have h := continuousAt_scalarResolventCoefficient (x := (0 : ℝ))
    (z := spectralParameter side probeEnergy) (ε := fun _ => eigenvalue)
    (by unfold spectralParameter spectralParameterOfRegulator SpectralSide.regulator; fun_prop)
    continuousAt_const (fun e => hprobe (by simpa using congrArg Complex.re e))
  simpa [spectralParameter, spectralParameterOfRegulator, SpectralSide.regulator] using h.tendsto

/-- A resolvent with arbitrary nonzero signed regulator acts on a Hamiltonian eigenvector by the
corresponding scalar resolvent factor. -/
theorem resolvent_spectralParameterOfRegulator_apply_eigenvector
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    {v : H} {eigenvalue : ℝ}
    (hv : hamiltonian v = (eigenvalue : ℂ) • v)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    resolvent hamiltonian (spectralParameterOfRegulator energy regulator) v =
      (spectralParameterOfRegulator energy regulator - (eigenvalue : ℂ))⁻¹ • v := by
  exact QuantumTheory.resolvent_apply_eigenvector hamiltonian _ _
    (spectralParameterOfRegulator_not_mem_spectrum hamiltonian hself energy regulator hregulator)
    (spectralParameterOfRegulator_sub_real_ne_zero energy regulator eigenvalue hregulator) hv

/-- A finite real-energy projector expansion equals the canonical resolvent at every nonzero
signed regulator. Model adapters supply only completeness and the Hamiltonian's diagonal action. -/
theorem resolvent_spectralParameterOfRegulator_eq_sum
    {ι : Type*} [Fintype ι]
    (hamiltonian : H →L[ℂ] H) (hself : IsSelfAdjoint hamiltonian)
    (P : ι → H →L[ℂ] H) (eigenvalue : ι → ℝ)
    (hcomplete : ∑ i, P i = 1)
    (haction : ∀ i, hamiltonian * P i = (eigenvalue i : ℂ) • P i)
    (energy regulator : ℝ) (hregulator : regulator ≠ 0) :
    resolvent hamiltonian (spectralParameterOfRegulator energy regulator) =
      spectralProjectorResolvent (spectralParameterOfRegulator energy regulator) P eigenvalue := by
  rw [Algebra.resolvent_eq_sum_inv_smul_of_diagonal_action
    hamiltonian P (fun i => (eigenvalue i : ℂ)) hcomplete haction _
    (spectralParameterOfRegulator_not_mem_spectrum hamiltonian hself energy regulator hregulator)
    (fun i => spectralParameterOfRegulator_sub_real_ne_zero energy regulator (eigenvalue i) hregulator),
    spectralProjectorResolvent]
  apply Finset.sum_congr rfl
  intro i _
  rw [scalarResolventCoefficient_eq_inv _ _ (spectralParameterOfRegulator_sub_real_ne_zero
    energy regulator (eigenvalue i) hregulator)]

end
end Transport
end QuantumTheory
