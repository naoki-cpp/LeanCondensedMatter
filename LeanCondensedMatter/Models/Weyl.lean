import LeanCondensedMatter.Models.Weyl.Node
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.TraceKernel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option linter.style.header false

/-!
# Finite-width response of a single Weyl node

The regulator is a node-centred cube in wave-vector space with a constant
positive Green-function half-width. Neither choice follows from a lattice.
Only the conventional Smrčka–Středa I primitive at the chemical potential
is integrated, not the II term or a universal Hall conductivity.
-/

namespace QuantumTheory.Models.Weyl

open InternalSpace Transport MeasureTheory ContinuousLinearMap

noncomputable section

/-- Clean single-node response with independent energy and wave-vector regulators. -/
structure Parameters where
  /-- Local cone at the centre of the integration cube. -/
  node : Node
  /-- Reduced Planck constant for converting wave-vector derivatives to velocities. -/
  hbar : ℝ
  hbar_pos : 0 < hbar
  /-- Carrier charge Q, negative for electrons. -/
  signedCharge : ℝ
  /-- Probe energy μ measured from the crossing. -/
  chemicalPotential : ℝ
  /-- Constant imaginary half-width η in the shifts μ ± iη. -/
  broadening : ℝ
  broadening_pos : 0 < broadening
  /-- Half-width Λ of the cube along each wave-vector axis. -/
  cutoff : ℝ
  cutoff_pos : 0 < cutoff

namespace Parameters

variable (p : Parameters)

private abbrev Op := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)

/-- Hamiltonian on the two-level Hilbert space, at displacement q = k − k₀. -/
def hamiltonianOperator (q : ℝ × ℝ × ℝ) : Op :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    (p.node.hamiltonian fun i => p.node.position i + pauliAxisComponent i q.1 q.2.1 q.2.2)

/-- For wave-vector coordinates the velocity operator is ∂ᵢH/ℏ. -/
def velocityOperator (i : PauliAxis) : Op :=
  (p.hbar : ℂ)⁻¹ • (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
    (p.node.hamiltonianDerivative i)

/-- Minimal coupling k ↦ k − Q A/ℏ gives Jᵢ = Q vᵢ, including the sign of the charge
([Nourafkan and Tremblay, Eqs. (1), (4)](https://arxiv.org/pdf/1807.03852#page=2)). -/
def currentOperator (i : PauliAxis) : Op :=
  (p.signedCharge : ℂ) • p.velocityOperator i

/-- Common retarded/advanced resolvent at the Fermi energy; no zero-width limit. -/
def green (s : SpectralSide) (q : ℝ × ℝ × ℝ) : Op :=
  spectralResolvent s (p.hamiltonianOperator q) p.chemicalPotential p.broadening

/-- A positive width keeps both Green operators continuous even at the crossing. -/
theorem continuous_green (s : SpectralSide) : Continuous (p.green s) := by
  have hH : Continuous p.hamiltonianOperator := by
    unfold hamiltonianOperator
    simp only [Node.hamiltonian, pauliCombination_eq_components,
      Node.coefficients, pauliAxisComponent, map_add, map_smul]
    fun_prop
  let z := spectralParameter s p.chemicalPotential p.broadening
  have hz : z.im ≠ 0 := by
    unfold z
    rw [spectralParameter_im]
    exact s.regulator_ne_zero p.broadening_pos.ne'
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have hs : IsSelfAdjoint (p.hamiltonianOperator q) :=
    (pauliCombination_ofReal_isHermitian (p.node.coefficients
      (fun i => p.node.position i + pauliAxisComponent i q.1 q.2.1 q.2.2))).isSelfAdjoint.map
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  have hu : IsUnit (algebraMap ℂ Op z - p.hamiltonianOperator q) :=
    spectrum.notMem_iff.mp (not_mem_spectrum_of_isSelfAdjoint_of_im_ne_zero _ hs z hz)
  have hc : Continuous (fun q => algebraMap ℂ Op z - p.hamiltonianOperator q) :=
    continuous_const.sub hH
  exact (NormedRing.inverse_continuousAt hu.unit).comp_of_eq hc.continuousAt rfl

/-- Conventional I weight multiplying −f′ at μ: RA minus the RR/AA half-sum,
[Bonbien and Manchon, Eq. (6)](https://arxiv.org/pdf/2005.04678#page=2).
The two vertices already include the signed charge. -/
def stredaIKernel (i j : PauliAxis) (q : ℝ × ℝ × ℝ) : ℂ :=
  suppliedGreenStredaIPrimitiveTraceKernel (p.currentOperator i) (p.green .retarded q)
    (p.currentOperator j) (p.green .advanced q)

theorem continuous_stredaIKernel (i j : PauliAxis) : Continuous (p.stredaIKernel i j) := by
  have hR := p.continuous_green .retarded
  have hA := p.continuous_green .advanced
  unfold stredaIKernel suppliedGreenStredaIPrimitiveTraceKernel sameSideVertexTraceRemainder
    twoGreenVertexTraceKernel
  fun_prop

/-- Half-width Λ about the node, in one Cartesian coordinate. -/
def window : Set ℝ := Set.Icc (-p.cutoff) p.cutoff

/-- Absolute integrability on the actual three-dimensional cutoff domain. -/
theorem integrableOn_stredaIKernel (i j : PauliAxis) :
    IntegrableOn (p.stredaIKernel i j) (p.window ×ˢ p.window ×ˢ p.window) :=
  (p.continuous_stredaIKernel i j).continuousOn.integrableOn_compact
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))

/-- Per-volume conventional I contribution at μ, with d³k/(2π)³ counted once.
The shift to q = k − k₀ leaves the wave-vector normalization unchanged. -/
def stredaI (i j : PauliAxis) : ℂ :=
  (bastinStredaConductivityNormalization p.hbar (1 / (2 * Real.pi) ^ 3) : ℂ) *
    ∫ q in p.window ×ˢ p.window ×ˢ p.window, p.stredaIKernel i j q

/-- Fubini gives the three Cartesian integrals of the common trace primitive.
The third coordinate is integrated, not held fixed as a two-dimensional mass. -/
theorem stredaI_eq_iterated (i j : PauliAxis) :
    p.stredaI i j =
      (bastinStredaConductivityNormalization p.hbar (1 / (2 * Real.pi) ^ 3) : ℂ) *
        ∫ qx in p.window, ∫ qy in p.window, ∫ qz in p.window,
          regularizedStredaSurfacePrimitiveTrace (p.hamiltonianOperator (qx, qy, qz))
            (p.currentOperator i) (p.currentOperator j) p.chemicalPotential p.broadening := by
  rw [stredaI, Measure.volume_eq_prod, setIntegral_prod _ (p.integrableOn_stredaIKernel i j)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  have h : IntegrableOn (fun yz : ℝ × ℝ => p.stredaIKernel i j (x, yz))
      (p.window ×ˢ p.window) :=
    ((p.continuous_stredaIKernel i j).comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  rw [Measure.volume_eq_prod, setIntegral_prod _ h]
  simp only [regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen, stredaIKernel, green,
    retardedResolvent, advancedResolvent]

end Parameters
end
end QuantumTheory.Models.Weyl
