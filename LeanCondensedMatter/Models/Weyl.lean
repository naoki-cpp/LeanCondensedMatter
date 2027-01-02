import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Hall.Intrinsic.Conductivity
import LeanCondensedMatter.Models.Weyl.Node
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.TraceKernel
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option linter.style.header false

/-!
# Weyl nodes, Dirac slices and Hall response

For the single-node response the regulator is a node-centred cube in wave-vector space with a constant
positive Green-function half-width. Neither choice follows from a lattice.
Only the conventional Smrčka–Středa I primitive at the chemical potential
is integrated, not the II term or a universal Hall conductivity.
-/

namespace QuantumTheory.Models.Weyl

open InternalSpace Transport MeasureTheory ContinuousLinearMap

noncomputable section

namespace Node

variable (n : Node) (v sx sy : ℝ)

/-- Fixed-z Dirac slice in rescaled coordinates pᵢ = sᵢ (kᵢ − k₀ᵢ).
For equal transverse slopes take sx = sy = ℏ to recover physical momentum.
For unequal slopes the coordinates absorb anisotropy and may reverse orientation.
The mass is the signed longitudinal Pauli coefficient. -/
theorem hamiltonian_eq_diracSlice (k : PauliAxis → ℝ)
    (hx : n.slope .x = v * sx) (hy : n.slope .y = v * sy) :
    n.hamiltonian k = MassiveDirac.hamiltonian v (n.coefficients k .z)
      (sx * (k .x - n.position .x)) (sy * (k .y - n.position .y)) := by
  unfold hamiltonian MassiveDirac.hamiltonian
  apply congrArg pauliCombination
  funext i
  cases i <;> simp [coefficients, MassiveDirac.diracPauliCoefficients,
    pauliAxisComponent, hx, hy, mul_assoc]

/-- The slice dispersion agrees even at the crossing. -/
theorem energy_eq_diracSlice (k : PauliAxis → ℝ)
    (hx : n.slope .x = v * sx) (hy : n.slope .y = v * sy) :
    n.energy k = MassiveDirac.energy v (n.coefficients k .z)
      (sx * (k .x - n.position .x)) (sy * (k .y - n.position .y)) := by
  unfold energy MassiveDirac.energy MassiveDirac.energySq coefficients
  rw [hx, hy]
  congr 1
  ring

/-- Pull back the Dirac Berry two-form to the transverse wave-vector plane.
The signed Jacobian is sx * sy, including ℏ² in physical momentum coordinates. -/
theorem berryCurvature_z_eq_diracSlice (k : {k // k ≠ n.position}) (b : TwoBand)
    (hx : n.slope .x = v * sx) (hy : n.slope .y = v * sy) :
    have _hE := n.energy_ne_zero k
    n.berryCurvature k b .z = sx * sy * MassiveDirac.berryCurvature b v
      (n.coefficients k.val .z) (sx * (k.val .x - n.position .x))
      (sy * (k.val .y - n.position .y)) := by
  intro hE
  have h := n.berryCurvature_eq k b .z
  rw [h, MassiveDirac.berryCurvature, ← n.energy_eq_diracSlice v sx sy k.val hx hy,
    chirality, sign_mul_abs, coefficients, hx, hy]
  simp only [hE, ↓reduceIte]
  ring

end Node

/-- A simple zero of the longitudinal mass gives a Weyl cone. The transverse
coefficients are exact. The remaining mass error vanishes to first order.
This is the local step in the slice construction of
[Burkov and Balents](https://arxiv.org/abs/1105.5138). -/
theorem node_of_simple_mass_zero {M : ℝ → ℝ} {a d ax ay : ℝ}
    (hx : ax ≠ 0) (hy : ay ≠ 0) (ha : M a = 0)
    (hM : HasDerivAt M d a) (hd : d ≠ 0) :
    ∃ n : Node, n.position = (fun i => pauliAxisComponent i 0 0 a) ∧
      n.slope = (fun i => pauliAxisComponent i ax ay d) ∧
      (let r := fun z => M z - n.coefficients (fun i => pauliAxisComponent i 0 0 z) .z
       r a = 0 ∧ HasDerivAt r 0 a) ∧
      n.chirality = SignType.sign (ax * ay * d) := by
  let n : Node :=
    { position := fun i => pauliAxisComponent i 0 0 a
      slope := fun i => pauliAxisComponent i ax ay d
      slope_ne_zero := by
        intro i
        cases i <;> simp [pauliAxisComponent, hx, hy, hd] }
  refine ⟨n, rfl, rfl, ?_, rfl⟩
  constructor
  · simp [n, Node.coefficients, pauliAxisComponent, ha]
  · change HasDerivAt (fun z => M z - d * (z - a)) 0 a
    have h := hM.sub (((hasDerivAt_id' a).sub_const a).const_mul d)
    rw [mul_one, sub_self] at h
    exact h

/-- The continuum mass (z − a)(z − b) has precisely two zeros, with opposite
local chiralities for any common nonzero signed transverse slopes. -/
theorem quadratic_mass_node_pair {a b ax ay : ℝ} (hab : a < b)
    (hx : ax ≠ 0) (hy : ay ≠ 0) :
    let M := fun z : ℝ => (z - a) * (z - b)
    (∀ z, M z = 0 ↔ z = a ∨ z = b) ∧
    ∃ l r : Node,
      l.position = (fun i => pauliAxisComponent i 0 0 a) ∧
      r.position = (fun i => pauliAxisComponent i 0 0 b) ∧
      l.slope = (fun i => pauliAxisComponent i ax ay (a - b)) ∧
      r.slope = (fun i => pauliAxisComponent i ax ay (b - a)) ∧
      l.chirality = -r.chirality := by
  intro M
  have h (z : ℝ) : HasDerivAt M (1 * (z - b) + (z - a) * 1) z :=
    ((hasDerivAt_id' z).sub_const a).mul ((hasDerivAt_id' z).sub_const b)
  have hl : HasDerivAt M (a - b) a := by simpa using h a
  have hr : HasDerivAt M (b - a) b := by simpa using h b
  obtain ⟨l, pl, sl, _, cl⟩ := node_of_simple_mass_zero hx hy (show M a = 0 by simp [M]) hl
    (sub_ne_zero.mpr hab.ne)
  obtain ⟨r, pr, sr, _, cr⟩ := node_of_simple_mass_zero hx hy (show M b = 0 by simp [M]) hr
    (sub_ne_zero.mpr hab.ne.symm)
  refine ⟨by simp [M, sub_eq_zero], l, r, pl, pr, sl, sr, ?_⟩
  rw [cl, cr, ← neg_sub b a, mul_neg, Left.sign_neg]

private theorem slice_plateau_ae {a b G : ℝ} (σ : ℝ → ℝ)
    (hs : ∀ z, z ≠ a → z ≠ b → σ z = if a < z ∧ z < b then G else 0) :
    (σ =ᵐ[volume] (Set.Ioo a b).indicator (fun _ => G)) ∧ Integrable σ := by
  have he : σ =ᵐ[volume] (Set.Ioo a b).indicator (fun _ => G) := by
    have hz (c : ℝ) : ∀ᵐ z ∂(volume : Measure ℝ), z ≠ c := by simp [ae_iff]
    filter_upwards [hz a, hz b] with z za zb
    rw [hs z za zb]
    simp only [Set.indicator, Set.mem_Ioo]
  refine ⟨he, ?_⟩
  have hi : IntegrableOn (fun _ : ℝ => G) (Set.Ioo a b) :=
    integrableOn_const measure_Ioo_lt_top.ne
  exact (hi.integrable_indicator measurableSet_Ioo).congr he.symm

/-- Conditional two-node Hall response, following the slice integral of
[Burkov and Balents](https://arxiv.org/abs/1105.5138). Extend the slice conductance
by zero outside the Brillouin interval. In right-handed axes with σxy = jx/Ey,
G = e²/h corresponds to a change of −1 in the occupied Berry weight W
under the MassiveDirac convention σxy = −W e²/h.
The plateau and zero background are global inputs. Neither gapless slice
requires a prescribed value. -/
theorem hall_of_slice_plateau {a b G : ℝ} (hab : a < b) (σ : ℝ → ℝ)
    (hs : ∀ z, z ≠ a → z ≠ b → σ z = if a < z ∧ z < b then G else 0) :
    have _hint : Integrable σ := (slice_plateau_ae σ hs).2
    (∫ z, σ z) / (2 * Real.pi) = G * (b - a) / (2 * Real.pi) := by
  intro _hint
  have he := (slice_plateau_ae σ hs).1
  have _hi := _hint.congr he
  rw [integral_congr_ae he, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le hab.le, smul_eq_mul, mul_comm (b - a)]

open MassiveDirac in
/-- At a nonzero mass the occupied band-edge Berry weight is sign(m)/2.
Subtract the positive-mass reference at the same gap. With σxy = −(e²/h) W
the negative-mass slice gains one conductance quantum. This uses the UV
limit on each slice. At zero mass the two identical terms cancel. -/
theorem relative_hall_of_mass_sign (e hbar m : ℝ) (hhbar : hbar ≠ 0) :
    intrinsicHallConductivity e hbar m |m| hhbar -
      intrinsicHallConductivity e hbar |m| |m| hhbar =
        if m < 0 then e ^ 2 / planckConstantFromReduced hbar else 0 := by
  rcases lt_or_ge m 0 with hn | hn
  · have ha := abs_ne_zero.mpr hn.ne
    rw [ite_eq_left hn, intrinsicHallConductivity_eq_massiveDirac e hbar m |m| hhbar ha,
      intrinsicHallConductivity_eq_massiveDirac e hbar |m| |m| hhbar ha, div_self ha,
      abs_of_neg hn, div_neg, div_self hn.ne]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [ite_eq_right (not_lt_of_ge hn), abs_of_nonneg hn, sub_self]

open MassiveDirac Filter in
/-- At common chemical potential μ = 0 take the cutoff limit on each slice first.
Relative Hall response of the quadratic mass family in positively oriented
transverse coordinates. The two zeros impose no condition on the integral.
The reference removes the common background without fixing a lattice Chern number. -/
theorem quadratic_mass_relative_hall {a b : ℝ} (hab : a < b)
    (e hbar : ℝ) (hhbar : hbar ≠ 0) :
    let M := fun z : ℝ => (z - a) * (z - b)
    let σ := fun z => intrinsicHallConductivity e hbar (M z) |M z| hhbar -
      intrinsicHallConductivity e hbar |M z| |M z| hhbar
    have hs : ∀ z, z ≠ a → z ≠ b →
        σ z = if a < z ∧ z < b then e ^ 2 / planckConstantFromReduced hbar else 0 := by
      intro z _ _
      have h : ¬ (z < a ∧ b < z) := fun h => (not_lt_of_ge hab.le) (h.2.trans h.1)
      simp only [σ, relative_hall_of_mass_sign, M, mul_neg_iff, sub_pos, sub_neg, h, or_false]
    have _hint : Integrable σ := (slice_plateau_ae σ hs).2
    (∀ z, Tendsto (fun Λ => intrinsicHallConductivityCutoff e hbar (M z) 0 hhbar Λ -
      intrinsicHallConductivityCutoff e hbar |M z| 0 hhbar Λ) atTop (nhds (σ z))) ∧
    (∫ z, σ z) / (2 * Real.pi) =
      (e ^ 2 / planckConstantFromReduced hbar) * (b - a) / (2 * Real.pi) := by
  intro M σ hs _hint
  refine ⟨fun z => ?_, hall_of_slice_plateau hab σ hs⟩
  have h (m : ℝ) := tendsto_intrinsicHallConductivityCutoff_at_chemicalPotential e hbar m 0 hhbar
  simpa only [abs_zero, abs_abs, max_eq_left (abs_nonneg (M z)), σ] using
    (h (M z)).sub (h |M z|)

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

/-- At fixed positive width the Green operators are norm-continuous in momentum even at the
crossing; see [Teschl, Cor. 6.35](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf#page=167)
for norm-resolvent convergence of bounded self-adjoint operators. -/
theorem continuous_green (s : SpectralSide) : Continuous (p.green s) := by
  have hH : Continuous p.hamiltonianOperator := by
    unfold hamiltonianOperator
    simp only [Node.hamiltonian, pauliCombination_eq_components,
      Node.coefficients, pauliAxisComponent, map_add, map_smul]
    fun_prop
  have hs (q : ℝ × ℝ × ℝ) : IsSelfAdjoint (p.hamiltonianOperator q) :=
    (pauliCombination_ofReal_isHermitian (p.node.coefficients
      (fun i => p.node.position i + pauliAxisComponent i q.1 q.2.1 q.2.2))).isSelfAdjoint.map
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
  exact continuous_resolvent_of_isSelfAdjoint hH hs p.chemicalPotential _
    (s.regulator_ne_zero p.broadening_pos.ne')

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

private theorem integrableOn_z (f : ℝ × ℝ × ℝ → ℂ) (hf : Continuous f) (x y : ℝ) :
    Integrable (fun z => f (x, y, z)) (volume.restrict p.window) :=
  (hf.comp (show Continuous fun z : ℝ => (x, y, z) by fun_prop)).continuousOn.integrableOn_compact
    isCompact_Icc

private theorem continuous_integral_z (f : ℝ × ℝ × ℝ → ℂ) (hf : Continuous f) :
    have _hz := p.integrableOn_z f hf
    Continuous (fun q : ℝ × ℝ => ∫ z in p.window, f (q.1, q.2, z)) := by
  intro hz
  apply continuous_parametric_integral_of_continuous
    (f := fun q : ℝ × ℝ => fun z : ℝ => f (q.1, q.2, z)) _ isCompact_Icc
  unfold Function.uncurry
  fun_prop

/-- Fubini gives the three Cartesian integrals of the common trace primitive.
The third coordinate is integrated, not held fixed as a two-dimensional mass. -/
theorem stredaI_eq_iterated (i j : PauliAxis) :
    let f := fun q => regularizedStredaSurfacePrimitiveTrace (p.hamiltonianOperator q)
      (p.currentOperator i) (p.currentOperator j) p.chemicalPotential p.broadening
    have hc : Continuous f := by
      simp only [f, regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen, retardedResolvent,
        advancedResolvent]
      exact p.continuous_stredaIKernel i j
    have _hz := p.integrableOn_z f hc
    have hg : Continuous (fun q : ℝ × ℝ => ∫ z in p.window, f (q.1, q.2, z)) :=
      p.continuous_integral_z f hc
    have _hy (x : ℝ) : Integrable (fun y => ∫ z in p.window, f (x, y, z)) (volume.restrict p.window) :=
      (hg.comp (show Continuous fun y : ℝ => (x, y) by fun_prop)).continuousOn.integrableOn_compact
        isCompact_Icc
    have _hx : Integrable (fun x => ∫ y in p.window, ∫ z in p.window, f (x, y, z))
        (volume.restrict p.window) :=
      (continuous_parametric_integral_of_continuous
        (f := fun x y : ℝ => ∫ z in p.window, f (x, y, z)) (μ := volume)
        hg (show IsCompact p.window from isCompact_Icc)).continuousOn.integrableOn_compact isCompact_Icc
    p.stredaI i j =
      (bastinStredaConductivityNormalization p.hbar (1 / (2 * Real.pi) ^ 3) : ℂ) *
        ∫ qx in p.window, ∫ qy in p.window, ∫ qz in p.window, f (qx, qy, qz) := by
  intro f hc hz hg hy hx
  have h := p.integrableOn_stredaIKernel i j
  have hp := h
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hp
  have _hy : Integrable (fun x => ∫ y in p.window ×ˢ p.window, p.stredaIKernel i j (x, y))
      (volume.restrict p.window) := hp.integral_prod_left
  have _hslice (x : ℝ) : Integrable (fun y : ℝ × ℝ => p.stredaIKernel i j (x, y))
      (volume.restrict (p.window ×ˢ p.window)) :=
    ((p.continuous_stredaIKernel i j).comp
      (show Continuous fun y : ℝ × ℝ => (x, y) by fun_prop)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
  rw [stredaI, Measure.volume_eq_prod, setIntegral_prod _ h]
  congr 1
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have he : (fun y : ℝ × ℝ => p.stredaIKernel i j (x, y)) = fun y => f (x, y) := by
    funext y
    simp only [f, regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen, stredaIKernel, green,
      retardedResolvent, advancedResolvent]
  have hh := _hslice x
  rw [he] at hh
  have _hint : Integrable (fun y : ℝ × ℝ => f (x, y))
      (volume.restrict (p.window ×ˢ p.window)) := hh
  dsimp only
  rw [he, Measure.volume_eq_prod, setIntegral_prod _ hh]

end Parameters
end
end QuantumTheory.Models.Weyl
