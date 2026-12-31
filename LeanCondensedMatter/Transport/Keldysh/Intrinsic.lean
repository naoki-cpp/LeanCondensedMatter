import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Intrinsic reference for the linear Keldysh response

In the comparison of [Onoda et al., Fig. 2(b)](https://arxiv.org/pdf/cond-mat/0605580#page=3),
the reference keeps the equilibrium propagators and currents. Removing the field-induced
self-energies leaves only two same-side insertions in the difference of occupied traces.
The disk estimate uses a common cutoff and energy window.
-/

namespace QuantumTheory.Transport.Keldysh.LinearField

noncomputable section

open MeasureTheory ContinuousLinearMap
open Complex (I)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section
variable {M ι : Type*} (D : LinearField V M ι)

/-- Suppress both electric-field vertices, retaining the full equilibrium propagators. -/
def intrinsic : LinearField V M ι :=
  { D with surfaceSelfEnergy := fun _ _ => 0, fieldSelfEnergy := fun _ _ _ => 0 }

variable [FiniteDimensional ℂ V]

/-- The same-side response to the local field insertion alone. -/
def fieldTrace (i j : ι) (s : SpectralSide) (p : M) (E : ℝ) : ℂ :=
  twoGreenVertexTraceKernel (D.current i p) (D.green s p E)
    (D.fieldSelfEnergy s j E) (D.green s p E)

/-- The dressed energy derivatives cancel in the comparison at every
regular energy on the occupied window. -/
theorem occupied_sub_intrinsic (i j : ι) (a μ : ℝ) (p : M)
    (hd : ∀ E ∈ Set.uIcc a μ, ∀ s, DifferentiableAt ℝ (D.green s p) E)
    (E : ℝ) (hE : E ∈ Set.uIcc a μ) :
    D.occupied i j a μ p hd E - D.intrinsic.occupied i j a μ p hd E =
    I * (D.fieldTrace i j .retarded p E - D.fieldTrace i j .advanced p E) := by
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [occupied, dite_eq_left hE, lesserII]
  rw [trace_seaGreen, trace_seaGreen]
  simp only [spectralTrace, intrinsic, fieldTrace, twoGreenVertexTraceKernel, mul_zero, zero_mul, map_zero]
  ring

end

variable [FiniteDimensional ℂ V] {ι : Type*} (D : LinearField V (ℝ × ℝ) ι)

/-- Integrable occupied kernels with both same-side field insertions bounded by F. -/
structure SeaBound (i j : ι) (a μ P F : ℝ) : Prop where
  total : D.SeaDiskIntegrable i j a μ P
  reference : D.intrinsic.SeaDiskIntegrable i j a μ P
  field : ∀ p ∈ Set.uIcc 0 P, ∀ θ : ℝ, ∀ E ∈ Set.uIcc a μ, ∀ s,
      ‖D.fieldTrace i j s (p * Real.cos θ, p * Real.sin θ) E‖ ≤ F

/-- Integrate the field insertion bound over the occupied window and disk. -/
theorem norm_sigmaII_sub_intrinsic_le (i j : ι) {a μ hbar P F : ℝ} [NeZero hbar]
    (hP : 0 < P) (h : D.SeaBound i j a μ P F) :
    ‖D.sigmaII i j a μ hbar P h.total - D.intrinsic.sigmaII i j a μ hbar P h.reference‖ ≤
      |bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar)| *
        (P * (2 * F * |μ - a| * (2 * Real.pi)) * P) := by
  obtain ⟨h₁, h₂, hfield⟩ := h
  have hθ := h₁.disk.1
  have hθ₀ := h₂.disk.1
  unfold sigmaII diskConductivity diskIntegral
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← intervalIntegral.integral_sub h₁.disk.2 h₂.disk.2]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  conv_rhs => rhs; rw [← abs_of_pos hP, ← sub_zero P]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro p hp
  have hp' : p ∈ Set.uIcc 0 P := Set.Ioc_subset_Icc_self hp
  have hmem : p ∈ Set.Icc 0 P := (Set.uIcc_of_le hP.le) ▸ hp'
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmem.1,
    ← intervalIntegral.integral_sub (hθ p hp') (hθ₀ p hp')]
  refine mul_le_mul hmem.2 ?_ (norm_nonneg _) hP.le
  conv_rhs => rhs; rw [← abs_of_pos (by positivity : 0 < 2 * Real.pi), ← sub_zero (2 * Real.pi)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro θ _
  let x := p * Real.cos θ
  let y := p * Real.sin θ
  have ht := (h₁.energy (x, y)).integrable
  have hr := (h₂.energy (x, y)).integrable
  change ‖(∫ E in a..μ, D.occupied i j a μ (x, y) (h₁.energy _).differentiable E) -
    ∫ E in a..μ, D.intrinsic.occupied i j a μ (x, y) (h₂.energy _).differentiable E‖ ≤ _
  rw [← intervalIntegral.integral_sub ht hr]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro E hE
  have h := hfield p hp' θ E (Set.Ioc_subset_Icc_self hE)
  rw [occupied_sub_intrinsic _ _ _ _ _ _ _ _ (Set.Ioc_subset_Icc_self hE), norm_mul, Complex.norm_I, one_mul, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _) (h _))

variable (R : LinearField V (ℝ × ℝ) (Fin 2))

/-- Real, antisymmetric sheet response on the occupied interval [a, μ]. -/
def hall (a μ q hbar P : ℝ) [NeZero hbar] (hq : q ≠ 0)
    (hI : R.SurfaceIntegrable μ P) (hII : R.SeaIntegrable a μ P) : ℝ :=
  let σ : ConductivityTensor (Fin 2) := ⟨fun i j =>
    R.sigmaI i j μ hbar P (hI i j) + R.sigmaII i j a μ hbar P (hII i j)⟩
  (σ.dimensionlessPair q hbar hq).2.re

/-- A common bound on the two ordered sea corrections controls their
antisymmetric combination in units of the conductance quantum. -/
theorem hall_sea_le (q : ℝ) (hq : q ≠ 0) {a μ hbar P S : ℝ} [NeZero hbar]
    (ht : R.SeaIntegrable a μ P) (hr : R.intrinsic.SeaIntegrable a μ P)
    (h : ∀ i j, ‖R.sigmaII i j a μ hbar P (ht i j) -
      R.intrinsic.sigmaII i j a μ hbar P (hr i j)‖ ≤ S) :
    let L := dimensionlessSheetConductivity q hbar hq
    let T := fun i j => R.sigmaII i j a μ hbar P (ht i j)
    let T₀ := fun i j => R.intrinsic.sigmaII i j a μ hbar P (hr i j)
    |(L ((T 0 1 - T 1 0) / 2)).re - (L ((T₀ 0 1 - T₀ 1 0) / 2)).re| ≤ ‖L‖ * S := by
  intro L T T₀
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  have hnorm : ‖(2 : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr h₂
  rw [← Complex.sub_re, ← map_sub]
  apply (Complex.abs_re_le_norm _).trans
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [← sub_div, sub_sub_sub_comm, norm_div]
  apply (div_le_iff₀ (lt_of_le_of_ne' (norm_nonneg _) hnorm)).mpr
  rw [Complex.norm_ofNat]
  exact (norm_sub_le _ _).trans ((add_le_add (h 0 1) (h 1 0)).trans_eq (by ring))

end
end QuantumTheory.Transport.Keldysh.LinearField
