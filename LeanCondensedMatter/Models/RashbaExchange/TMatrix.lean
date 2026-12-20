import LeanCondensedMatter.Math.Analysis.Fourier.AngularHarmonics
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Disorder.TMatrix
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Self-consistent T-matrix equation at a finite momentum cutoff

Onoda, Sugimoto and Nagaosa, arXiv:0712.0210, (17), (25)–(26), (A4), (B1).
Use `MassiveDirac.Onoda.Slice.toRashba` for the fixed-p_z model: the exchange
splitting is −Δ₀ and the isotropic quadratic dispersion stays in the Dyson shift.
The spectral energy z includes the chemical potential, with positive imaginary
part for retarded and negative for advanced data. The physical disk uses a positive
cutoff and ℏ > 0. The algebra also applies to oriented radial intervals.

The axial ansatz is a restriction on the trial self-energy, not a uniqueness
claim. No existence, iteration convergence or zero-width limit is assumed.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.Transport InternalSpace AngularHarmonics

noncomputable section

/-- Zero-field Dyson loop with a supplied momentum-independent self-energy.
The angular integral and radial Jacobian implement (A4); the inverse is physical
where the Dyson shift is nonsingular. -/
def localGreenMatrix (H : HamiltonianParameters) (z : ℂ) (selfEnergy : PauliMatrix)
    (hbar cutoff : ℝ) : PauliMatrix := fun i j =>
  (momentumMeasurePrefactor hbar : ℂ) *
    ∫ p in (0 : ℝ)..cutoff, (p : ℂ) *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (z • (1 : PauliMatrix) -
          hamiltonian H (p * Real.cos θ) (p * Real.sin θ) - selfEnergy)⁻¹ i j

private theorem angular_dyson (H : HamiltonianParameters)
    (z s₀ sz : ℂ) (p : ℝ) (i j : Fin 2) :
    let a := z - ((p ^ 2 / (2 * H.effectiveMass) : ℝ) : ℂ) - s₀
    let b := (H.exchangeSplitting : ℂ) + sz
    let c := ((H.rashbaVelocity * p : ℝ) : ℂ)
    let d := a ^ 2 - c ^ 2 - b ^ 2
    d ≠ 0 →
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (z • (1 : PauliMatrix) -
          hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
          (s₀ • (1 : PauliMatrix) + sz • pauliZ))⁻¹ i j) =
        ((2 * Real.pi : ℝ) : ℂ) *
          (d⁻¹ * a * (1 : PauliMatrix) i j + d⁻¹ * b * pauliZ i j) := by
  intro a b c d hd
  let harmonics : AngularHarmonicCoefficients ℂ :=
    ⟨d⁻¹ * a * (1 : PauliMatrix) i j + d⁻¹ * b * pauliZ i j,
      -(d⁻¹ * c * pauliY i j), d⁻¹ * c * pauliX i j, 0, 0⟩
  refine Eq.trans ?_ (show (∫ θ in (0 : ℝ)..(2 * Real.pi), harmonics.eval θ) = _
    from by simpa only [Complex.real_smul, harmonics] using harmonics.integral_eval)
  apply intervalIntegral.integral_congr
  intro θ _
  dsimp only
  let x := c * (Real.sin θ : ℂ)
  let y := -c * (Real.cos θ : ℂ)
  have htrig : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hden : a ^ 2 - x ^ 2 - y ^ 2 - b ^ 2 = d := by
    simp only [d, x, y, neg_mul, neg_sq, mul_pow, sub_sub, ← mul_add, htrig, mul_one]
  have hk : kineticEnergy H (p * Real.cos θ) (p * Real.sin θ) =
      p ^ 2 / (2 * H.effectiveMass) := by
    rw [kineticEnergy, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hshift : z • (1 : PauliMatrix) -
      hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
      (s₀ • (1 : PauliMatrix) + sz • pauliZ) =
      a • (1 : PauliMatrix) - (x • pauliX + y • pauliY + b • pauliZ) := by
    rw [hamiltonian, hk, pauliCombination_eq_components]
    simp only [rashbaPauliCoefficients, a, b, x, y, c, Complex.ofReal_neg, Complex.ofReal_mul]
    module
  have hinv := pauliShiftMatrix_mul_closedInverse a x y b (by rw [hden]; exact hd)
  rw [hden] at hinv
  rw [hshift, Matrix.inv_eq_right_inv hinv]
  simp [harmonics, AngularHarmonicCoefficients.eval, x, y]
  ring

/-- For the axial trial Σ = s₀ I + sz σ_z, the full matrix fixed-point problem
is equivalent to two scalar integral equations and a nonzero impurity determinant.
The same trial coefficients enter the dressed resolvent and the left-hand side.
The channel numerators are those of (B1a,b), with b = −Δ₀ + sz on the Onoda slice. -/
theorem selfConsistentTMatrix_iff (H : HamiltonianParameters)
    (n u hbar cutoff : ℝ) (z s₀ sz : ℂ) :
    let S := s₀ • (1 : PauliMatrix) + sz • pauliZ
    let G := localGreenMatrix H z S hbar cutoff
    let a (p : ℝ) := z - ((p ^ 2 / (2 * H.effectiveMass) : ℝ) : ℂ) - s₀
    let b := (H.exchangeSplitting : ℂ) + sz
    let d (p : ℝ) := a p ^ 2 - ((H.rashbaVelocity * p : ℝ) : ℂ) ^ 2 - b ^ 2
    let w (p : ℝ) := (p : ℂ) * (d p)⁻¹
    let g₀ := (fullAngleMomentumMeasurePrefactor hbar : ℂ) *
      ∫ p in (0 : ℝ)..cutoff, w p * a p
    let gz := (fullAngleMomentumMeasurePrefactor hbar : ℂ) *
      ∫ p in (0 : ℝ)..cutoff, w p * b
    let D := (1 - (u : ℂ) * g₀) ^ 2 - ((u : ℂ) * gz) ^ 2
    (∀ p ∈ Set.uIcc 0 cutoff, d p ≠ 0) →
    ((∃ h : IsUnit (1 - (u : ℂ) • G), S = scalarImpuritySelfEnergy n u G h) ↔
      D ≠ 0 ∧ s₀ = n * (u : ℂ) * (1 - u * g₀) / D ∧
        sz = n * (u : ℂ) * (u * gz) / D) := by
  intro S G a b d w g₀ gz D hd
  have ha : Continuous a := by unfold a; fun_prop
  have hw : ContinuousOn w (Set.uIcc 0 cutoff) := by
    have hdc : Continuous d := by unfold d; fun_prop
    exact Complex.continuous_ofReal.continuousOn.mul (hdc.continuousOn.inv₀ hd)
  have hG : G = g₀ • (1 : PauliMatrix) + gz • pauliZ := by
    funext i j
    have hrad :
        (∫ p in (0 : ℝ)..cutoff, (p : ℂ) *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (z • (1 : PauliMatrix) - hamiltonian H (p * Real.cos θ) (p * Real.sin θ) -
              S)⁻¹ i j) =
        ((2 * Real.pi : ℝ) : ℂ) * ∫ p in (0 : ℝ)..cutoff,
          (w p * a p * (1 : PauliMatrix) i j + w p * b * pauliZ i j) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro p hp
      dsimp only
      unfold S
      rw [angular_dyson H z s₀ sz p i j (hd p hp)]
      change (p : ℂ) * (((2 * Real.pi : ℝ) : ℂ) *
        ((d p)⁻¹ * a p * (1 : PauliMatrix) i j + (d p)⁻¹ * b * pauliZ i j)) = _
      unfold w
      ring
    have h₀ : IntervalIntegrable (fun p => w p * a p) MeasureTheory.volume 0 cutoff :=
      (hw.mul ha.continuousOn).intervalIntegrable
    have hz : IntervalIntegrable (fun p => w p * b) MeasureTheory.volume 0 cutoff :=
      hw.intervalIntegrable.mul_const b
    unfold G localGreenMatrix
    rw [hrad, intervalIntegral.integral_add
      (h₀.mul_const ((1 : PauliMatrix) i j)) (hz.mul_const (pauliZ i j)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g₀, gz,
      fullAngleMomentumMeasurePrefactor, Complex.ofReal_mul]
    ring
  let α : ℂ := 1 - (u : ℂ) * g₀
  let β : ℂ := (u : ℂ) * gz
  have hshift : 1 - (u : ℂ) • G = α • (1 : PauliMatrix) - β • pauliZ := by
    rw [hG]
    unfold α β
    module
  have hunit : IsUnit (1 - (u : ℂ) • G) ↔ D ≠ 0 := by
    have hdet : (α • (1 : PauliMatrix) - β • pauliZ).det = D := by
      simp [Matrix.det_fin_two, pauliZ, D, α, β]
      ring
    rw [hshift, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]
  have hchannels (h : IsUnit (1 - (u : ℂ) • G)) :
      scalarImpuritySelfEnergy n u G h =
        (n * (u : ℂ) * α / D) • (1 : PauliMatrix) +
          (n * (u : ℂ) * β / D) • pauliZ := by
    rw [scalarImpuritySelfEnergy, scalarImpurityTMatrix, ← Ring.inverse_of_isUnit h,
      ← Matrix.nonsing_inv_eq_ringInverse, hshift, Matrix.inv_eq_right_inv (by
        simpa [D, α, β] using pauliShiftMatrix_mul_closedInverse α 0 0 β
          (by simpa [D, α, β] using hunit.mp h))]
    simp only [div_eq_mul_inv]
    module
  constructor
  · rintro ⟨h, heq⟩
    rw [hchannels h] at heq
    have hcoords : ((s₀, Pi.single .z sz) : ℂ × (PauliAxis → ℂ)) =
        (n * (u : ℂ) * α / D, Pi.single PauliAxis.z (n * (u : ℂ) * β / D)) := by
      apply pauliAffineCoordinates.symm.injective
      change s₀ • (1 : PauliMatrix) + pauliCombination (Pi.single .z sz) =
        _ • (1 : PauliMatrix) + pauliCombination (Pi.single .z _)
      simpa [S, pauliCombination_eq_components, Pi.single_apply, pauliBasis] using heq
    exact ⟨hunit.mp h, congrArg Prod.fst hcoords, by
      simpa using congrArg (fun p : ℂ × (PauliAxis → ℂ) => p.2 .z) hcoords⟩
  · rintro ⟨hD, hs₀, hsz⟩
    refine ⟨hunit.mpr hD, ?_⟩
    rw [hchannels]
    change s₀ • (1 : PauliMatrix) + sz • pauliZ = _
    rw [← hs₀, ← hsz]

end
end QuantumTheory.Models.RashbaExchange
