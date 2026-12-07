import LeanCondensedMatter.Math.RingTheory.Idempotents.Involution
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.Basic

set_option linter.style.header false

/-!
# Spectral projectors and interband algebra for the massive Dirac model

The gauge-independent band projectors connect the massive-Dirac Hamiltonian to the
generic spectral and Berry-geometry APIs. The interband energy gaps and gauge-independent
projector/velocity traces follow from the same spectral data.

For band sign `s = ±1` and positive-energy magnitude `E`, the spectral projector candidate is

```text
P_s = 1/2 (I + s H₀ / E).
```

The algebraic spectral identities below are stated away from the degeneracy `E = 0`.  No explicit
eigenvector gauge is introduced.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.TwoBand

noncomputable section

/-- Gauge-independent spectral projector candidate
`P_s = 1/2 (I + s H₀/E)` for the massive-Dirac band with sign `s`. -/
def bandProjector (band : TwoBand) (v m px py : ℝ) : Matrix2 :=
  (1 / 2 : ℂ) •
    ((1 : Matrix2) +
      (((bandSign band / energy v m px py : ℝ) : ℂ)) • hamiltonian v m px py)

/-- Pauli/Bloch form of the massive-Dirac band projector. This is the canonical spectral-layer
bridge from the model Hamiltonian to the shared internal-space Pauli algebra. -/
theorem bandProjector_eq_pauliCombination
    (band : TwoBand) (v m px py : ℝ) :
    bandProjector band v m px py =
      (1 / 2 : ℂ) •
        ((1 : Matrix2) +
          InternalSpace.pauliCombination
            ((((bandSign band / energy v m px py : ℝ) : ℂ)) •
              diracPauliCoefficients v m px py)) := by
  simp [bandProjector, hamiltonian_eq_pauliCombination]

/-- Each massive-Dirac band projector has trace one. -/
@[simp] theorem trace_bandProjector (band : TwoBand) (v m px py : ℝ) :
    Matrix.trace (bandProjector band v m px py) = 1 := by
  rw [bandProjector_eq_pauliCombination]
  exact InternalSpace.trace_half_one_add_pauliCombination _

/-- Away from the band degeneracy, the two band energies are distinct. -/
theorem bandEnergy_injective (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    Function.Injective (fun band : TwoBand => bandEnergy band v m px py) := by
  simpa only [bandEnergy, zero_add] using
    (TwoBand.shiftedEnergy_injective 0 (energy v m px py) hE)

/-- Away from the band degeneracy, `H₀ P_s = E_s P_s`. -/
theorem hamiltonian_mul_bandProjector (band : TwoBand) (v m px py : ℝ)
    (hE : energy v m px py ≠ 0) :
    hamiltonian v m px py * bandProjector band v m px py =
      ((bandEnergy band v m px py : ℝ) : ℂ) • bandProjector band v m px py := by
  have h := Algebra.quadratic_shift_mul_projector
    (hamiltonian v m px py) (((energy v m px py : ℝ) : ℂ))
    0 (((bandSign band : ℝ) : ℂ)) (by exact_mod_cast hE)
    (by simpa only [← energy_sq, Complex.ofReal_pow] using hamiltonian_mul_self v m px py)
    (by exact_mod_cast bandSign_sq band)
  simpa [bandProjector, bandEnergy] using h

/-- Away from the Dirac degeneracy, the matrix band projectors are a complete
orthogonal family. Their completeness also holds at zero energy by
`TwoBand.sum_quadraticProjector_eq_one`. -/
theorem bandProjector_completeOrthogonalIdempotents
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    CompleteOrthogonalIdempotents
      (fun band : TwoBand => bandProjector band v m px py) := by
  exact TwoBand.quadraticProjector_completeOrthogonalIdempotents
    (hamiltonian v m px py) (energy v m px py) hE
    (by simpa only [← energy_sq] using hamiltonian_mul_self v m px py)

/-! ## Interband gaps and projector/velocity traces -/

/-- Energy denominator `E_n - E_m` with `m` the opposite band. -/
def interbandEnergyGap (band : TwoBand) (v m px py : ℝ) : ℝ :=
  bandEnergy band v m px py - bandEnergy (oppositeBand band) v m px py

/-- In a two-band Dirac spectrum, the interband denominator is `2 s E`. -/
theorem interbandEnergyGap_eq (band : TwoBand) (v m px py : ℝ) :
    interbandEnergyGap band v m px py = 2 * bandSign band * energy v m px py := by
  simpa only [interbandEnergyGap, bandEnergy, zero_add] using
    TwoBand.shiftedEnergy_sub_oppositeBand band 0 (energy v m px py)

/-- Exchanging the two bands reverses the interband energy denominator. -/
@[simp] theorem interbandEnergyGap_oppositeBand
    (band : TwoBand) (v m px py : ℝ) :
    interbandEnergyGap (oppositeBand band) v m px py =
      -interbandEnergyGap band v m px py := by
  simp only [interbandEnergyGap, oppositeBand_oppositeBand, neg_sub]

/-- The absolute interband gap is bounded below by `2|m|`, uniformly in momentum. -/
theorem two_mul_abs_mass_le_abs_interbandEnergyGap
    (band : TwoBand) (v m px py : ℝ) :
    2 * |m| ≤ |interbandEnergyGap band v m px py| := by
  rw [interbandEnergyGap_eq, abs_mul, abs_mul, abs_bandSign, abs_of_nonneg (energy_nonneg v m px py),
    abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), mul_one]
  exact mul_le_mul_of_nonneg_left (abs_mass_le_energy v m px py) (by norm_num)

/-- A pole window narrower than the mass gap is valid simultaneously at every momentum. -/
theorem radius_lt_abs_interbandEnergyGap_of_lt_two_mul_abs_mass
    (band : TwoBand) (v m px py radius : ℝ)
    (hradius : radius < 2 * |m|) :
    radius < |interbandEnergyGap band v m px py| := by
  exact lt_of_lt_of_le hradius
    (two_mul_abs_mass_le_abs_interbandEnergyGap band v m px py)

/-- Gauge-independent direction-indexed interband force-matrix numerator.

For rank-one spectral projectors this trace equals
`⟨m|v_μ|n⟩ ⟨n|v_ν|m⟩`, with `m = oppositeBand n`. -/
def forceMatrixTraceNumerator
    (μ ν : Fin 2) (band : TwoBand) (v m px py : ℝ) : ℂ :=
  Matrix.trace
    (bandProjector (oppositeBand band) v m px py * velocity μ v *
      bandProjector band v m px py * velocity ν v)

/-- Exact complex `x-y` interband force numerator. The symmetric term is the in-plane product,
while the antisymmetric imaginary term is the mass component of the normalized Pauli vector. -/
theorem forceMatrixTraceNumerator_xy_eq (band : TwoBand) (v m px py : ℝ)
    (hE : energy v m px py ≠ 0) :
    forceMatrixTraceNumerator 0 1 band v m px py =
      -(((v ^ 4 * px * py / energy v m px py ^ 2 : ℝ) : ℂ)) -
        (((bandSign band * m * v ^ 2 / energy v m px py : ℝ) : ℂ)) * Complex.I := by
  let u : PauliAxis → ℂ :=
    (((bandSign band / energy v m px py : ℝ) : ℂ)) •
      diracPauliCoefficients v m px py
  have hEc : (((energy v m px py : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hE
  let x : PauliAxis → ℂ := fun axis => InternalSpace.pauliAxisComponent axis (v : ℂ) 0 0
  let y : PauliAxis → ℂ := fun axis => InternalSpace.pauliAxisComponent axis 0 (v : ℂ) 0
  have hx : InternalSpace.pauliCombination x = (v : ℂ) • sigmaX := by
    simp [x, InternalSpace.pauliCombination_eq_components, InternalSpace.pauliAxisComponent]
  have hy : InternalSpace.pauliCombination y = (v : ℂ) • sigmaY := by
    simp [y, InternalSpace.pauliCombination_eq_components, InternalSpace.pauliAxisComponent]
  have h := InternalSpace.trace_oppositePauliProjectors u x y 0 0
  simp only [hx, hy, zero_smul, zero_add] at h
  rw [forceMatrixTraceNumerator, bandProjector_eq_pauliCombination,
    bandProjector_eq_pauliCombination]
  simp only [bandSign_oppositeBand, neg_div, Complex.ofReal_neg, neg_smul,
    map_neg, ← sub_eq_add_neg]
  refine h.trans ?_
  simp [u, x, y, InternalSpace.dotProduct_pauliAxis, InternalSpace.pauliCross,
    cross_apply, InternalSpace.pauliAxisComponent, diracPauliCoefficients]
  cases band <;> simp [bandSign] <;> field_simp [hEc]

end

end QuantumTheory.Models.MassiveDirac
