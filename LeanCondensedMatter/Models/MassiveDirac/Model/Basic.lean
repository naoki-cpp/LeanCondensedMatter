import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Two-dimensional massive Dirac model for anomalous Hall transport

This file fixes the clean two-band conventions and the closed Berry-curvature benchmark used
throughout the transport stack. The momentum variables `px`, `py` are physical momenta (not wave
vectors), so

```text
H₀(p) = v (pₓ σₓ + pᵧ σᵧ) + m σ_z,
v_μ = ∂H₀/∂p_μ,
j_μ = -e v_μ,  μ ∈ {x,y}.
```

This two-dimensional massive-Dirac family is the benchmark used in the Kubo–Středa/Boltzmann
comparison of Sinitsyn et al., *Phys. Rev. B* **75**, 045315 (2007),
[doi:10.1103/PhysRevB.75.045315](https://doi.org/10.1103/PhysRevB.75.045315). Momentum and sign
conventions are fixed independently above.

The in-plane Cartesian direction is the standard finite index `Fin 2`, with coordinates `0 = x`
and `1 = y`. The direction-indexed `velocity` and `current` definitions are the public model-level
owners used throughout the transport stack. The Pauli-vector basis uses the model-independent
`InternalSpace.PauliAxis`, since its `z` component is an internal mass/pseudospin channel rather than
a third momentum direction. The spectrum uses `QuantumTheory.TwoBand` for the lower and upper branches and their signs.
The closed Berry-curvature formula is identified with the force-matrix expression in the
spectral geometry layer.

The generic charge-like current theory is the authority for the canonical `q v` interpretation;
this model file records only its concrete electron-current realization `j_μ = -e v_μ`.

With this convention the continuum measure is `d²p / (2πℏ)²`; its scalar normalization is owned by
`Transport.Analysis.ContinuumMeasure`.

The clean model does not assume disorder, occupation weights, response integration, or
ultraviolet regularization.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.TwoBand

noncomputable section

/-- Complex two-band matrices. -/
abbrev Matrix2 := InternalSpace.PauliMatrix

/-- Massive-Dirac notation for the common Pauli matrix `σₓ`. -/
abbrev sigmaX : Matrix2 := InternalSpace.pauliX

/-- Massive-Dirac notation for the common Pauli matrix `σᵧ`. -/
abbrev sigmaY : Matrix2 := InternalSpace.pauliY

/-- Massive-Dirac notation for the common Pauli matrix `σ_z`. -/
abbrev sigmaZ : Matrix2 := InternalSpace.pauliZ

/-- Massive-Dirac notation for the model-independent Pauli-basis axis. -/
abbrev PauliAxis := InternalSpace.PauliAxis

/-- Axis-indexed coefficient vector `d(p) = (v pₓ, v pᵧ, m)` of the clean Dirac Hamiltonian. -/
def diracPauliCoefficients (v m px py : ℝ) : PauliAxis → ℂ
  | .x => ((v * px : ℝ) : ℂ)
  | .y => ((v * py : ℝ) : ℂ)
  | .z => ((m : ℝ) : ℂ)

/-- Clean two-dimensional massive Dirac Hamiltonian
`H₀(p) = v (pₓ σₓ + pᵧ σᵧ) + m σ_z`. -/
def hamiltonian (v m px py : ℝ) : Matrix2 :=
  ((v * px : ℝ) : ℂ) • sigmaX +
    ((v * py : ℝ) : ℂ) • sigmaY +
      ((m : ℝ) : ℂ) • sigmaZ

/-- The clean Hamiltonian is the Pauli synthesis `d(p) · σ`. -/
@[simp] theorem hamiltonian_eq_pauliCombination (v m px py : ℝ) :
    hamiltonian v m px py =
      InternalSpace.pauliCombination (diracPauliCoefficients v m px py) := by
  simp [hamiltonian, InternalSpace.pauliCombination_eq_components,
    diracPauliCoefficients]

/-- The explicit massive-Dirac Hamiltonian matrix is Hermitian. -/
theorem hamiltonian_isHermitian (v m px py : ℝ) :
    (hamiltonian v m px py).IsHermitian := by
  rw [hamiltonian_eq_pauliCombination]
  let u : PauliAxis → ℝ
    | .x => v * px
    | .y => v * py
    | .z => m
  have hcoefficients :
      diracPauliCoefficients v m px py = fun axis => (u axis : ℂ) := by
    funext axis
    cases axis <;> rfl
  rw [hcoefficients]
  exact InternalSpace.pauliCombination_ofReal_isHermitian u

/-- Velocity operator `v_μ = ∂H₀/∂p_μ = v σ_μ`. -/
def velocity (direction : Fin 2) (v : ℝ) : Matrix2 :=
  ((v : ℝ) : ℂ) • InternalSpace.inPlanePauli direction

/-- Concrete massive-Dirac realization `j_μ = -e v_μ` of the canonical charge-like current
representative. The parameter `e > 0` denotes the elementary-charge magnitude, so the electron
charge is `-e`. -/
def current (direction : Fin 2) (e v : ℝ) : Matrix2 :=
  (((-e : ℝ) : ℂ)) • velocity direction v

/-- Positive energy squared of the clean massive Dirac dispersion. -/
def energySq (v m px py : ℝ) : ℝ :=
  v ^ 2 * (px ^ 2 + py ^ 2) + m ^ 2

/-- Simultaneous momentum inversion leaves the massive-Dirac dispersion polynomial unchanged. -/
@[simp] theorem energySq_neg_momentum (v m px py : ℝ) :
    energySq v m (-px) (-py) = energySq v m px py := by
  simp [energySq]

/-- Positive Dirac energy `E = √(v²(pₓ²+pᵧ²)+m²)`. -/
def energy (v m px py : ℝ) : ℝ :=
  Real.sqrt (energySq v m px py)

/-- Band energy `E_± = ±E`. -/
def bandEnergy (band : TwoBand) (v m px py : ℝ) : ℝ :=
  bandSign band * energy v m px py

/-- Closed clean massive-Dirac Berry-curvature benchmark before occupation/integration.
Use zero at a crossing as a representative for integration. No individual
band curvature is assigned physical meaning at that point. -/
def berryCurvature (band : TwoBand) (v m px py : ℝ) : ℝ :=
  if energy v m px py = 0 then 0 else -(bandSign band * m * v ^ 2) / (2 * energy v m px py ^ 3)

/-- `E²` recovers the dispersion polynomial. -/
theorem energy_sq (v m px py : ℝ) :
    energy v m px py ^ 2 = energySq v m px py := by
  exact Real.sq_sqrt (by
    unfold energySq
    positivity)

/-- The positive Dirac energy is nonnegative for every momentum. -/
theorem energy_nonneg (v m px py : ℝ) :
    0 ≤ energy v m px py := by
  exact Real.sqrt_nonneg _

/-- The massive-Dirac energy is bounded below by the mass magnitude uniformly in momentum. -/
theorem abs_mass_le_energy (v m px py : ℝ) :
    |m| ≤ energy v m px py := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact le_add_of_nonneg_left (by positivity)

/-- Any nonzero Dirac mass keeps the model uniformly away from the Dirac degeneracy. -/
theorem energy_pos_of_mass_ne_zero (v m px py : ℝ) (hm : m ≠ 0) :
    0 < energy v m px py := by
  exact lt_of_lt_of_le (abs_pos.mpr hm) (abs_mass_le_energy v m px py)

/-- The massive-Dirac Hamiltonian squares to `E² I`. -/
theorem hamiltonian_mul_self (v m px py : ℝ) :
    hamiltonian v m px py * hamiltonian v m px py =
      ((energySq v m px py : ℝ) : ℂ) • (1 : Matrix2) := by
  have hdot :
      dotProduct (diracPauliCoefficients v m px py) (diracPauliCoefficients v m px py) =
        ((energySq v m px py : ℝ) : ℂ) := by
    rw [InternalSpace.dotProduct_pauliAxis]
    simp [diracPauliCoefficients, energySq]
    ring
  rw [hamiltonian_eq_pauliCombination, InternalSpace.pauliCombination_mul_self, hdot]

@[simp] theorem bandEnergy_lower (v m px py : ℝ) :
    bandEnergy .lower v m px py = -energy v m px py := by
  simp [bandEnergy]

@[simp] theorem bandEnergy_upper (v m px py : ℝ) :
    bandEnergy .upper v m px py = energy v m px py := by
  simp [bandEnergy]

/-- Upper-band Berry curvature `Ω₊ = -m v²/(2E³)`. -/
theorem berryCurvature_upper (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    berryCurvature .upper v m px py =
      -(m * v ^ 2) / (2 * energy v m px py ^ 3) := by
  simp [berryCurvature, hE]

/-- Lower-band Berry curvature `Ω₋ = +m v²/(2E³)`. -/
theorem berryCurvature_lower (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    berryCurvature .lower v m px py =
      (m * v ^ 2) / (2 * energy v m px py ^ 3) := by
  simp [berryCurvature, hE]

/-- Reversing the Dirac mass leaves the positive dispersion unchanged. -/
theorem energy_neg_mass (v m px py : ℝ) :
    energy v (-m) px py = energy v m px py := by
  simp [energy, energySq]

/-- The upper- and lower-band Berry curvatures are opposite. -/
theorem berryCurvature_oppositeBand (band : TwoBand) (v m px py : ℝ) :
    berryCurvature (oppositeBand band) v m px py =
      -berryCurvature band v m px py := by
  by_cases hE : energy v m px py = 0 <;>
    simp [berryCurvature, hE, bandSign_oppositeBand, neg_div]

/-- Reversing the time-reversal-breaking mass reverses the Berry curvature. -/
theorem berryCurvature_neg_mass (band : TwoBand) (v m px py : ℝ) :
    berryCurvature band v (-m) px py =
      -berryCurvature band v m px py := by
  by_cases hE : energy v m px py = 0
  · have hn : energy v (-m) px py = 0 := (energy_neg_mass v m px py).trans hE
    have hz (a : ℝ) (ha : energy v a px py = 0) : berryCurvature band v a px py = 0 := by
      unfold berryCurvature
      exact ite_eq_left ha
    rw [hz _ hn, hz _ hE, neg_zero]
  · have hn : energy v (-m) px py ≠ 0 := by rwa [energy_neg_mass]
    simp only [berryCurvature, ite_eq_right hn, ite_eq_right hE]
    simp [energy_neg_mass, neg_div]

/-- Removing the mass gives zero algebraic Berry curvature. -/
theorem berryCurvature_massless (band : TwoBand) (v px py : ℝ) :
    berryCurvature band v 0 px py = 0 := by
  by_cases hE : energy v 0 px py = 0 <;> simp [berryCurvature, hE]

end

end QuantumTheory.Models.MassiveDirac
