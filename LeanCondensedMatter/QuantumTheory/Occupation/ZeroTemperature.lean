import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Zero-temperature spectral occupation

This module owns the model-independent strict zero-temperature Fermi step and its pointwise basic
properties. States below the Fermi energy are occupied and states at or above it are empty.

The occupied regions, Fermi surfaces, and band-filling predicates use the same strict convention.
Strict-threshold Lorentzian finite-window and broadening limits are available independently in
`Analysis.Lorentzian.Threshold`.
-/

namespace QuantumTheory

noncomputable section

/-- Strict zero-temperature occupation convention: states below the Fermi energy are occupied. -/
def zeroTemperatureOccupation (fermiEnergy energy : ℝ) : ℝ :=
  if energy < fermiEnergy then 1 else 0

@[simp] theorem zeroTemperatureOccupation_eq_one
    {fermiEnergy energy : ℝ} (h : energy < fermiEnergy) :
    zeroTemperatureOccupation fermiEnergy energy = 1 := by
  simp [zeroTemperatureOccupation, h]

@[simp] theorem zeroTemperatureOccupation_eq_zero
    {fermiEnergy energy : ℝ} (h : fermiEnergy ≤ energy) :
    zeroTemperatureOccupation fermiEnergy energy = 0 := by
  simp [zeroTemperatureOccupation, not_lt.mpr h]

/-- Unit occupation is equivalent to lying strictly below the Fermi energy. -/
@[simp] theorem zeroTemperatureOccupation_eq_one_iff (fermiEnergy energy : ℝ) :
    zeroTemperatureOccupation fermiEnergy energy = 1 ↔ energy < fermiEnergy := by
  by_cases h : energy < fermiEnergy <;> simp [zeroTemperatureOccupation, h]

/-- Zero occupation is equivalent to lying at or above the Fermi energy. -/
@[simp] theorem zeroTemperatureOccupation_eq_zero_iff (fermiEnergy energy : ℝ) :
    zeroTemperatureOccupation fermiEnergy energy = 0 ↔ fermiEnergy ≤ energy := by
  by_cases h : energy < fermiEnergy
  · have hnot : ¬ fermiEnergy ≤ energy := not_le_of_gt h
    simp [zeroTemperatureOccupation, h, hnot]
  · have hle : fermiEnergy ≤ energy := le_of_not_gt h
    simp [zeroTemperatureOccupation, h, hle]

/-- The complex norm of the zero-temperature occupation is at most one. -/
theorem norm_zeroTemperatureOccupation_complex_le_one
    (fermiEnergy energy : ℝ) :
    ‖((zeroTemperatureOccupation fermiEnergy energy : ℝ) : ℂ)‖ ≤ 1 := by
  by_cases h : energy < fermiEnergy <;>
    simp [zeroTemperatureOccupation, h]


/-! ## Band filling -/

variable {Band K : Type*}

/-- Zero-temperature occupied region of a band under the repository's strict Fermi-step convention. -/
def occupiedRegion
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) : Set K :=
  {k | energy band k < fermiEnergy}

/-- Fermi-surface locus of one band. -/
def fermiSurface
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) : Set K :=
  {k | energy band k = fermiEnergy}

/-- A band is filled at zero temperature when every state lies strictly below the Fermi energy. -/
def IsFilledBand
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) : Prop :=
  ∀ k, energy band k < fermiEnergy

/-- A band is empty at zero temperature when every state lies at or above the Fermi energy. -/
def IsEmptyBand
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) : Prop :=
  ∀ k, fermiEnergy ≤ energy band k

/-- A band is partially filled when it contains both occupied and unoccupied zero-temperature states. -/
def IsPartiallyFilledBand
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) : Prop :=
  (∃ k, energy band k < fermiEnergy) ∧
    (∃ k, fermiEnergy ≤ energy band k)

@[simp] theorem mem_occupiedRegion_iff
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) (k : K) :
    k ∈ occupiedRegion energy fermiEnergy band ↔ energy band k < fermiEnergy :=
  Iff.rfl

@[simp] theorem mem_fermiSurface_iff
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band) (k : K) :
    k ∈ fermiSurface energy fermiEnergy band ↔ energy band k = fermiEnergy :=
  Iff.rfl

/-- On a region where a band dispersion is injective, a known Fermi-level state
is the entire Fermi surface restricted to that region. -/
theorem fermiSurface_inter_eq_singleton_of_injOn
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band)
    (s : Set K) (kF : K) (hinj : Set.InjOn (energy band) s)
    (hkF : kF ∈ s) (hF : energy band kF = fermiEnergy) :
    fermiSurface energy fermiEnergy band ∩ s = {kF} := by
  ext k
  simp only [Set.mem_inter_iff, mem_fermiSurface_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h, hk⟩
    exact hinj hk hkF (h.trans hF.symm)
  · intro h
    subst k
    exact ⟨hF, hkF⟩

/-- On an ordered region with strictly increasing dispersion, the occupied region
is the lower interval cut off at any known Fermi-level state. -/
theorem occupiedRegion_inter_eq_Iio_inter_of_strictMonoOn
    {K : Type*} [LinearOrder K]
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band)
    (s : Set K) (kF : K) (hmono : StrictMonoOn (energy band) s)
    (hkF : kF ∈ s) (hF : energy band kF = fermiEnergy) :
    occupiedRegion energy fermiEnergy band ∩ s = Set.Iio kF ∩ s := by
  ext k
  simp only [Set.mem_inter_iff, mem_occupiedRegion_iff, Set.mem_Iio]
  constructor
  · rintro ⟨h, hk⟩
    exact ⟨(hmono.lt_iff_lt hk hkF).1 (h.trans_eq hF.symm), hk⟩
  · rintro ⟨h, hk⟩
    exact ⟨(hmono hk hkF h).trans_eq hF, hk⟩

/-- Every state of a filled band has unit occupation under the strict zero-temperature Fermi step. -/
theorem zeroTemperatureOccupation_eq_one_of_isFilledBand
    (energy : Band → K → ℝ) (fermiEnergy : ℝ) (band : Band)
    (hfilled : IsFilledBand energy fermiEnergy band) (k : K) :
    zeroTemperatureOccupation fermiEnergy (energy band k) = 1 :=
  zeroTemperatureOccupation_eq_one (hfilled k)

end
end QuantumTheory
