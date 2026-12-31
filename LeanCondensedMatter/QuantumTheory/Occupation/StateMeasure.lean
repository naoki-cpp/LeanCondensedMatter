import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

/-!
# Band state-counting measures on energy space

Push the momentum-state measure along an a.e. measurable dispersion. The chosen measure fixes
normalization and multiplicity; neither isotropy nor finitely many bands are required.
The pushforward may have atoms or singular continuous parts, not a density function.
-/

namespace QuantumTheory

open MeasureTheory

variable {Band K : Type*} [MeasurableSpace K]
variable (energy : Band → K → ℝ) (states : Measure K) (band : Band)

/-- Energy distribution of one band, with the supplied momentum-state measure. -/
noncomputable def bandEnergyMeasure : Measure ℝ :=
  Measure.map (energy band) states

variable (henergy : AEMeasurable (energy band) states)
include henergy
/-- The occupied region counts energies strictly below the threshold. -/
theorem bandEnergyMeasure_Iio (μ : ℝ) :
    bandEnergyMeasure energy states band (Set.Iio μ) = states (occupiedRegion energy μ band) :=
  Measure.map_apply_of_aemeasurable henergy measurableSet_Iio

/-- An energy atom counts states on the corresponding Fermi-level locus. -/
theorem bandEnergyMeasure_singleton (μ : ℝ) :
    bandEnergyMeasure energy states band {μ} = states (fermiSurface energy μ band) :=
  Measure.map_apply_of_aemeasurable henergy (measurableSet_singleton μ)

/-- The closed count (cf. Lenz–Veselić, arXiv:0709.2836, after Thm. 2.1)
adds the Fermi-level atom to the strict occupation count. -/
theorem bandEnergyMeasure_Iic (μ : ℝ) :
    bandEnergyMeasure energy states band (Set.Iic μ) =
      states (occupiedRegion energy μ band) + states (fermiSurface energy μ band) := by
  rw [← Set.Iio_union_right, measure_union _ (measurableSet_singleton μ),
    bandEnergyMeasure_Iio energy states band henergy, bandEnergyMeasure_singleton energy states band henergy]
  simp

/-- Integrate energy observables by composing with the dispersion. -/
theorem integral_bandEnergyMeasure (f : ℝ → ℝ)
    (hf : Integrable f (bandEnergyMeasure energy states band)) :
    (∫ x, f x ∂bandEnergyMeasure energy states band) =
      ∫ k, f (energy band k) ∂states := by
  have hi : Integrable (fun k => f (energy band k)) states :=
    Integrable.comp_aemeasurable hf henergy
  exact integral_map henergy hf.aestronglyMeasurable

omit henergy in
/-- Only the increasing branch needs an a.e. measurable dispersion. -/
theorem bandEnergyMeasure_restrict_Iio_of_strictMonoOn [LinearOrder K]
    (μ : ℝ) (s : Set K) (hbranch : AEMeasurable (energy band) (states.restrict s))
    (kF : K) (hmono : StrictMonoOn (energy band) s)
    (hkF : kF ∈ s) (hF : energy band kF = μ) :
    bandEnergyMeasure energy (states.restrict s) band (Set.Iio μ) =
      states (Set.Iio kF ∩ s) := by
  rw [bandEnergyMeasure_Iio energy (states.restrict s) band hbranch μ,
    Measure.restrict_apply₀ (t := occupiedRegion energy μ band) (hbranch.nullMeasurable measurableSet_Iio),
    occupiedRegion_inter_eq_Iio_inter_of_strictMonoOn energy μ band s kF hmono hkF hF]

end QuantumTheory
