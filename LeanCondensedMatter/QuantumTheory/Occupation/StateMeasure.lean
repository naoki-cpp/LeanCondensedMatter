import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option linter.style.header false

/-!
# Band state-counting measures on energy space

A measurable dispersion pushes a supplied state-counting measure on momentum
space to energy space. This construction does not require a Euclidean momentum
space, isotropy, a finite number of bands, or an ordinary density with respect to
Lebesgue measure. The supplied measure fixes all normalization and multiplicity
conventions. A density of states function requires additional absolute-continuity
hypotheses; atoms and singular energy distributions are not excluded here.
-/

namespace QuantumTheory

open MeasureTheory

variable {Band K : Type*} [MeasurableSpace K]

/-- Energy distribution of one band, with the supplied momentum-state measure. -/
noncomputable def bandEnergyMeasure (energy : Band → K → ℝ)
    (states : Measure K) (band : Band) : Measure ℝ :=
  Measure.map (energy band) states

/-- The cumulative state count below an energy uses the same strict threshold
as the occupied-region convention. -/
theorem bandEnergyMeasure_Iio (energy : Band → K → ℝ) (states : Measure K)
    (band : Band) (henergy : Measurable (energy band)) (μ : ℝ) :
    bandEnergyMeasure energy states band (Set.Iio μ) =
      states (occupiedRegion energy μ band) :=
  Measure.map_apply henergy measurableSet_Iio

/-- An energy atom counts states on the corresponding Fermi-level locus. -/
theorem bandEnergyMeasure_singleton (energy : Band → K → ℝ) (states : Measure K)
    (band : Band) (henergy : Measurable (energy band)) (μ : ℝ) :
    bandEnergyMeasure energy states band {μ} =
      states (fermiSurface energy μ band) :=
  Measure.map_apply henergy (measurableSet_singleton μ)

/-- Energy-space test functions integrate against the original state measure
after composition with the band dispersion. -/
theorem integral_bandEnergyMeasure (energy : Band → K → ℝ) (states : Measure K)
    (band : Band) (henergy : Measurable (energy band)) (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (bandEnergyMeasure energy states band)) :
    (∫ x, f x ∂bandEnergyMeasure energy states band) =
      ∫ k, f (energy band k) ∂states :=
  integral_map henergy.aemeasurable hf

/-- On an increasing dispersion branch the cumulative energy count is the
state measure of the lower interval on that branch. -/
theorem bandEnergyMeasure_restrict_Iio_of_strictMonoOn
    {K : Type*} [MeasurableSpace K] [LinearOrder K]
    (energy : Band → K → ℝ) (states : Measure K) (band : Band)
    (henergy : Measurable (energy band)) (μ : ℝ)
    (s : Set K) (kF : K) (hmono : StrictMonoOn (energy band) s)
    (hkF : kF ∈ s) (hF : energy band kF = μ) :
    bandEnergyMeasure energy (states.restrict s) band (Set.Iio μ) =
      states (Set.Iio kF ∩ s) := by
  have hregion : MeasurableSet (occupiedRegion energy μ band) :=
    henergy measurableSet_Iio
  rw [bandEnergyMeasure_Iio energy (states.restrict s) band henergy μ,
    Measure.restrict_apply hregion,
    occupiedRegion_inter_eq_Iio_inter_of_strictMonoOn energy μ band s kF hmono hkF hF]

end QuantumTheory
