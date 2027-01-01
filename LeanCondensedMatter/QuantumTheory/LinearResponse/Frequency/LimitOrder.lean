import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option linter.style.header false

/-!
# Order of scalar response limits

For `F ω η`, the static limit takes `ω → 0` in the ordinary two-sided neighborhood
including zero. Adiabatic removal takes `η → 0⁺` through strictly positive values.
Each local iterated limit requires the inner limit only for outer parameters sufficiently
close to zero in the corresponding neighborhood. The two orders may give different values.

The long-time variants first require convergence as `T → +∞` for every real frequency
and every positive regulator, then impose one of the two local orders.
-/

namespace QuantumTheory
namespace LinearResponse

open Set MeasureTheory Filter Topology

noncomputable section

/-- Existence of the observation-time limit `T → +∞` at fixed values of all other parameters. -/
def HasInfiniteObservationTimeLimit
    (response : ℝ → ℂ) (value : ℂ) : Prop :=
  Filter.Tendsto response Filter.atTop (nhds value)

/-- Removal of a positive regulator: `eta → 0⁺`. -/
def HasAdiabaticRemovalLimit (f : ℝ → ℂ) (L : ℂ) : Prop :=
  Tendsto f (nhdsWithin 0 (Ioi 0)) (𝓝 L)

/-- Static limit: `omega → 0` through an ordinary two-sided neighborhood. -/
def HasStaticLimit (f : ℝ → ℂ) (L : ℂ) : Prop :=
  Tendsto f (𝓝 0) (𝓝 L)

/-- Local static-then-adiabatic order. -/
def HasLocalStaticThenAdiabaticLimit
    (F : ℝ → ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ staticAtRate : ℝ → ℂ,
    (∀ᶠ eta in nhdsWithin 0 (Ioi 0),
      HasStaticLimit (fun omega => F omega eta) (staticAtRate eta)) ∧
    HasAdiabaticRemovalLimit staticAtRate L

/-- Local adiabatic-then-static order. -/
def HasLocalAdiabaticThenStaticLimit
    (F : ℝ → ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ regulatorRemoved : ℝ → ℂ,
    (∀ᶠ omega in 𝓝 0,
      HasAdiabaticRemovalLimit (fun eta => F omega eta) (regulatorRemoved omega)) ∧
    HasStaticLimit regulatorRemoved L

/-- Long time first, followed by the local static-then-adiabatic order. -/
def HasLongTimeThenLocalStaticThenAdiabaticLimit
    (F : ℝ → ℝ → ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ fixedRate : ℝ → ℝ → ℂ,
    (∀ omega eta, 0 < eta →
      Tendsto (fun T => F T omega eta) atTop (𝓝 (fixedRate omega eta))) ∧
    HasLocalStaticThenAdiabaticLimit fixedRate L

/-- Long time first, followed by the local adiabatic-then-static order. -/
def HasLongTimeThenLocalAdiabaticThenStaticLimit
    (F : ℝ → ℝ → ℝ → ℂ) (L : ℂ) : Prop :=
  ∃ fixedRate : ℝ → ℝ → ℂ,
    (∀ omega eta, 0 < eta →
      Tendsto (fun T => F T omega eta) atTop (𝓝 (fixedRate omega eta))) ∧
    HasLocalAdiabaticThenStaticLimit fixedRate L

end
end LinearResponse
end QuantumTheory
