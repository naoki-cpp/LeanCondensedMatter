import LeanCondensedMatter.QuantumTheory.POVM.Basic
import LeanCondensedMatter.QuantumTheory.POVM.Born
import LeanCondensedMatter.QuantumTheory.POVM.Expectation
import LeanCondensedMatter.QuantumTheory.POVM.PVM
import LeanCondensedMatter.QuantumTheory.POVM.Spectral
import LeanCondensedMatter.QuantumTheory.POVM.ScalarSpectral
import LeanCondensedMatter.QuantumTheory.POVM.CyclicSpectral
import LeanCondensedMatter.QuantumTheory.POVM.SpectralResolution
import LeanCondensedMatter.QuantumTheory.POVM.Measure
import LeanCondensedMatter.QuantumTheory.POVM.DiscreteMeasure

set_option linter.style.header false

/-!
# Public measurement API

This focused package entry point exposes general measurable POVMs, Born probabilities,
finite measurement expectations, projection-valued measurements and general measurable outcomes.
The density-state implementation remains upstream. For source files needing a single declaration, import its owning leaf.
-/
