import LeanCondensedMatter.QuantumTheory.POVM.Basic
import LeanCondensedMatter.QuantumTheory.POVM.Born
import LeanCondensedMatter.QuantumTheory.POVM.Measure

set_option linter.style.header false

/-!
# Public measurement API

This focused package entry point exposes discrete POVMs and general measurable-outcome measurements.
Measurement semantics are owned by the POVM modules; the density-state implementation
remains upstream. For source files needing a single declaration, import its owning leaf.
-/
