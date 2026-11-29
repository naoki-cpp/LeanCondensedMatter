import LeanCondensedMatter.QuantumTheory.POVM.Basic
import LeanCondensedMatter.QuantumTheory.POVM.Born
import LeanCondensedMatter.QuantumTheory.POVM.Expectation
import LeanCondensedMatter.QuantumTheory.POVM.PVM
import LeanCondensedMatter.QuantumTheory.POVM.Spectral

set_option linter.style.header false

/-!
# Public discrete-POVM API

This focused package entry point exposes countable-outcome POVMs, Born probabilities,
finite measurement expectations and projection-valued measurements. The density-state implementation
remains upstream. For source files needing a single declaration, import its owning leaf.
-/
