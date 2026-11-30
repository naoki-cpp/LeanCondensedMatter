import LeanCondensedMatter.QuantumTheory.Observable
import LeanCondensedMatter.QuantumTheory.DensityOperator.Basic
import LeanCondensedMatter.QuantumTheory.POVM
import LeanCondensedMatter.QuantumTheory.LinearResponse.Dynamics.PictureEquivalence

set_option linter.style.header false

/-!
# Quantum theory postulates

The bounded density-operator formulation of quantum mechanics:

* States: positive trace-class density operators of trace one (`DensityOperator`).
* Observables: bounded self-adjoint operators (`Observable`), with spectral PVMs.
* Measurement probabilities: the Born rule for measurable POVMs (`POVM.bornMeasure`,
  `POVM.bornMeasure_apply`), including projective spectral measurements and discrete probabilities.
* Dynamics: unitary conjugation of density states (`LinearResponse.evolveDensityOperator`)
  and Heisenberg evolution, here for the bounded free Hamiltonian.

These are physical modeling choices implemented by definitions and mathematical theorems,
not additional Lean axioms. Measurement instruments and conditional state update are not
included; general composition of physical systems and unbounded observable measurements
are outside this focused entry point.
-/
