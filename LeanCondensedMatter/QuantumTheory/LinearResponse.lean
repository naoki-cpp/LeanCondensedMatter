import LeanCondensedMatter.QuantumTheory.DensityOperator.Expectation


import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.TimeDependent
import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.TransitionProbability
import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.StaticTransition
import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.DensityFirstVariation
import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.Unitary

import LeanCondensedMatter.QuantumTheory.LinearResponse.Response

import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.AdiabaticSwitching
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.FiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.InfiniteTime
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.Integrability
import LeanCondensedMatter.QuantumTheory.LinearResponse.Frequency.LimitOrder
import LeanCondensedMatter.QuantumTheory.LinearResponse.TimeReversal

import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann

set_option linter.style.header false

/-!
# Linear response

Expectation dynamics and time-dependent perturbations, first variations and Kubo response,
source coupling and retarded susceptibility, finite- and infinite-time Fourier transforms,
adiabatic switching and limit order, and Lehmann representations with finite spectral tables.
-/
