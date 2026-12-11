import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-!
# Statistics-independent Peierls link phases

One signed complex Peierls phase and its zero-source derivative describe both link
orientations. Reversing the orientation negates the coupling in the phase.
The phase is independent of particle statistics or a chosen lattice representation.
The corresponding one-particle link Hamiltonians live in `QuantumTheory.PeierlsLattice`,
with their second-quantized realizations downstream.
-/

namespace QuantumTheory
namespace PeierlsPhase

/-- The coefficient `i q / ℏ` fixed by the charge and phase convention. -/
noncomputable def peierlsCoupling (ℏ q : ℂ) : ℂ :=
  (Complex.I * q) / ℏ

/-- The phase exp(-c A) for a signed coupling c and link source A.
For physical charge q, c = i q / ℏ; the reverse orientation uses -c. -/
noncomputable def peierlsPhase (c A : ℂ) : ℂ :=
  Complex.exp (-c * A)

@[simp]
theorem peierlsPhase_zero (c : ℂ) : peierlsPhase c 0 = 1 := by
  simp [peierlsPhase]

/-- The same scalar derivative applies to either signed orientation. -/
theorem hasDerivAt_peierlsPhase_zero (c : ℂ) :
    HasDerivAt (peierlsPhase c) (-c) 0 := by
  change HasDerivAt (fun A : ℂ => Complex.exp (-c * A)) (-c) 0
  simpa using
    (hasDerivAt_const_mul (x := (0 : ℂ)) (-c)).cexp

end PeierlsPhase
end QuantumTheory
