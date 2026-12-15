import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option linter.style.header false

/-!
# Statistics-independent Peierls link phases

One signed complex Peierls phase and its derivative at any source describe both link
orientations. Reversing the orientation negates the coupling in the phase.
The phase is independent of particle statistics or a chosen lattice representation.
The corresponding one-particle link Hamiltonians live in `QuantumMechanics.SingleParticle.Lattice.Peierls`,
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

/-- The scalar derivative applies at every source and to either signed orientation. -/
theorem hasDerivAt_peierlsPhase (c A : ℂ) :
    HasDerivAt (peierlsPhase c) (-c * peierlsPhase c A) A := by
  change HasDerivAt (fun z : ℂ => Complex.exp (-c * z))
    (-c * Complex.exp (-c * A)) A
  simpa only [mul_comm] using (hasDerivAt_const_mul (x := A) (-c)).cexp

end PeierlsPhase
end QuantumTheory
