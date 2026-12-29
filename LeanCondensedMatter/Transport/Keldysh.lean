import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.TraceKernel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Linear electric-field response in the Keldysh formalism

For a uniform static field, write the linear lesser response as the sum of
an occupation derivative times the surface coefficient and the occupation
times the occupied coefficient. See [Onoda, Sugimoto and Nagaosa](https://arxiv.org/abs/cond-mat/0605363)
and [their Eqs. (18)–(24)](https://arxiv.org/pdf/0712.0210#page=6).

The local self-energy convention gives the momentum insertion G J G. A
momentum-dependent self-energy would also contribute its momentum derivative.
J and the field insertions carry the source charge. The measured vertex X
carries the other charge. Energy derivatives are supplied independently.

The identities use ordered products in a complex algebra. Only the trace
formulas require finite dimension. No impurity closure or band dispersion
is assumed. The kinetic identity does not establish uniqueness of a solution.
-/

namespace QuantumTheory.Transport.Keldysh

noncomputable section

open Complex (I)

section Algebra

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- Eq. (23) for a local self-energy. U is the lesser surface self-energy. -/
def surfaceGreen (R A J U : B) : B :=
  R * (U - I • J) * A + (I / 2) • (R * J * R + A * J * A)

/-- The local lesser self-energy enters only through the ordered RA insertion. -/
theorem surfaceGreen_eq_zero_add (R A J U : B) :
    surfaceGreen R A J U = surfaceGreen R A J 0 + R * U * A := by
  simp only [surfaceGreen, mul_sub, sub_mul, mul_zero, zero_mul]
  abel

/-- Eq. (24) on one spectral side, with the field self-energy F. -/
def fieldGreen (G dG J F : B) : B :=
  G * F * G - (I / 2) • (G * J * dG - dG * J * G)

/-- The occupied part of the lesser Dyson products. In each product insert
the equilibrium lesser difference once, with retarded factors to the left
and advanced factors to the right. The local field insertion is FA − FR. -/
def seaGreen (R A dR dA J FR FA : B) : B :=
  (A - R) * FA * A + R * (FA - FR) * A + R * FR * (A - R) -
    (I / 2) • ((A - R) * J * dA + R * J * (dA - dR) -
      ((dA - dR) * J * A + dR * J * (A - R)))

/-- The mixed terms cancel in their given order, giving Eq. (20). -/
theorem seaGreen_eq (R A dR dA J FR FA : B) :
    seaGreen R A dR dA J FR FA = fieldGreen A dA J FA - fieldGreen R dR J FR := by
  simp only [seaGreen, fieldGreen, sub_mul, mul_sub, smul_sub, smul_add]
  abel

/-- Quantum kinetic equation (22) in inverse form. With the two Dyson shifts
K and L, the jump K − L includes the regulator 2iη as well as the self-energy
difference. Keeping this jump is essential at positive broadening. -/
theorem surfaceGreen_kinetic (K L R A J U : B)
    (hKR : K * R = 1) (hRK : R * K = 1) (hLA : L * A = 1) (hAL : A * L = 1) :
    K * surfaceGreen R A J U - surfaceGreen R A J U * L =
      U * A - R * U + (I / 2) •
        ((K - L) * (A * J * A) + (R * J * R) * (K - L) -
          (J * (A - R) + (A - R) * J)) := by
  have hr (X : B) : X * R * K = X := by rw [mul_assoc, hRK, mul_one]
  have ha (X : B) : X * A * L = X := by rw [mul_assoc, hAL, mul_one]
  unfold surfaceGreen
  set c : ℂ := I / 2
  rw [show I = c + c by unfold c; ring]
  simp only [add_smul, smul_add, smul_sub, mul_sub, sub_mul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc, hr, ha, hKR, hLA, one_mul]
  abel

end Algebra

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

local notation "Op" => (V →L[ℂ] V)

/-- Only the RA insertion carries the surface vertex correction. RR and AA
use the bare source. The factor i includes the sign of the zero-temperature
occupation derivative in Eq. (16) of arXiv:cond-mat/0605580. -/
theorem trace_surfaceGreen (X R A J U : Op) :
    I * finiteDimensionalOperatorTrace (X * surfaceGreen R A J U) =
      twoGreenVertexTraceKernel X R (J + I • U) A -
        sameSideVertexTraceRemainder X J R A := by
  have hAA : twoGreenVertexTraceKernel J A X A = twoGreenVertexTraceKernel X A J A :=
    twoGreenVertexTraceKernel_swap_pairs J A X A
  rw [sameSideVertexTraceRemainder, hAA]
  simp only [surfaceGreen, twoGreenVertexTraceKernel, mul_add, add_mul, mul_sub, sub_mul,
    smul_mul_assoc, mul_smul_comm, ← mul_assoc, map_add, map_sub, map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- One spectral contribution to II. The energy derivative and field
self-energy remain independent of the bare insertion J. -/
def spectralTrace (X G dG J F : Op) : ℂ :=
  I * twoGreenVertexTraceKernel X G F G +
    (twoGreenVertexTraceKernel X G J dG - twoGreenVertexTraceKernel X dG J G) / 2

/-- The occupied trace retains both field insertions for a dressed propagator. -/
theorem trace_seaGreen (X R A dR dA J FR FA : Op) :
    -I * finiteDimensionalOperatorTrace (X * seaGreen R A dR dA J FR FA) =
      spectralTrace X R dR J FR - spectralTrace X A dA J FA := by
  rw [seaGreen_eq]
  simp only [fieldGreen, spectralTrace, twoGreenVertexTraceKernel, mul_sub,
    mul_smul_comm, ← mul_assoc, map_sub, map_smul, smul_eq_mul]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Clean sea trace with the two differentiated resolvents. Cyclicity moves
the source vertex in the conventional Středa II kernel. -/
theorem trace_seaGreen_clean (H X J : Op) (E η : ℝ) :
    let R := retardedResolvent H E η
    let A := advancedResolvent H E η
    (-I) * finiteDimensionalOperatorTrace
      (X * seaGreen R A (-(R ^ 2)) (-(A ^ 2)) J 0 0) =
      regularizedStredaIITraceKernel H X J E η := by
  intro R A
  have hrot (G : Op) : finiteDimensionalOperatorTrace (J * G ^ 2 * X * G) =
      finiteDimensionalOperatorTrace (X * G * J * G ^ 2) :=
    twoGreenVertexTraceKernel_swap_pairs J (G ^ 2) X G
  rw [trace_seaGreen]
  change _ = (finiteDimensionalOperatorTrace ((X * R ^ 2 * J - J * R ^ 2 * X) * R) -
    finiteDimensionalOperatorTrace ((X * A ^ 2 * J - J * A ^ 2 * X) * A)) / 2
  simp only [spectralTrace, twoGreenVertexTraceKernel, mul_zero, zero_mul, map_zero,
    mul_neg, neg_mul, sub_mul, map_neg, map_sub, hrot]
  ring

end

end QuantumTheory.Transport.Keldysh
