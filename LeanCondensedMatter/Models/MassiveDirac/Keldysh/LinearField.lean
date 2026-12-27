import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.TraceKernel
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Electric-field Keldysh coefficients for a two-band slice

Onoda, Sugimoto and Nagaosa, [Eqs. (18)–(24)](https://arxiv.org/pdf/0712.0210#page=6).
We absorb one signed charge into the source velocity and every first-order
coefficient. The measured current carries the other charge. The local self-energy
has no momentum derivative, so the momentum insertion is G J G. The real-energy
derivative of a dressed propagator still includes its self-energy derivative.
-/

namespace QuantumTheory.Models.MassiveDirac.Keldysh

noncomputable section

open QuantumTheory.Transport ContinuousLinearMap
open Complex (I)

local notation "Op" => (DiracHilbert →L[ℂ] DiracHilbert)

/-- Eq. (23) for a local self-energy. U is the lesser surface self-energy. -/
def surfaceGreen (R A J U : Op) : Op :=
  R * (U - I • J) * A + (I / 2) • (R * J * R + A * J * A)

/-- Eq. (24) on one spectral side, with the field self-energy F. -/
def fieldGreen (G dG J F : Op) : Op :=
  G * F * G - (I / 2) • (G * J * dG - dG * J * G)

/-- The occupied part of the lesser Dyson products. In each product insert
the equilibrium lesser difference once, with retarded factors to the left
and advanced factors to the right. The local field insertion is FA − FR. -/
def seaGreen (R A dR dA J FR FA : Op) : Op :=
  (A - R) * FA * A + R * (FA - FR) * A + R * FR * (A - R) -
    (I / 2) • ((A - R) * J * dA + R * J * (dA - dR) -
      ((dA - dR) * J * A + dR * J * (A - R)))

/-- The mixed terms cancel in their given order, giving Eq. (20). -/
theorem seaGreen_eq (R A dR dA J FR FA : Op) :
    seaGreen R A dR dA J FR FA = fieldGreen A dA J FA - fieldGreen R dR J FR := by
  simp only [seaGreen, fieldGreen, sub_mul, mul_sub, smul_sub, smul_add]
  abel

/-- Quantum kinetic equation (22) in inverse form. With the two Dyson shifts
K and L, the jump K − L includes the regulator 2iη as well as the self-energy
difference. Keeping this jump is essential at positive broadening. -/
theorem surfaceGreen_kinetic (K L R A J U : Op)
    (hKR : K * R = 1) (hRK : R * K = 1) (hLA : L * A = 1) (hAL : A * L = 1) :
    K * surfaceGreen R A J U - surfaceGreen R A J U * L =
      U * A - R * U + (I / 2) •
        ((K - L) * (A * J * A) + (R * J * R) * (K - L) -
          (J * (A - R) + (A - R) * J)) := by
  have hr (X : Op) : X * R * K = X := by rw [mul_assoc, hRK, mul_one]
  have ha (X : Op) : X * A * L = X := by rw [mul_assoc, hAL, mul_one]
  unfold surfaceGreen
  set c : ℂ := I / 2
  rw [show I = c + c by unfold c; ring]
  simp only [add_smul, smul_add, smul_sub, mul_sub, sub_mul, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc, ← mul_assoc, hr, ha, hKR, hLA, one_mul]
  abel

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
  <;> simp only [Complex.I_sq]
  <;> ring

/-- Clean sea trace with the two differentiated resolvents. Cyclicity moves
the second measured vertex in the conventional Středa II kernel. -/
theorem trace_seaGreen_clean (H X J : Op) (E η : ℝ) :
    let R := retardedResolvent H E η
    let A := advancedResolvent H E η
    -I * finiteDimensionalOperatorTrace
      (X * seaGreen R A (-(R ^ 2)) (-(A ^ 2)) J 0 0) =
      regularizedStredaIITraceKernel H X J E η := by
  intro R A
  have hrot (G : Op) : finiteDimensionalOperatorTrace (J * G ^ 2 * X * G) =
      finiteDimensionalOperatorTrace (X * G * J * G ^ 2) :=
    twoGreenVertexTraceKernel_swap_pairs J (G ^ 2) X G
  rw [seaGreen_eq]
  change _ = (finiteDimensionalOperatorTrace ((X * R ^ 2 * J - J * R ^ 2 * X) * R) -
    finiteDimensionalOperatorTrace ((X * A ^ 2 * J - J * A ^ 2 * X) * A)) / 2
  simp only [fieldGreen, mul_zero, zero_mul, zero_sub, mul_neg, neg_mul, mul_sub, sub_mul,
    mul_smul_comm, ← mul_assoc, map_neg, map_sub, map_smul, smul_eq_mul, hrot]
  ring_nf
  <;> simp only [Complex.I_sq]
  <;> ring

/-- Supplied zero-field propagators G(side, px, py, E), physical currents
J(direction, px, py) and the two local first-order self-energies U and F.
Self-consistency and differentiability are separate conditions on these data. -/
structure LinearField where
  green : SpectralSide → ℝ → ℝ → ℝ → Op
  current : Fin 2 → ℝ → ℝ → Op
  surfaceSelfEnergy : Fin 2 → ℝ → Op
  fieldSelfEnergy : SpectralSide → Fin 2 → ℝ → Op

namespace LinearField

variable (D : LinearField)

/-- Coefficient of the occupation derivative for a selected field direction. -/
def lesserI (j : Fin 2) (px py E : ℝ) : Op :=
  surfaceGreen (D.green .retarded px py E) (D.green .advanced px py E)
    (D.current j px py) (D.surfaceSelfEnergy j E)

/-- Field correction on one spectral side. Its derivative interpretation
requires differentiability of the supplied energy path at E. -/
def field (s : SpectralSide) (j : Fin 2) (px py E : ℝ) : Op :=
  fieldGreen (D.green s px py E) (deriv (D.green s px py) E)
    (D.current j px py) (D.fieldSelfEnergy s j E)

/-- Occupied coefficient in the linear lesser response. -/
def lesserII (j : Fin 2) (px py E : ℝ) : Op :=
  seaGreen (D.green .retarded px py E) (D.green .advanced px py E)
    (deriv (D.green .retarded px py) E) (deriv (D.green .advanced px py) E)
    (D.current j px py) (D.fieldSelfEnergy .retarded j E) (D.fieldSelfEnergy .advanced j E)

/-- Eqs. (18) and (20) with a supplied occupation and its energy derivative.
The zero-temperature step is handled separately by cutting the energy window. -/
theorem lesser_eq (j : Fin 2) (px py E : ℝ) {f : ℝ → ℂ} {slope : ℂ}
    (hf : HasDerivAt f slope E) :
    deriv f E • D.lesserI j px py E + f E • D.lesserII j px py E =
      slope • D.lesserI j px py E +
        f E • (D.field .advanced j px py E - D.field .retarded j px py E) := by
  rw [hf.deriv, lesserII, seaGreen_eq]
  rfl

end LinearField
end
end QuantumTheory.Models.MassiveDirac.Keldysh
