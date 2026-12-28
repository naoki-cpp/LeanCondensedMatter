import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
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

open QuantumTheory.Transport ContinuousLinearMap MeasureTheory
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
  simp only [Complex.I_sq]
  ring

/-- The two integrability conditions needed for linearity on a polar disk. -/
def DiskIntegrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
    (P : ℝ) (f : ℝ → ℝ → V) : Prop :=
  (∀ p ∈ Set.uIcc 0 P, IntervalIntegrable
    (fun θ => f (p * Real.cos θ) (p * Real.sin θ)) volume 0 (2 * Real.pi)) ∧
  IntervalIntegrable (fun p : ℝ => (p : ℂ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)) volume 0 P

/-- Polar integral before multiplication by the momentum measure prefactor. -/
def diskIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
    (P : ℝ) (f : ℝ → ℝ → V) : V :=
  ∫ p in (0 : ℝ)..P, (p : ℂ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)

/-- Continuity of a parameter-dependent polar disk integral. Only the
integrand is varied. -/
theorem continuous_diskIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] (P : ℝ) (f : ℝ → ℝ → ℝ → V)
    (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
    Continuous (fun t => diskIntegral P (f t)) := by
  have hθ : Continuous (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : ℝ × ℝ) θ => f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ))
      (hf.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ =>
        ((z.1.1, z.1.2 * Real.cos z.2), z.1.2 * Real.sin z.2)) by fun_prop)) _ _
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t p => (p : ℂ) • ∫ θ in (0 : ℝ)..2 * Real.pi,
      f t (p * Real.cos θ) (p * Real.sin θ))
    ((Complex.continuous_ofReal.comp continuous_snd).smul hθ) 0 P

/-- Linearity for a source and two circular components. The angular
integrability is needed only for momenta in the disk. -/
theorem diskIntegral_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {P : ℝ} {f g h : ℝ → ℝ → V} (hf : DiskIntegrable P f)
    (hg : DiskIntegrable P g) (hh : DiskIntegrable P h) (a b : ℂ) :
    diskIntegral P (fun x y => f x y + a • g x y + b • h x y) =
      diskIntegral P f + a • diskIntegral P g + b • diskIntegral P h := by
  have scale {u v : ℝ} {q : ℝ → V} (z : ℂ) (hq : IntervalIntegrable q volume u v) :
      IntervalIntegrable (fun x => z • q x) volume u v := hq.smul z
  unfold diskIntegral
  rw [← intervalIntegral.integral_smul a, ← intervalIntegral.integral_smul b,
    ← intervalIntegral.integral_add hf.2 (scale a hg.2),
    ← intervalIntegral.integral_add (hf.2.add (scale a hg.2)) (scale b hh.2)]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [intervalIntegral.integral_add ((hf.1 p hp).add (scale a (hg.1 p hp)))
      (scale b (hh.1 p hp)),
    intervalIntegral.integral_add (hf.1 p hp) (scale a (hg.1 p hp))]
  simp only [intervalIntegral.integral_smul, smul_add,
    smul_comm (p : ℂ) a, smul_comm (p : ℂ) b]

/-- Supplied zero-field propagators G(side, px, py, E), physical currents
J(direction, px, py) and the two local first-order self-energies U and F.
Self-consistency and differentiability are separate conditions on these data. -/
structure LinearField where
  /-- Zero-field propagator indexed by spectral side, x and y momenta, then energy. -/
  green : SpectralSide → ℝ → ℝ → ℝ → Op
  /-- Charge current in the given in-plane direction at momentum (px, py). -/
  current : Fin 2 → ℝ → ℝ → Op
  /-- Local coefficient of the occupation derivative for source j at energy E. -/
  surfaceSelfEnergy : Fin 2 → ℝ → Op
  /-- Retarded or advanced first-order self-energy for source j at energy E. -/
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
