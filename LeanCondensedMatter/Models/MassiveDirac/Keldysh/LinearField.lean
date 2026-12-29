import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Transport.Resolvent.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

open QuantumTheory.Transport.Keldysh
open QuantumTheory.Transport ContinuousLinearMap MeasureTheory

local notation "Op" => (DiracHilbert →L[ℂ] DiracHilbert)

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
