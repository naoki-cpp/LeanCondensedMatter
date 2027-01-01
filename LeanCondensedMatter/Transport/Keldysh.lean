import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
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

/-- For U = −i(Γ − J), only the retarded–advanced pair carries the dressed
vertex Γ. No equation for Γ or relation between R and A is required. -/
theorem trace_surfaceGreen_dressed (X R A J Γ : Op) :
    I * finiteDimensionalOperatorTrace (X * surfaceGreen R A J (-I • (Γ - J))) =
      twoGreenVertexTraceKernel X R Γ A - sameSideVertexTraceRemainder X J R A := by
  rw [trace_surfaceGreen, smul_smul,
    show I * -I = 1 by rw [mul_neg, ← pow_two, Complex.I_sq, neg_neg],
    one_smul, add_comm J, sub_add_cancel]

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

noncomputable section

open ContinuousLinearMap
open Complex (I)

/-- Supplied zero-field propagators G(side, p, E), physical currents
J(direction, p) and the two local first-order self-energies U and F.
Self-consistency and differentiability are separate conditions on these data. -/
structure LinearField (V P ι : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  /-- Zero-field propagator indexed by spectral side, momentum, then energy. -/
  green : SpectralSide → P → ℝ → V →L[ℂ] V
  /-- Charge current in the given direction at momentum p. -/
  current : ι → P → V →L[ℂ] V
  /-- Local coefficient of the occupation derivative for source j at energy E. -/
  surfaceSelfEnergy : ι → ℝ → V →L[ℂ] V
  /-- Retarded or advanced first-order self-energy for source j at energy E. -/
  fieldSelfEnergy : SpectralSide → ι → ℝ → V →L[ℂ] V

namespace LinearField

variable {V P ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (D : LinearField V P ι)

local notation "Op" => (V →L[ℂ] V)

/-- Coefficient of the occupation derivative for a selected field direction. -/
def lesserI (j : ι) (p : P) (E : ℝ) : Op :=
  surfaceGreen (D.green .retarded p E) (D.green .advanced p E)
    (D.current j p) (D.surfaceSelfEnergy j E)

/-- Field correction on a spectral side at a regular energy of the propagator. -/
def field (s : SpectralSide) (j : ι) (p : P) (E : ℝ)
    (_hd : DifferentiableAt ℝ (D.green s p) E) : Op :=
  fieldGreen (D.green s p E) (deriv (D.green s p) E)
    (D.current j p) (D.fieldSelfEnergy s j E)

/-- Occupied coefficient in the linear lesser response. -/
def lesserII (j : ι) (p : P) (E : ℝ)
    (_hd : ∀ s, DifferentiableAt ℝ (D.green s p) E) : Op :=
  seaGreen (D.green .retarded p E) (D.green .advanced p E)
    (deriv (D.green .retarded p) E) (deriv (D.green .advanced p) E)
    (D.current j p) (D.fieldSelfEnergy .retarded j E) (D.fieldSelfEnergy .advanced j E)

/-- Eqs. (18) and (20) with a supplied occupation and its energy derivative.
The zero-temperature step is handled separately by cutting the energy window. -/
theorem lesser_eq (j : ι) (p : P) (E : ℝ) {f : ℝ → ℂ} {slope : ℂ}
    (hf : HasDerivAt f slope E) (hd : ∀ s, DifferentiableAt ℝ (D.green s p) E) :
    deriv f E • D.lesserI j p E + f E • D.lesserII j p E hd =
      slope • D.lesserI j p E +
        f E • (D.field .advanced j p E (hd .advanced) - D.field .retarded j p E (hd .retarded)) := by
  rw [hf.deriv, lesserII, seaGreen_eq]
  rfl

section Trace

variable [FiniteDimensional ℂ V]

/-- Fermi-surface trace after integrating the negative delta at μ. -/
def surfaceKernel (i j : ι) (μ : ℝ) (p : P) : ℂ :=
  I * finiteDimensionalOperatorTrace (D.current i p * D.lesserI j p μ)

open scoped Classical in
/-- Energy density of the occupied trace on the integration window. The
extension by zero outside the window needs no off-window derivatives. -/
def occupied (i j : ι) (a μ : ℝ) (p : P)
    (hd : ∀ E ∈ Set.uIcc a μ, ∀ s, DifferentiableAt ℝ (D.green s p) E) (E : ℝ) : ℂ :=
  if h : E ∈ Set.uIcc a μ then
    -I * finiteDimensionalOperatorTrace (D.current i p * D.lesserII j p E (hd E h))
  else 0

/-- Regularity at fixed momentum on the occupied energy window. -/
structure SeaRegular (i j : ι) (a μ : ℝ) (p : P) : Prop where
  differentiable : ∀ E ∈ Set.uIcc a μ, ∀ s, DifferentiableAt ℝ (D.green s p) E
  integrable : IntervalIntegrable (D.occupied i j a μ p differentiable) MeasureTheory.volume a μ

/-- Occupied trace on the energy window [a, μ]. -/
def seaKernel (i j : ι) (a μ : ℝ) (p : P) (h : D.SeaRegular i j a μ p) : ℂ :=
  have _hi := h.integrable
  ∫ E in a..μ, D.occupied i j a μ p h.differentiable E

end Trace

/-- Spectral resolvents with field-independent Hamiltonian and bare currents.
This includes both the clean quadratic slice and the pure cone. -/
def clean (H : P → Op) (J : ι → P → Op) (η : ℝ) : LinearField V P ι where
  green s p E := spectralResolvent s (H p) E η
  current := J
  surfaceSelfEnergy _ _ := 0
  fieldSelfEnergy _ _ _ := 0

variable [FiniteDimensional ℂ V]

/-- With bare currents the surface trace equals the Středa I primitive. -/
theorem surfaceKernel_clean
    (H : P → Op) (J : ι → P → Op) (η : ℝ) (i j : ι) (μ : ℝ) (p : P) :
    (clean H J η).surfaceKernel i j μ p =
      regularizedStredaSurfacePrimitiveTrace (H p) (J i p) (J j p) μ η := by
  rw [surfaceKernel, lesserI, trace_surfaceGreen,
    regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen]
  simp only [clean, smul_zero, add_zero, suppliedGreenStredaIPrimitiveTraceKernel,
    retardedResolvent, advancedResolvent]

private theorem occupied_clean [CompleteSpace V]
    (H : P → Op) (J : ι → P → Op) (η : ℝ) (i j : ι) (a μ : ℝ) (p : P)
    (hH : IsSelfAdjoint (H p)) (hη : 0 < η)
    (h : ∀ E ∈ Set.uIcc a μ, ∀ s, DifferentiableAt ℝ ((clean H J η).green s p) E)
    (E : ℝ) (hE : E ∈ Set.uIcc a μ) :
    (clean H J η).occupied i j a μ p h E =
      regularizedStredaIITraceKernel (H p) (J i p) (J j p) E η := by
  have hd (s : SpectralSide) : HasDerivAt ((clean H J η).green s p)
      (-(spectralResolvent s (H p) E η ^ 2)) E :=
    hasDerivAt_resolvent_spectralParameterOfRegulator_energy (H p) hH E
      (s.regulator η) (s.regulator_ne_zero hη.ne')
  have _hdiff (s : SpectralSide) := (hd s).differentiableAt
  rw [occupied, dite_eq_left hE, lesserII, (hd .retarded).deriv, (hd .advanced).deriv]
  exact trace_seaGreen_clean (H p) (J i p) (J j p) E η

/-- Positive width gives all regularity needed for the clean occupied response. -/
theorem seaRegular_clean [CompleteSpace V]
    (H : P → Op) (J : ι → P → Op) (η : ℝ) (i j : ι) (a μ : ℝ) (p : P)
    (hH : IsSelfAdjoint (H p)) (hη : 0 < η) :
    (clean H J η).SeaRegular i j a μ p := by
  have hd : ∀ E ∈ Set.uIcc a μ, ∀ s, DifferentiableAt ℝ ((clean H J η).green s p) E :=
    fun E _ s => (hasDerivAt_resolvent_spectralParameterOfRegulator_energy (H p) hH E
      (s.regulator η) (s.regulator_ne_zero hη.ne')).differentiableAt
  refine ⟨hd, ?_⟩
  apply ((continuous_regularizedStredaIITraceKernel_energy (H p) hH (J i p) (J j p) η hη
    ).intervalIntegrable a μ).congr
  exact fun E hE => (occupied_clean H J η i j a μ p hH hη hd E (Set.Ioc_subset_Icc_self hE)).symm

/-- Clean spectral derivatives give the conventional Středa II kernel
without dropping either same-side field correction. -/
theorem seaKernel_clean [CompleteSpace V]
    (H : P → Op) (J : ι → P → Op) (η : ℝ) (i j : ι) (a μ : ℝ) (p : P)
    (hH : IsSelfAdjoint (H p)) (hη : 0 < η) :
    (clean H J η).seaKernel i j a μ p (seaRegular_clean H J η i j a μ p hH hη) =
      ∫ E in a..μ, regularizedStredaIITraceKernel (H p) (J i p) (J j p) E η := by
  have _hi := (continuous_regularizedStredaIITraceKernel_energy (H p) hH (J i p) (J j p) η hη
    ).intervalIntegrable (μ := MeasureTheory.volume) a μ
  unfold seaKernel
  exact intervalIntegral.integral_congr fun E hE => occupied_clean H J η i j a μ p hH hη _ E hE

/-- At fixed momentum and positive width, the zero-temperature clean response
equals the finite-window Bastin integral plus the lower endpoint primitive.
The identity precedes momentum integration and any zero-width limit. -/
theorem surfaceKernel_add_seaKernel_clean [CompleteSpace V]
    (H : P → Op) (J : ι → P → Op) (η : ℝ) (i j : ι) (a b μ : ℝ) (p : P)
    (hH : IsSelfAdjoint (H p)) (hη : 0 < η) (hμ : μ ∈ Set.Icc a b) :
    (clean H J η).surfaceKernel i j μ p + (clean H J η).seaKernel i j a μ p
      (seaRegular_clean H J η i j a μ p hH hη) =
      regularizedTracedBastinEnergyIntegral (H p) (J i p) (J j p) η a b
        (fun E => (zeroTemperatureOccupation μ E : ℂ)) hH hη
          (intervalIntegrable_zeroTemperatureOccupation_complex μ a b) +
      regularizedStredaSurfacePrimitiveTrace (H p) (J i p) (J j p) a η := by
  rw [surfaceKernel_clean, seaKernel_clean H J η i j a μ p hH hη,
    regularizedTracedBastinEnergyIntegral_zeroTemperatureOccupation hH hη hμ]
  abel

end LinearField

end

end QuantumTheory.Transport.Keldysh
