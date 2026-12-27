import LeanCondensedMatter.Models.MassiveDirac.Keldysh.LinearField
import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.TraceBridge
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.RetardedAdvanced
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.TraceRepresentation
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite-width Keldysh conductivity at zero temperature

[Onoda, Sugimoto and Nagaosa, Eqs. (16)–(17)](https://arxiv.org/pdf/cond-mat/0605580#page=3).
Use the strict Fermi step on a finite energy window. Evaluate I at μ and
integrate II from the lower cutoff to μ before the momentum integral.
The measured current is field independent. Any explicit variation of that
observable would contribute a separate contact term.
-/

namespace QuantumTheory.Models.MassiveDirac.Keldysh

noncomputable section

open QuantumTheory.Transport ContinuousLinearMap MeasureTheory
open Complex (I)

local notation "Op" => (DiracHilbert →L[ℂ] DiracHilbert)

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

/-- Polar disk integration of a charge-weighted trace with ℏ/(2π) and
one physical momentum measure. -/
def diskConductivity (hbar P : ℝ) (f : ℝ → ℝ → ℂ) : ℂ :=
  (bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℂ) *
    ∫ p in (0 : ℝ)..P, (p : ℂ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)

private theorem diskConductivity_add {P : ℝ} {f g : ℝ → ℝ → ℂ}
    (hbar : ℝ) (hf : DiskIntegrable P f) (hg : DiskIntegrable P g) :
    diskConductivity hbar P f + diskConductivity hbar P g =
      diskConductivity hbar P (fun x y => f x y + g x y) := by
  unfold diskConductivity
  rw [← mul_add, ← intervalIntegral.integral_add hf.2 hg.2]
  congr 1
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [intervalIntegral.integral_add (hf.1 p hp) (hg.1 p hp), smul_add]

namespace LinearField

variable (D : LinearField)

/-- Fermi-surface trace after integrating the negative delta at μ. -/
def surfaceKernel (i j : Fin 2) (μ px py : ℝ) : ℂ :=
  I * finiteDimensionalOperatorTrace (D.current i px py * D.lesserI j px py μ)

/-- Occupied trace on the energy window [a, μ]. -/
def seaKernel (i j : Fin 2) (a μ px py : ℝ) : ℂ :=
  ∫ E in a..μ, -I * finiteDimensionalOperatorTrace (D.current i px py * D.lesserII j px py E)

/-- Ordered surface conductivity at the Fermi energy. -/
def sigmaI (i j : Fin 2) (μ hbar P : ℝ) : ℂ :=
  diskConductivity hbar P (D.surfaceKernel i j μ)

/-- Ordered sea conductivity, retaining the lower energy cutoff. -/
def sigmaII (i j : Fin 2) (a μ hbar P : ℝ) : ℂ :=
  diskConductivity hbar P (D.seaKernel i j a μ)

/-- At arbitrary Born strength W the solved RA vertex Γ fixes U = −i(Γ − J).
The existing finite-width tensor supplies I. The additional spectral traces
retain the Born–Dyson derivatives and both supplied field self-energies.
This identity of candidates uses no cancellation of vertex corrections.
The fixed-point interpretation requires a regular ladder and differentiable paths. -/
theorem sigmaI_add_sigmaII_bornDyson (i j : Fin 2) (e v m a μ η W hbar P : ℝ)
    (hG : ∀ s x y, D.green s x y = fun E =>
      finiteCutoffContinuumBornDysonGreenOperator s v m x y E η W hbar P)
    (hJ : ∀ k x y, D.current k x y = currentOperator k e v)
    (hU : D.surfaceSelfEnergy j μ = -I •
      (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
        j e v m μ η W hbar P - currentOperator j e v)) :
    D.sigmaI i j μ hbar P + D.sigmaII i j a μ hbar P =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η W hbar P).component i j +
        diskConductivity hbar P (fun x y =>
          let G := fun s E => finiteCutoffContinuumBornDysonGreenOperator s v m x y E η W hbar P
          let sided := fun s E => spectralTrace (currentOperator i e v) (G s E)
            (deriv (G s) E) (currentOperator j e v) (D.fieldSelfEnergy s j E)
          ∫ E in a..μ, sided .retarded E - sided .advanced E) := by
  refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
  · change diskConductivity hbar P (D.surfaceKernel i j μ) = diskConductivity hbar P (fun x y =>
      FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η W hbar P)
    apply congrArg (diskConductivity hbar P)
    funext x y
    rw [surfaceKernel, lesserI, trace_surfaceGreen, hU, hJ, hJ, hG, hG, smul_smul,
      show I * -I = 1 by rw [mul_neg, ← pow_two, Complex.I_sq, neg_neg], one_smul,
      add_comm (currentOperator j e v), sub_add_cancel, FiniteCutoffBornDyson.surfaceTrace]
  · unfold sigmaII
    apply congrArg (diskConductivity hbar P)
    funext x y
    simp only [seaKernel, lesserII, trace_seaGreen, hG, hJ]

/-- Spectral resolvents with field-independent Hamiltonian and bare currents.
This includes both the clean quadratic slice and the pure cone. -/
def clean (H : ℝ → ℝ → Op) (J : Fin 2 → ℝ → ℝ → Op) (η : ℝ) : LinearField where
  green s x y E := spectralResolvent s (H x y) E η
  current := J
  surfaceSelfEnergy _ _ := 0
  fieldSelfEnergy _ _ _ := 0

variable (H : ℝ → ℝ → Op) (J : Fin 2 → ℝ → ℝ → Op) (η : ℝ)

theorem surfaceKernel_clean (i j : Fin 2) (μ x y : ℝ) :
    (clean H J η).surfaceKernel i j μ x y =
      regularizedStredaSurfacePrimitiveTrace (H x y) (J i x y) (J j x y) μ η := by
  rw [surfaceKernel, lesserI, trace_surfaceGreen,
    regularizedStredaSurfacePrimitiveTrace_eq_suppliedGreen]
  simp only [clean, smul_zero, add_zero, suppliedGreenStredaIPrimitiveTraceKernel,
    retardedResolvent, advancedResolvent]

/-- Clean spectral derivatives give the conventional Středa II kernel
without dropping either same-side field correction. -/
theorem seaKernel_clean (i j : Fin 2) (a μ x y : ℝ)
    (hH : IsSelfAdjoint (H x y)) (hη : 0 < η) :
    (clean H J η).seaKernel i j a μ x y =
      ∫ E in a..μ, regularizedStredaIITraceKernel (H x y) (J i x y) (J j x y) E η := by
  unfold seaKernel
  apply intervalIntegral.integral_congr
  intro E _
  have hd (s : SpectralSide) :
      deriv ((clean H J η).green s x y) E = -(spectralResolvent s (H x y) E η ^ 2) :=
    (hasDerivAt_resolvent_spectralParameterOfRegulator_energy (H x y) hH E
      (s.regulator η) (s.regulator_ne_zero hη.ne')).deriv
  dsimp only
  rw [lesserII, hd, hd]
  exact trace_seaGreen_clean (H x y) (J i x y) (J j x y) E η

/-- Physically normalized clean II at positive width. This identification
does not equate the sea with the full intrinsic response. -/
theorem sigmaII_clean (i j : Fin 2) (a μ hbar P : ℝ)
    (hH : ∀ x y, IsSelfAdjoint (H x y)) (hη : 0 < η) :
    (clean H J η).sigmaII i j a μ hbar P =
      diskConductivity hbar P (fun x y =>
        ∫ E in a..μ, regularizedStredaIITraceKernel (H x y) (J i x y) (J j x y) E η) := by
  apply congrArg (diskConductivity hbar P)
  funext x y
  exact seaKernel_clean H J η i j a μ x y (hH x y) hη

/-- Full finite-regulator comparison for the strict step. Bastin integrates
from a to b, so the lower endpoint must be restored to recover I + II. -/
theorem sigmaI_add_sigmaII_clean (i j : Fin 2) (a b μ hbar P : ℝ)
    (hH : ∀ x y, IsSelfAdjoint (H x y)) (hη : 0 < η) (hμ : μ ∈ Set.Icc a b)
    (hI : DiskIntegrable P ((clean H J η).surfaceKernel i j μ))
    (hII : DiskIntegrable P ((clean H J η).seaKernel i j a μ)) :
    (clean H J η).sigmaI i j μ hbar P + (clean H J η).sigmaII i j a μ hbar P =
      diskConductivity hbar P (fun x y =>
        regularizedTracedBastinEnergyIntegral (H x y) (J i x y) (J j x y) η a b
          (fun E => (zeroTemperatureOccupation μ E : ℂ)) +
        regularizedStredaSurfacePrimitiveTrace (H x y) (J i x y) (J j x y) a η) := by
  rw [sigmaI, sigmaII, diskConductivity_add hbar hI hII]
  apply congrArg (diskConductivity hbar P)
  funext x y
  rw [surfaceKernel_clean, seaKernel_clean H J η i j a μ x y (hH x y) hη,
    regularizedTracedBastinEnergyIntegral_zeroTemperatureOccupation (hH x y) hη hμ]
  ring

/-- In the zero-disorder specialization the existing finite-broadening
Born–Dyson tensor supplies precisely the surface part of the sum. -/
theorem sigmaI_add_sigmaII_zero_disorder (i j : Fin 2) (e v m a μ hbar P : ℝ)
    (hη : 0 < η) :
    let H := hamiltonianOperator v m
    let J := fun k (_ _ : ℝ) => currentOperator k e v
    let C := clean H J η
    C.sigmaI i j μ hbar P + C.sigmaII i j a μ hbar P =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η 0 hbar P).component i j +
        diskConductivity hbar P (fun x y =>
          ∫ E in a..μ, regularizedStredaIITraceKernel
            (H x y) (J i x y) (J j x y) E η) := by
  intro H J C
  refine congrArg₂ (fun x y : ℂ => x + y) ?_
    (sigmaII_clean H J η i j a μ hbar P (hamiltonianOperator_isSelfAdjoint v m) hη)
  change diskConductivity hbar P ((clean H J η).surfaceKernel i j μ) =
    diskConductivity hbar P (fun x y =>
    FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η 0 hbar P)
  apply congrArg (diskConductivity hbar P)
  funext x y
  rw [surfaceKernel_clean]
  exact (FiniteCutoffBornDyson.surfaceTrace_zero_disorder i j e v m x y μ η hbar P hη).symm

end LinearField
end
end QuantumTheory.Models.MassiveDirac.Keldysh
