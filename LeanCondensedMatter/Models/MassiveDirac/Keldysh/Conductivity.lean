import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Transport.Keldysh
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

open QuantumTheory.Transport.Keldysh
open QuantumTheory.Transport MeasureTheory
open Complex (I)

local notation "Op" => (DiracHilbert →L[ℂ] DiracHilbert)

/-- Polar disk integration of a charge-weighted trace with ℏ/(2π) and
one physical momentum measure. -/
def diskConductivity (hbar P : ℝ) (f : ℝ → ℝ → ℂ) : ℂ :=
  (bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℂ) *
    diskIntegral P f

private theorem diskConductivity_add {P : ℝ} {f g : ℝ → ℝ → ℂ}
    (hbar : ℝ) (hf : DiskIntegrable P f) (hg : DiskIntegrable P g) :
    diskConductivity hbar P f + diskConductivity hbar P g =
      diskConductivity hbar P (fun x y => f x y + g x y) := by
  unfold diskConductivity
  rw [diskIntegral_add hf hg, mul_add]

open QuantumTheory.Transport.Keldysh.LinearField

variable (D : LinearField DiracHilbert (ℝ × ℝ) (Fin 2))

/-- Ordered surface conductivity at the Fermi energy. -/
def sigmaI (i j : Fin 2) (μ hbar P : ℝ) : ℂ :=
  diskConductivity hbar P (fun x y => D.surfaceKernel i j μ (x, y))

/-- Ordered sea conductivity, retaining the lower energy cutoff. -/
def sigmaII (i j : Fin 2) (a μ hbar P : ℝ) : ℂ :=
  diskConductivity hbar P (fun x y => D.seaKernel i j a μ (x, y))

/-- At arbitrary Born strength W the solved RA vertex Γ fixes U = −i(Γ − J).
The existing finite-width tensor supplies I. The additional spectral traces
retain the Born–Dyson derivatives and both supplied field self-energies.
This identity of candidates uses no cancellation of vertex corrections.
The fixed-point interpretation requires a regular ladder and differentiable paths. -/
theorem sigmaI_add_sigmaII_bornDyson (i j : Fin 2) (e v m a μ η W hbar P : ℝ)
    (hG : ∀ s x y, D.green s (x, y) = fun E =>
      finiteCutoffContinuumBornDysonGreenOperator s v m x y E η W hbar P)
    (hJ : ∀ k x y, D.current k (x, y) = currentOperator k e v)
    (hU : D.surfaceSelfEnergy j μ = -I •
      (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
        j e v m μ η W hbar P - currentOperator j e v)) :
    sigmaI D i j μ hbar P + sigmaII D i j a μ hbar P =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η W hbar P).component i j +
        diskConductivity hbar P (fun x y =>
          let G := fun s E => finiteCutoffContinuumBornDysonGreenOperator s v m x y E η W hbar P
          let sided := fun s E => spectralTrace (currentOperator i e v) (G s E)
            (deriv (G s) E) (currentOperator j e v) (D.fieldSelfEnergy s j E)
          ∫ E in a..μ, sided .retarded E - sided .advanced E) := by
  refine congrArg₂ (fun x y : ℂ => x + y) ?_ ?_
  · change diskConductivity hbar P (fun x y => D.surfaceKernel i j μ (x, y)) = diskConductivity hbar P (fun x y =>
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

variable (H : ℝ × ℝ → Op) (J : Fin 2 → ℝ × ℝ → Op) (η : ℝ)

/-- Physically normalized clean II at positive width. This identification
does not equate the sea with the full intrinsic response. -/
theorem sigmaII_clean (i j : Fin 2) (a μ hbar P : ℝ)
    (hH : ∀ p, IsSelfAdjoint (H p)) (hη : 0 < η) :
    sigmaII (clean H J η) i j a μ hbar P =
      diskConductivity hbar P (fun x y =>
        ∫ E in a..μ, regularizedStredaIITraceKernel (H (x, y)) (J i (x, y)) (J j (x, y)) E η) := by
  apply congrArg (diskConductivity hbar P)
  funext x y
  exact seaKernel_clean H J η i j a μ (x, y) (hH (x, y)) hη

/-- Full finite-regulator comparison for the strict step. Bastin integrates
from a to b, so the lower endpoint must be restored to recover I + II. -/
theorem sigmaI_add_sigmaII_clean (i j : Fin 2) (a b μ hbar P : ℝ)
    (hH : ∀ p, IsSelfAdjoint (H p)) (hη : 0 < η) (hμ : μ ∈ Set.Icc a b)
    (hI : DiskIntegrable P (fun x y => (clean H J η).surfaceKernel i j μ (x, y)))
    (hII : DiskIntegrable P (fun x y => (clean H J η).seaKernel i j a μ (x, y))) :
    sigmaI (clean H J η) i j μ hbar P + sigmaII (clean H J η) i j a μ hbar P =
      diskConductivity hbar P (fun x y =>
        regularizedTracedBastinEnergyIntegral (H (x, y)) (J i (x, y)) (J j (x, y)) η a b
          (fun E => (zeroTemperatureOccupation μ E : ℂ)) +
        regularizedStredaSurfacePrimitiveTrace (H (x, y)) (J i (x, y)) (J j (x, y)) a η) := by
  rw [sigmaI, sigmaII, diskConductivity_add hbar hI hII]
  apply congrArg (diskConductivity hbar P)
  funext x y
  exact surfaceKernel_add_seaKernel_clean H J η i j a b μ (x, y) (hH (x, y)) hη hμ

/-- In the zero-disorder specialization the existing finite-broadening
Born–Dyson tensor supplies precisely the surface part of the sum. -/
theorem sigmaI_add_sigmaII_zero_disorder (i j : Fin 2) (e v m a μ hbar P : ℝ)
    (hη : 0 < η) :
    let H := fun p : ℝ × ℝ => hamiltonianOperator v m p.1 p.2
    let J := fun k (_ : ℝ × ℝ) => currentOperator k e v
    let C := clean H J η
    sigmaI C i j μ hbar P + sigmaII C i j a μ hbar P =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η 0 hbar P).component i j +
        diskConductivity hbar P (fun x y =>
          ∫ E in a..μ, regularizedStredaIITraceKernel
            (H (x, y)) (J i (x, y)) (J j (x, y)) E η) := by
  intro H J C
  refine congrArg₂ (fun x y : ℂ => x + y) ?_
    (sigmaII_clean H J η i j a μ hbar P (fun p => hamiltonianOperator_isSelfAdjoint v m p.1 p.2) hη)
  change diskConductivity hbar P (fun x y => (clean H J η).surfaceKernel i j μ (x, y)) =
    diskConductivity hbar P (fun x y =>
    FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η 0 hbar P)
  apply congrArg (diskConductivity hbar P)
  funext x y
  rw [surfaceKernel_clean]
  exact (FiniteCutoffBornDyson.surfaceTrace_zero_disorder i j e v m x y μ η hbar P hη).symm

end
end QuantumTheory.Models.MassiveDirac.Keldysh
