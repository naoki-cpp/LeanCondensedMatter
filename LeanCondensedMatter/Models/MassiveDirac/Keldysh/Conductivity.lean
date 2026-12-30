import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.TraceBridge
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import LeanCondensedMatter.Transport.Resolvent.Basic
import LeanCondensedMatter.Transport.Streda.TraceKernel

set_option linter.style.header false

/-!
# Born–Dyson comparison for the massive Dirac cone

The dressed surface tensor supplies I. The occupied response II retains
both field self-energies and the derivatives of the supplied propagators.
-/

namespace QuantumTheory.Models.MassiveDirac.Keldysh

noncomputable section

open QuantumTheory.Transport.Keldysh
open QuantumTheory.Transport
open QuantumTheory.Transport.Keldysh.LinearField
open Complex (I)

variable (D : LinearField DiracHilbert (ℝ × ℝ) (Fin 2))

/-- At arbitrary Born strength W the solved RA vertex Γ fixes U = −i(Γ − J).
The existing finite-width tensor supplies I. The additional spectral traces
retain the Born–Dyson derivatives and both supplied field self-energies.
This identity of candidates uses no cancellation of vertex corrections.
The fixed-point interpretation requires a regular ladder and differentiable paths. -/
theorem sigmaI_add_sigmaII_bornDyson (i j : Fin 2) (e v m a μ η W hbar P : ℝ) [NeZero hbar]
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
  · change diskConductivity hbar P (fun x y => D.surfaceKernel i j μ (x, y)) =
      diskConductivity hbar P (fun x y =>
        FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η W hbar P)
    apply congrArg (diskConductivity hbar P)
    funext x y
    rw [surfaceKernel, lesserI, hU, hJ, hJ, hG, hG, trace_surfaceGreen_dressed,
      FiniteCutoffBornDyson.surfaceTrace]
  · unfold sigmaII
    apply congrArg (diskConductivity hbar P)
    funext x y
    simp only [seaKernel, lesserII, trace_seaGreen, hG, hJ]

/-- In the zero-disorder specialization the existing finite-broadening
Born–Dyson tensor supplies precisely the surface part of the sum. -/
theorem sigmaI_add_sigmaII_zero_disorder (i j : Fin 2) (e v m a μ hbar P : ℝ) [NeZero hbar]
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
    (congrArg (diskConductivity hbar P) (funext fun x => funext fun y =>
      seaKernel_clean H J η i j a μ (x, y) (hamiltonianOperator_isSelfAdjoint v m x y) hη))
  change diskConductivity hbar P (fun x y => (clean H J η).surfaceKernel i j μ (x, y)) =
    diskConductivity hbar P (fun x y =>
    FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η 0 hbar P)
  apply congrArg (diskConductivity hbar P)
  funext x y
  rw [surfaceKernel_clean]
  exact (FiniteCutoffBornDyson.surfaceTrace_zero_disorder i j e v m x y μ η hbar P hη).symm

end
end QuantumTheory.Models.MassiveDirac.Keldysh
