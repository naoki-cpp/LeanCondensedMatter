import LeanCondensedMatter.Models.MassiveDirac.Conductivity.FiniteBroadeningBornLadder
import LeanCondensedMatter.Models.MassiveDirac.Disorder.Vertex.BornDyson.DressedCurrent
import LeanCondensedMatter.Models.MassiveDirac.Model.Operator
import LeanCondensedMatter.Models.MassiveDirac.Streda.BornLadder.TraceBridge
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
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
open MeasureTheory

variable (D : LinearField DiracHilbert (ℝ × ℝ) (Fin 2))

private theorem surface_eq (i j : Fin 2) (e v m μ η W hbar P : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hi : DiskIntegrable P (fun x y => D.surfaceKernel i j μ (x, y)))
    (he : (fun x y => D.surfaceKernel i j μ (x, y)) = fun x y =>
      FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η W hbar P) :
    sigmaI D i j μ hbar P hi =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η W hbar P hη hW hP).component i j := by
  let f := fun x y => FiniteCutoffBornDyson.surfaceTrace i j e v m x y μ η W hbar P
  have hf : DiskIntegrable P f := (congrArg (DiskIntegrable P) he).mp hi
  change diskConductivity hbar P _ hi = diskConductivity hbar P f hf
  unfold diskConductivity
  apply congrArg (_ * ·)
  exact diskIntegral_congr _ _ he

/-- At nonnegative Born strength W the solved RA vertex Γ fixes U = −i(Γ − J).
The existing finite-width tensor supplies I. The additional spectral traces
retain the Born–Dyson derivatives and both supplied field self-energies.
This identity of candidates uses no cancellation of vertex corrections.
The derivative witnesses are required only on the integration window. -/
theorem sigmaI_add_sigmaII_bornDyson (i j : Fin 2) (e v m a μ η W hbar P : ℝ) [NeZero hbar]
    (hη : η ≠ 0) (hW : 0 ≤ W) (hP : 0 ≤ P)
    (hG : ∀ s x y, D.green s (x, y) = fun E =>
      finiteCutoffContinuumBornDysonGreenOperator s v m x y E η W hbar P)
    (hJ : ∀ k x y, D.current k (x, y) = currentOperator k e v)
    (hU : D.surfaceSelfEnergy j μ = -I •
      (finiteCutoffContinuumBornDysonRetardedAdvancedDressedSourceCurrentOperator
        j e v m μ η W hbar P - currentOperator j e v))
    (hI : DiskIntegrable P (fun x y => D.surfaceKernel i j μ (x, y)))
    (hII : D.SeaDiskIntegrable i j a μ P) :
    let G := fun x y s E => finiteCutoffContinuumBornDysonGreenOperator s v m x y E η W hbar P
    ∀ (dG : ℝ → ℝ → SpectralSide → ℝ → DiracHilbert →L[ℂ] DiracHilbert)
      (hd : ∀ x y s, ∀ E ∈ Set.uIcc a μ, HasDerivAt (G x y s) (dG x y s E) E),
    let sided := fun x y s E => spectralTrace (currentOperator i e v) (G x y s E)
      (dG x y s E) (currentOperator j e v) (D.fieldSelfEnergy s j E)
    ∀ (_he : ∀ x y, IntervalIntegrable (fun E => sided x y .retarded E - sided x y .advanced E)
        volume a μ),
    sigmaI D i j μ hbar P hI + sigmaII D i j a μ hbar P hII =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η W hbar P hη hW hP).component i j +
        diskConductivity hbar P (fun x y =>
          ∫ E in a..μ, sided x y .retarded E - sided x y .advanced E)
          (by
            convert hII.disk using 1
            funext x y
            unfold seaKernel
            apply intervalIntegral.integral_congr
            intro E hE
            have hD (s : SpectralSide) : HasDerivAt (D.green s (x, y)) (dG x y s E) E := by
              rw [hG]
              exact hd x y s E hE
            rw [occupied, dite_eq_left hE, lesserII, (hD .retarded).deriv, (hD .advanced).deriv,
              trace_seaGreen, hG, hG, hJ, hJ]) := by
  intro G dG hd sided _he
  refine congrArg₂ (· + ·) (surface_eq D i j e v m μ η W hbar P hη hW hP hI ?_) ?_
  · funext x y
    rw [surfaceKernel, lesserI, hU, hJ, hJ, hG, hG, trace_surfaceGreen_dressed,
      FiniteCutoffBornDyson.surfaceTrace]
  · unfold sigmaII diskConductivity
    apply congrArg (_ * ·)
    apply diskIntegral_congr
    funext x y
    unfold seaKernel
    apply intervalIntegral.integral_congr
    intro E hE
    have hD (s : SpectralSide) : HasDerivAt (D.green s (x, y)) (dG x y s E) E := by
      rw [hG]
      exact hd x y s E hE
    rw [occupied, dite_eq_left hE, lesserII, (hD .retarded).deriv, (hD .advanced).deriv,
      trace_seaGreen, hG, hG, hJ, hJ]

/-- In the zero-disorder specialization the existing finite-broadening
Born–Dyson tensor supplies precisely the surface part of the sum. -/
theorem sigmaI_add_sigmaII_zero_disorder (i j : Fin 2) (e v m a μ hbar P : ℝ) [NeZero hbar]
    (hη : 0 < η) (hP : 0 ≤ P) :
    let H := fun p : ℝ × ℝ => hamiltonianOperator v m p.1 p.2
    let J := fun k (_ : ℝ × ℝ) => currentOperator k e v
    let C := clean H J η
    ∀ (hI : DiskIntegrable P (fun x y => C.surfaceKernel i j μ (x, y)))
      (hII : C.SeaDiskIntegrable i j a μ P),
    sigmaI C i j μ hbar P hI + sigmaII C i j a μ hbar P hII =
      (FiniteCutoffBornDyson.surfaceTensor e v m μ η 0 hbar P hη.ne' le_rfl hP).component i j +
        diskConductivity hbar P (fun x y =>
          ∫ E in a..μ, regularizedStredaIITraceKernel
            (H (x, y)) (J i (x, y)) (J j (x, y)) E η)
          (by
            convert hII.disk using 1
            exact funext fun x => funext fun y =>
              (seaKernel_clean H J η i j a μ (x, y) (hamiltonianOperator_isSelfAdjoint v m x y) hη).symm) := by
  intro H J C hI hII
  have _hi (x y : ℝ) : IntervalIntegrable (fun E => regularizedStredaIITraceKernel
      (H (x, y)) (J i (x, y)) (J j (x, y)) E η) volume a μ :=
    (continuous_regularizedStredaIITraceKernel_energy
      (H (x, y)) (hamiltonianOperator_isSelfAdjoint v m x y)
      (J i (x, y)) (J j (x, y)) η hη).intervalIntegrable a μ
  refine congrArg₂ (· + ·) (surface_eq C i j e v m μ η 0 hbar P hη.ne' le_rfl hP hI ?_) ?_
  · funext x y
    unfold C
    rw [surfaceKernel_clean]
    exact (FiniteCutoffBornDyson.surfaceTrace_zero_disorder i j e v m x y μ η hbar P hη).symm
  · unfold sigmaII diskConductivity
    apply congrArg (_ * ·)
    exact diskIntegral_congr _ _ (funext fun x => funext fun y =>
      seaKernel_clean H J η i j a μ (x, y) (hamiltonianOperator_isSelfAdjoint v m x y) hη)

end
end QuantumTheory.Models.MassiveDirac.Keldysh
