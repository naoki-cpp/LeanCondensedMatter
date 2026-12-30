import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.QuantumTheory.Occupation.ZeroTemperature
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.Streda.TraceKernel
import LeanCondensedMatter.Transport.Streda.TraceRepresentation

set_option linter.style.header false

/-!
# Zero-temperature Keldysh conductivity on a momentum disk

[Onoda, Sugimoto and Nagaosa, Eqs. (16)–(17)](https://arxiv.org/pdf/cond-mat/0605580#page=3).
Use the strict Fermi step on a finite energy window. Evaluate I at μ and
integrate II from the lower cutoff to μ before the momentum integral.
The measured current is field independent. Any explicit variation of that
observable would contribute a separate contact term.
-/

namespace QuantumTheory.Transport.Keldysh

noncomputable section

open MeasureTheory

/-- Polar disk integration of a charge-weighted trace with ℏ/(2π) and
one physical momentum measure. -/
def diskConductivity (hbar P : ℝ) [NeZero hbar] (f : ℝ → ℝ → ℂ) (hf : DiskIntegrable P f) : ℂ :=
  (bastinStredaConductivityNormalization hbar (momentumMeasurePrefactor hbar) : ℂ) *
    diskIntegral P f hf

namespace LinearField

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (D : LinearField V (ℝ × ℝ) ι)

/-- Existence of each surface trace integral on the disk. -/
def SurfaceIntegrable (μ P : ℝ) : Prop :=
  ∀ i j, DiskIntegrable P (fun x y => D.surfaceKernel i j μ (x, y))

/-- The iterated energy and momentum integral for one ordered current pair. -/
structure SeaDiskIntegrable (i j : ι) (a μ P : ℝ) : Prop where
  energy : ∀ p, D.SeaRegular i j a μ p
  disk : DiskIntegrable P (fun x y => D.seaKernel i j a μ (x, y) (energy (x, y)))

/-- Existence of each occupied trace integral on the disk. -/
def SeaIntegrable (a μ P : ℝ) : Prop :=
  ∀ i j, D.SeaDiskIntegrable i j a μ P

/-- Ordered surface conductivity at the Fermi energy. -/
def sigmaI (i j : ι) (μ hbar P : ℝ) [NeZero hbar]
    (hi : DiskIntegrable P (fun x y => D.surfaceKernel i j μ (x, y))) : ℂ :=
  diskConductivity hbar P (fun x y => D.surfaceKernel i j μ (x, y)) hi

/-- Ordered sea conductivity, retaining the lower energy cutoff. -/
def sigmaII (i j : ι) (a μ hbar P : ℝ) [NeZero hbar]
    (hi : D.SeaDiskIntegrable i j a μ P) : ℂ :=
  diskConductivity hbar P (fun x y => D.seaKernel i j a μ (x, y) (hi.energy (x, y))) hi.disk

/-- Full finite-regulator comparison for the strict step. Bastin integrates
from a to b, so the lower endpoint must be restored to recover I + II. -/
theorem sigmaI_add_sigmaII_clean [CompleteSpace V]
    (H : ℝ × ℝ → V →L[ℂ] V) (J : ι → ℝ × ℝ → V →L[ℂ] V) (η : ℝ)
    (i j : ι) (a b μ hbar P : ℝ) [NeZero hbar]
    (hH : ∀ p, IsSelfAdjoint (H p)) (hη : 0 < η) (hμ : μ ∈ Set.Icc a b)
    (hI : DiskIntegrable P (fun x y => (clean H J η).surfaceKernel i j μ (x, y)))
    (hII : (clean H J η).SeaDiskIntegrable i j a μ P) :
    sigmaI (clean H J η) i j μ hbar P hI + sigmaII (clean H J η) i j a μ hbar P hII =
      diskConductivity hbar P (fun x y =>
        regularizedTracedBastinEnergyIntegral (H (x, y)) (J i (x, y)) (J j (x, y)) η a b
          (fun E => (zeroTemperatureOccupation μ E : ℂ)) (hH (x, y)) hη
          (intervalIntegrable_zeroTemperatureOccupation_complex μ a b) +
        regularizedStredaSurfacePrimitiveTrace (H (x, y)) (J i (x, y)) (J j (x, y)) a η)
        (by
          convert hI.add hII.disk using 1
          exact funext fun x => funext fun y =>
            (surfaceKernel_add_seaKernel_clean H J η i j a b μ (x, y) (hH (x, y)) hη hμ).symm) := by
  unfold sigmaI sigmaII diskConductivity
  rw [← mul_add, ← diskIntegral_add hI hII.disk]
  apply congrArg (_ * ·)
  exact diskIntegral_congr _ _ (funext fun x => funext fun y =>
    surfaceKernel_add_seaKernel_clean H J η i j a b μ (x, y) (hH (x, y)) hη hμ)

end LinearField

end

end QuantumTheory.Transport.Keldysh
