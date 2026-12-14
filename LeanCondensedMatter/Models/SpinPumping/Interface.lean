import LeanCondensedMatter.QuantumMechanics.SingleParticle.Continuum.Hamiltonian.SelfAdjoint1D
import LeanCondensedMatter.Math.OperatorTheory.Unbounded.BoundedResolvent
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

set_option linter.style.header false

/-!
# Spin-resolved FM/NM step interface

For collinear magnetization without spin-orbit coupling, Chen and Zhang,
Phys. Rev. Lett. 114, 126602 (2015), supplement (S12), (S16),
use the scalar spin-channel potential `V₀ - s Jex` on the FM half-line
and zero on the NM half-line, with `s = ±1`. The value at the single
interface point is irrelevant for the Lebesgue multiplication operator.

Use the existing self-adjoint Schrödinger operator on the Sobolev domain
and its nonreal resolvent; no spatial or spectral discretization is
needed. The complex energy represents longitudinal energy
`E - E_parallel ± iη`. The resolvent equation is an equality in L²
with the distributional Laplacian. Its integral kernel, matching of
classical representatives at the interface, and the real-energy
outgoing boundary value are separate analytical targets.
-/

namespace QuantumTheory.Models.SpinPumping

open MeasureTheory QuantumMechanics.SingleParticle.Continuum
open scoped ENNReal MeasureTheory

noncomputable section

/-- Spin-channel potential of a collinear FM/NM interface, with FM at
negative coordinate and NM at positive coordinate (Chen–Zhang S16).
The parameter `s` is the spin projection sign in the physical model. -/
def interfacePotential (V₀ Jex s : ℝ) : ℝ → ℝ :=
  (Set.Iio 0).indicator (fun _ => V₀ - s * Jex)

/-- The discontinuous step is a bounded real multiplier on the full line. -/
theorem interfacePotential_memLp (V₀ Jex s : ℝ) :
    MemLp (fun x => (interfacePotential V₀ Jex s x : ℂ)) ∞
      (volume : Measure ℝ) := by
  have hfun : (fun x => (interfacePotential V₀ Jex s x : ℂ)) =
      (Set.Iio (0 : ℝ)).indicator (fun _ => ((V₀ - s * Jex : ℝ) : ℂ)) := by
    funext x
    by_cases hx : x ∈ Set.Iio (0 : ℝ) <;>
      simp [interfacePotential, Set.indicator_apply, hx]
  rw [hfun]
  exact (memLp_top_const ((V₀ - s * Jex : ℝ) : ℂ)).indicator
    measurableSet_Iio.nullMeasurableSet

/-- The canonical nonreal resolvent of the spin-channel Hamiltonian
solves precisely the inhomogeneous longitudinal Schrödinger equation
(S12) on the Sobolev domain. The right-hand side is an arbitrary L²
source, not a delta distribution. This characterizes the resolvent
without introducing a model-specific Green operator or assuming a kernel. -/
theorem interfaceResolvent_eq_solution
    (κ V₀ Jex s : ℝ) (hκ : κ ≠ 0) (z : ℂ) (hz : z.im ≠ 0)
    (f : ContinuumL2Wavefunction1D) (u : continuumH2Domain1D) :
    let A := continuumRealPotentialSchrodingerHamiltonian1D κ
      (interfacePotential V₀ Jex s) (interfacePotential_memLp V₀ Jex s)
    let hA := continuumRealPotentialSchrodingerHamiltonian1D_isSelfAdjoint κ
      (interfacePotential V₀ Jex s) (interfacePotential_memLp V₀ Jex s) hκ
    z • (u : ContinuumL2Wavefunction1D) -
        (-(κ : ℂ) • continuumH2Laplacian1D u +
          l2MultiplicationOperator1D
            (realLInfMultiplier1D (interfacePotential V₀ Jex s)
              (interfacePotential_memLp V₀ Jex s))
            (u : ContinuumL2Wavefunction1D)) = f ↔
      (u : ContinuumL2Wavefunction1D) = LinearPMap.nonrealResolvent A hA z hz f := by
  dsimp only
  let A := continuumRealPotentialSchrodingerHamiltonian1D κ
    (interfacePotential V₀ Jex s) (interfacePotential_memLp V₀ Jex s)
  let hA := continuumRealPotentialSchrodingerHamiltonian1D_isSelfAdjoint κ
    (interfacePotential V₀ Jex s) (interfacePotential_memLp V₀ Jex s) hκ
  let e := LinearPMap.nonrealShiftLinearEquiv A hA z hz
  change e u = f ↔ (u : ContinuumL2Wavefunction1D) =
    (e.symm f : ContinuumL2Wavefunction1D)
  constructor
  · intro hu
    exact congrArg Subtype.val (e.injective (hu.trans (e.apply_symm_apply f).symm))
  · intro hu
    have he : u = e.symm f := Subtype.ext hu
    rw [he, e.apply_symm_apply]

end
end QuantumTheory.Models.SpinPumping
