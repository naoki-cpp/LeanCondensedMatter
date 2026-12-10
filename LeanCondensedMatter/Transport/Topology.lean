/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Crystal.Brillouin
import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Complex.Module

set_option linter.style.header false

/-!
# Periodic Bloch data

This module provides the global covering-space data used by clean topological transport.

The momentum dependence lives on a real normed vector space and is periodic under a reciprocal
lattice. Hamiltonians are smooth self-adjoint bounded operators. Projector families are smooth
star projections, so self-adjointness and idempotence reuse Mathlib's `IsStarProjection` rather
than being duplicated as project-local fields.

No spectral-calculus construction of the occupied projector is assumed here. A later gapped
Hamiltonian bridge can prove that a concrete periodic projector is the occupied spectral projector.
-/

namespace QuantumTheory.Transport.Topology

noncomputable section

variable {K H : Type*}
variable [NormedAddCommGroup K] [NormedSpace ℝ K]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A smooth self-adjoint Bloch Hamiltonian on the covering momentum space, periodic under the
reciprocal lattice `Lstar`. -/
structure PeriodicBlochHamiltonian (Lstar : Submodule ℤ K) where
  /-- Momentum-dependent single-particle Hamiltonian. -/
  hamiltonian : K → H →L[ℂ] H
  /-- Self-adjointness at every momentum. -/
  selfAdjoint : ∀ k, IsSelfAdjoint (hamiltonian k)
  /-- Reciprocal-lattice periodicity on the covering momentum space. -/
  periodic : ∀ (G : Lstar) (k : K), hamiltonian (G +ᵥ k) = hamiltonian k
  /-- Smooth momentum dependence. -/
  smooth : ContDiff ℝ ⊤ hamiltonian

namespace PeriodicBlochHamiltonian

/-- The Fermi level lies outside the spectrum at every momentum. This is the clean band-gap
condition used by the TKNN construction; no uniform numerical gap size is imposed until a
downstream analytic argument requires one. -/
def IsFermiGapped {Lstar : Submodule ℤ K}
    (data : PeriodicBlochHamiltonian (H := H) Lstar) (fermiLevel : ℝ) : Prop :=
  ∀ k, (fermiLevel : ℂ) ∉ spectrum ℂ (data.hamiltonian k)

end PeriodicBlochHamiltonian

/-- A smooth periodic family of orthogonal projectors on the covering momentum space.

The projector property is represented by Mathlib's `IsStarProjection`, which packages
self-adjointness and idempotence. This is the gauge-invariant global datum consumed by projector
Berry curvature and Chern integration. -/
structure PeriodicBlochProjector (Lstar : Submodule ℤ K) where
  /-- Momentum-dependent orthogonal projector. -/
  projector : K → H →L[ℂ] H
  /-- Each operator is a self-adjoint idempotent. -/
  isStarProjection : ∀ k, IsStarProjection (projector k)
  /-- Reciprocal-lattice periodicity on the covering momentum space. -/
  periodic : ∀ (G : Lstar) (k : K), projector (G +ᵥ k) = projector k
  /-- Smooth momentum dependence. -/
  smooth : ContDiff ℝ ⊤ projector

/-- Finite-band clean Bloch data with an explicitly supplied occupied spectral projector.

The projector is characterized without a global eigenvector gauge: on every Hamiltonian
eigenvector it acts as the identity below the Fermi level and as zero above it. The separate
Fermi-gap field excludes the boundary case. This is the first vertical-slice boundary; constructing
the projector from functional calculus can be added later without changing downstream topology. -/
structure GappedBlochSystem (Lstar : Submodule ℤ K) [FiniteDimensional ℂ H] where
  /-- Smooth periodic self-adjoint Bloch Hamiltonian. -/
  blochHamiltonian : PeriodicBlochHamiltonian (H := H) Lstar
  /-- Fermi energy separating occupied and unoccupied bands. -/
  fermiLevel : ℝ
  /-- The Fermi level lies in the resolvent set at every momentum. -/
  fermiGap : blochHamiltonian.IsFermiGapped fermiLevel
  /-- Smooth periodic occupied projector. -/
  occupiedProjector : PeriodicBlochProjector (H := H) Lstar
  /-- Spectral characterization of the occupied projector on Hamiltonian eigenvectors. -/
  occupiedProjector_apply_eigenvector :
    ∀ (k : K) (energy : ℝ) (x : H),
      blochHamiltonian.hamiltonian k x = (energy : ℂ) • x →
        occupiedProjector.projector k x =
          if energy < fermiLevel then x else 0

namespace PeriodicBlochProjector

/-- Directional derivative of a smooth projector family on the covering momentum space. -/
noncomputable def directionalDerivative {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k direction : K) :
    H →L[ℂ] H :=
  (fderiv ℝ data.projector k) direction

/-- Directional derivatives of a smooth orthogonal-projector family remain
self-adjoint. This follows by differentiating the pointwise identity `P⋆ = P` over the real
momentum space. -/
theorem directionalDerivative_isSelfAdjoint {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k direction : K) :
    IsSelfAdjoint (data.directionalDerivative k direction) := by
  have hstar :
      (fun q : K => star (data.projector q)) = data.projector := by
    funext q
    exact (data.isStarProjection q).isSelfAdjoint
  have hderiv :=
    congrArg (fun f : K → H →L[ℂ] H => fderiv ℝ f k) hstar
  rw [fderiv_star] at hderiv
  have hdir := congrArg
    (fun D : K →L[ℝ] (H →L[ℂ] H) => D direction) hderiv
  change star (data.directionalDerivative k direction) =
    data.directionalDerivative k direction
  simpa [directionalDerivative] using hdir

/-- The Fréchet derivative of a reciprocal-lattice-periodic smooth projector family is periodic. -/
theorem fderiv_projector_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (G : Lstar) (k : K) :
    fderiv ℝ data.projector (G +ᵥ k) = fderiv ℝ data.projector k := by
  let shift : K → K := fun q => G +ᵥ q
  have hshift_eq : shift = fun q : K => (G : K) + q := by
    funext q
    simp [shift, Submodule.vadd_def, vadd_eq_add]
  have hdiff : Differentiable ℝ data.projector :=
    data.smooth.differentiable (by simp)
  have hshift : DifferentiableAt ℝ shift k := by
    rw [hshift_eq]
    fun_prop
  have hcomp := fderiv_comp (𝕜 := ℝ) (x := k)
    (f := shift) (g := data.projector) (hdiff (shift k)) hshift
  have hperiodic : data.projector ∘ shift = data.projector := by
    funext q
    exact data.periodic G q
  have hshiftDeriv : fderiv ℝ shift k = .id ℝ K := by
    rw [hshift_eq]
    exact ((hasFDerivAt_id (𝕜 := ℝ) k).const_add (G : K)).fderiv
  rw [hperiodic, hshiftDeriv] at hcomp
  simpa [shift] using hcomp.symm

/-- Directional projector derivatives inherit reciprocal-lattice periodicity. -/
theorem directionalDerivative_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar)
    (G : Lstar) (k direction : K) :
    data.directionalDerivative (G +ᵥ k) direction =
      data.directionalDerivative k direction := by
  rw [directionalDerivative, directionalDerivative,
    data.fderiv_projector_periodic G k]

variable [FiniteDimensional ℂ H]

/-- Scalar projector Berry curvature specialized to a periodic Bloch family. -/
noncomputable def berryCurvatureComplex {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) : ℂ :=
  BerryGeometry.projectorCurvatureComplex (data.projector k)
    (data.directionalDerivative k u) (data.directionalDerivative k v)

/-- Projector curvature is antisymmetric in its two momentum directions. -/
theorem berryCurvatureComplex_swap {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    data.berryCurvatureComplex k v u = -data.berryCurvatureComplex k u v :=
  BerryGeometry.projectorCurvatureComplex_swap _ _ _

/-- The complex projector-curvature expression is reciprocal-lattice periodic in momentum. -/
theorem berryCurvatureComplex_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar)
    (G : Lstar) (k u v : K) :
    data.berryCurvatureComplex (G +ᵥ k) u v =
      data.berryCurvatureComplex k u v := by
  rw [berryCurvatureComplex, berryCurvatureComplex,
    data.periodic G k,
    data.directionalDerivative_periodic G k u,
    data.directionalDerivative_periodic G k v]

/-- The complex projector-curvature expression is real by the pointwise trace identity. -/
theorem berryCurvatureComplex_isSelfAdjoint {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    IsSelfAdjoint (data.berryCurvatureComplex k u v) :=
  BerryGeometry.projectorCurvatureComplex_isSelfAdjoint _ _ _
    (data.isStarProjection k).isSelfAdjoint
    (data.directionalDerivative_isSelfAdjoint k u)
    (data.directionalDerivative_isSelfAdjoint k v)

/-- Projector Berry curvature, transported losslessly from its self-adjoint complex expression to
a real scalar. -/
private noncomputable def berryCurvatureSelfAdjoint {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) : selfAdjoint ℂ :=
  ⟨data.berryCurvatureComplex k u v, data.berryCurvatureComplex_isSelfAdjoint k u v⟩

/-- Real-valued gauge-invariant projector Berry curvature. -/
noncomputable def berryCurvature {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) : ℝ :=
  Complex.selfAdjointEquiv (data.berryCurvatureSelfAdjoint k u v)

/-- Coercing the real projector curvature back to `ℂ` recovers the complex trace formula exactly. -/
theorem coe_berryCurvature {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    (data.berryCurvature k u v : ℂ) = data.berryCurvatureComplex k u v := by
  exact Complex.coe_selfAdjointEquiv (data.berryCurvatureSelfAdjoint k u v)

/-- Real projector Berry curvature is antisymmetric in its momentum directions. -/
theorem berryCurvature_swap {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    data.berryCurvature k v u = -data.berryCurvature k u v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, coe_berryCurvature, coe_berryCurvature,
    data.berryCurvatureComplex_swap]

/-- Real projector Berry curvature is reciprocal-lattice periodic in momentum. -/
theorem berryCurvature_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar)
    (G : Lstar) (k u v : K) :
    data.berryCurvature (G +ᵥ k) u v = data.berryCurvature k u v := by
  apply Complex.ofReal_injective
  rw [coe_berryCurvature, coe_berryCurvature,
    data.berryCurvatureComplex_periodic G k u v]

/-- For a rank-one band projector with the derivative supplied by a local differentiated
eigenvector, the gauge-invariant projector curvature agrees exactly with the existing pointwise
Berry-curvature API.

The hypotheses are local identities for `P` and `∂P`; no global eigenvector gauge is assumed. -/
theorem berryCurvature_eq_pointwiseBerryCurvature_of_rankOne
    {ι : Type*} [Fintype ι] {Lstar : Submodule ℤ K}
    (projectorData : PeriodicBlochProjector (H := H) Lstar)
    (spectralData : BerryGeometry.PointwiseEigenbasisData K ι H)
    (k u v : K) (n : ι)
    (hprojector :
      projectorData.projector k =
        InnerProductSpace.rankOne ℂ (spectralData.eigenbasis n) (spectralData.eigenbasis n))
    (hderiv_u :
      projectorData.directionalDerivative k u =
        InnerProductSpace.rankOne ℂ (spectralData.eigenvectorDerivative u n)
            (spectralData.eigenbasis n) +
          InnerProductSpace.rankOne ℂ (spectralData.eigenbasis n)
            (spectralData.eigenvectorDerivative u n))
    (hderiv_v :
      projectorData.directionalDerivative k v =
        InnerProductSpace.rankOne ℂ (spectralData.eigenvectorDerivative v n)
            (spectralData.eigenbasis n) +
          InnerProductSpace.rankOne ℂ (spectralData.eigenbasis n)
            (spectralData.eigenvectorDerivative v n)) :
    projectorData.berryCurvature k u v =
      spectralData.berryCurvature u v n := by
  apply Complex.ofReal_injective
  rw [coe_berryCurvature, berryCurvatureComplex, hprojector, hderiv_u, hderiv_v]
  exact BerryGeometry.rankOneProjectorCurvature_eq
    (spectralData.eigenbasis n)
    (spectralData.eigenvectorDerivative u n)
    (spectralData.eigenvectorDerivative v n)
    (spectralData.eigenbasis.norm_eq_one n)
    (spectralData.differentiatedOrthonormality u n n)
    (spectralData.differentiatedOrthonormality v n n)

end PeriodicBlochProjector

end

end QuantumTheory.Transport.Topology
