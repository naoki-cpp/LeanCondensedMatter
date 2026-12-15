/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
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

/-- A compact momentum cell admits a uniform gap around a common Fermi level.
Unlike the pointwise predicate alone, this gives a shared disk in the resolvent
sets; compare the separation used for spectral projectors in
[Monaco et al., Eq. (3.10)](https://arxiv.org/pdf/1612.09552#page=16). -/
theorem exists_uniform_fermi_gap {Lstar : Submodule ℤ K}
    (data : PeriodicBlochHamiltonian (H := H) Lstar) {fermiLevel : ℝ}
    (hgap : data.IsFermiGapped fermiLevel) {S : Set K} (hS : IsCompact S) :
    ∃ δ > 0, ∀ k ∈ S, Metric.ball (fermiLevel : ℂ) δ ⊆
      resolventSet ℂ (data.hamiltonian k) :=
  spectrum.exists_ball_subset_resolventSet_of_isCompact hS data.smooth.continuous _
    (fun k _ => hgap k)

end PeriodicBlochHamiltonian

/-- A smooth periodic family of orthogonal projectors on the covering momentum space.

Periodicity here is strict, not just covariance under unitary conjugation. Compare Monaco et al.,
arXiv:1612.09552, Assumption 4.3 (p. 20); we require smoothness rather than real analyticity. -/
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
Fermi-gap field excludes the boundary case. The projector is supplied, not constructed by
functional calculus. -/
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

/-- The orthogonal complement in the same Bloch space. -/
def complement {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) : PeriodicBlochProjector (H := H) Lstar where
  projector k := 1 - data.projector k
  isStarProjection k := (data.isStarProjection k).one_sub
  periodic G k := by rw [data.periodic G k]
  smooth := contDiff_const.sub data.smooth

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
  have hstar : (fun q => star (data.projector q)) = data.projector :=
    funext fun q => (data.isStarProjection q).isSelfAdjoint
  have h := fderiv_star (𝕜 := ℝ) (f := data.projector) (x := k)
  rw [hstar] at h
  exact DFunLike.congr_fun h.symm direction

/-- The Fréchet derivative of a reciprocal-lattice-periodic smooth projector family is periodic. -/
theorem fderiv_projector_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (G : Lstar) (k : K) :
    fderiv ℝ data.projector (G +ᵥ k) = fderiv ℝ data.projector k := by
  change fderiv ℝ data.projector ((G : K) + k) = _
  rw [← fderiv_comp_add_left]
  exact congrArg (fun f : K → H →L[ℂ] H => fderiv ℝ f k) (funext (data.periodic G))

variable [FiniteDimensional ℂ H]

/-- Real-valued gauge-invariant Berry curvature, with the convention
`i Tr(P [∂ᵤP, ∂ᵥP])` of Mitscherling, Avdoshkin and Moore, arXiv:2412.03637, Eq. (19). -/
noncomputable def berryCurvature {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) : ℝ :=
  Complex.selfAdjointEquiv ⟨_, BerryGeometry.projectorCurvatureComplex_isSelfAdjoint _ _ _
    (data.isStarProjection k).isSelfAdjoint
    (data.directionalDerivative_isSelfAdjoint k u)
    (data.directionalDerivative_isSelfAdjoint k v)⟩

/-- Coercing the real curvature back to `ℂ` recovers the pointwise trace formula. -/
theorem coe_berryCurvature {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    (data.berryCurvature k u v : ℂ) =
      BerryGeometry.projectorCurvatureComplex (data.projector k)
        (data.directionalDerivative k u) (data.directionalDerivative k v) := by
  exact Complex.coe_selfAdjointEquiv _

/-- A smooth periodic projector has continuous curvature in any fixed pair of
directions, without a choice of Bloch frame. -/
theorem continuous_berryCurvature {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (u v : K) :
    Continuous fun k => data.berryCurvature k u v := by
  have hd (w : K) : Continuous fun k => data.directionalDerivative k w :=
    (data.smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  apply Complex.isometry_ofReal.isEmbedding.continuous_iff.mpr
  simp only [Function.comp_def, coe_berryCurvature, BerryGeometry.projectorCurvatureComplex]
  exact continuous_const.mul (ContinuousLinearMap.finiteDimensionalOperatorTrace.continuous.comp
    (data.smooth.continuous.mul (((hd u).mul (hd v)).sub ((hd v).mul (hd u)))))

/-- Real projector Berry curvature is antisymmetric in its momentum directions. -/
theorem berryCurvature_swap {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    data.berryCurvature k v u = -data.berryCurvature k u v := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, coe_berryCurvature, coe_berryCurvature]
  exact BerryGeometry.projectorCurvatureComplex_swap _ _ _

/-- The traced Berry curvature of the complementary subspace is the negative
of the occupied curvature, pointwise and without a global frame. This does
not assert that either curvature vanishes or that its integral is quantized. -/
theorem berryCurvature_complement {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k u v : K) :
    data.complement.berryCurvature k u v = -data.berryCurvature k u v := by
  have h (w : K) :
      data.complement.directionalDerivative k w = -data.directionalDerivative k w := by
    simp only [directionalDerivative, complement, fderiv_const_sub, neg_apply]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_neg, coe_berryCurvature, coe_berryCurvature, h u, h v]
  exact BerryGeometry.projectorCurvatureComplex_one_sub _ _ _

/-- Real projector Berry curvature is reciprocal-lattice periodic in momentum. -/
theorem berryCurvature_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar)
    (G : Lstar) (k u v : K) :
    data.berryCurvature (G +ᵥ k) u v = data.berryCurvature k u v := by
  apply Complex.ofReal_injective
  simp only [coe_berryCurvature, directionalDerivative, data.periodic G k,
    data.fderiv_projector_periodic G k]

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
  rw [coe_berryCurvature, hprojector, hderiv_u, hderiv_v]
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
