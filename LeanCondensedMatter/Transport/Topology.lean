/-
Copyright (c) 2026 Naoki Yano. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naoki Yano
-/
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis
import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.OperatorAlgebra.Polar
import LeanCondensedMatter.Math.OperatorTheory.Spectral.FunctionalCalculus
import LeanCondensedMatter.Math.OperatorTheory.Spectral.Resolvent
import LeanCondensedMatter.QuantumTheory.PlanckConstant
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Periodic Bloch data

This module provides the global covering-space data used by clean topological transport.

The momentum dependence lives on a real normed vector space and is periodic under a reciprocal
lattice. Hamiltonians are smooth self-adjoint bounded operators. Projector families are smooth
star projections, so self-adjointness and idempotence reuse Mathlib's `IsStarProjection` rather
than being duplicated as project-local fields.

The smooth occupied projector is supplied as data. Its eigenvector characterization identifies
it pointwise with the sharp Fermi multiplier of the bounded Hamiltonian in the spectral gap.
-/

open scoped ContDiff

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
  smooth : ContDiff ℝ ∞ hamiltonian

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
  smooth : ContDiff ℝ ∞ projector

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

/-- The supplied smooth occupied projector agrees pointwise with the continuous functional
calculus of the sharp Fermi step. This identifies the projector, not a choice of band
eigenvectors or a proof that a general momentum-dependent cutoff is smooth. -/
theorem GappedBlochSystem.occupiedProjector_eq_cfc {Lstar : Submodule ℤ K}
    [FiniteDimensional ℂ H] (S : GappedBlochSystem (H := H) Lstar) (k : K) :
    S.occupiedProjector.projector k =
      cfc (fun E : ℝ => if E < S.fermiLevel then (1 : ℝ) else 0)
        (S.blochHamiltonian.hamiltonian k) := by
  let T := S.blochHamiltonian.hamiltonian k
  have hT : IsSelfAdjoint T := S.blochHamiltonian.selfAdjoint k
  have hg : S.fermiLevel ∉ spectrum ℝ T := fun h => S.fermiGap k (spectrum.algebraMap_mem ℂ h)
  apply ContinuousLinearMap.coe_injective
  apply (hT.isSymmetric.eigenvectorBasis rfl).toBasis.ext
  intro i
  let E := hT.isSymmetric.eigenvalues rfl i
  let x := hT.isSymmetric.eigenvectorBasis rfl i
  have hx : T x = (E : ℂ) • x := hT.isSymmetric.apply_eigenvectorBasis rfl i
  change S.occupiedProjector.projector k x = cfc _ T x
  rw [S.occupiedProjector_apply_eigenvector k E x hx,
    cfc_apply_eigenvector_of_continuousOn hT hx (ContinuousLinearMap.continuousOn_belowGap hg)]
  by_cases h : E < S.fermiLevel <;> simp [h]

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
  have _hd : DifferentiableAt ℝ data.projector k := data.smooth.differentiable (by simp) k
  (fderiv ℝ data.projector k) direction

/-- Directional derivatives of a smooth orthogonal-projector family remain
self-adjoint. This follows by differentiating the pointwise identity `P⋆ = P` over the real
momentum space. -/
theorem directionalDerivative_isSelfAdjoint {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (k direction : K) :
    IsSelfAdjoint (data.directionalDerivative k direction) := by
  have hstar : (fun q => star (data.projector q)) = data.projector :=
    funext fun q => (data.isStarProjection q).isSelfAdjoint
  have hd := data.smooth.differentiable (by simp) k
  have _hs : DifferentiableAt ℝ (fun q => star (data.projector q)) k := hstar.symm ▸ hd
  have h := fderiv_star (𝕜 := ℝ) (f := data.projector) (x := k)
  rw [hstar] at h
  exact DFunLike.congr_fun h.symm direction

/-- The Fréchet derivative of a reciprocal-lattice-periodic smooth projector family is periodic. -/
theorem fderiv_projector_periodic {Lstar : Submodule ℤ K}
    (data : PeriodicBlochProjector (H := H) Lstar) (G : Lstar) (k : K) :
    fderiv ℝ data.projector (G +ᵥ k) = fderiv ℝ data.projector k := by
  have _hd := data.smooth.differentiable (by simp) (G +ᵥ k)
  have hk := data.smooth.differentiable (by simp) k
  have _ht : DifferentiableAt ℝ (fun q => data.projector ((G : K) + q)) k := by
    rw [show (fun q => data.projector ((G : K) + q)) = data.projector from funext (data.periodic G)]
    exact hk
  change fderiv ℝ data.projector ((G : K) + k) = _
  rw [← fderiv_comp_add_left]
  exact congrArg (fun f : K → H →L[ℂ] H => fderiv ℝ f k) (funext (data.periodic G))

section OrthogonalSum

variable {Lstar : Submodule ℤ K} (P Q : PeriodicBlochProjector (H := H) Lstar)

/-- Combine two smoothly varying orthogonal groups of bands in one ambient space. -/
def orthogonalSum (hPQ : ∀ k, P.projector k * Q.projector k = 0) :
    PeriodicBlochProjector (H := H) Lstar where
  projector k := P.projector k + Q.projector k
  isStarProjection k := (P.isStarProjection k).add (Q.isStarProjection k) (hPQ k)
  periodic G k := by rw [P.periodic G k, Q.periodic G k]
  smooth := P.smooth.add Q.smooth

private theorem mul_directionalDerivative_of_orthogonal
    (hPQ : ∀ k, P.projector k * Q.projector k = 0) (k u : K) :
    P.projector k * Q.directionalDerivative k u = -(P.directionalDerivative k u * Q.projector k) := by
  have hp := P.smooth.differentiable (by simp) k
  have hq := Q.smooth.differentiable (by simp) k
  have _hzero : DifferentiableAt ℝ (fun _ : K => (0 : H →L[ℂ] H)) k := differentiableAt_const _
  have _hpq := hp.mul hq
  have h := fderiv_fun_mul' hp hq
  rw [funext hPQ, fderiv_const_apply] at h
  exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun h.symm u)

variable [FiniteDimensional ℂ H]

omit [CompleteSpace H] in
open ContinuousLinearMap in
-- With A, B the derivatives of P and C, D those of Q, the inter-group
-- term survives in the ordered tensor. Only its antisymmetrization cancels.
private theorem trace_orthogonal_block (p q A B C D : H →L[ℂ] H)
    (hp : p * p = p) (hq : q * q = q) (hC : p * C = -(A * q)) (hD : D * p = -(q * B)) :
    finiteDimensionalOperatorTrace (p * ((A + C) * (B + D))) =
      finiteDimensionalOperatorTrace (p * (A * B)) - finiteDimensionalOperatorTrace (q * (B * A)) ∧
    finiteDimensionalOperatorTrace (p * ((A + C) * (B + D))) =
      finiteDimensionalOperatorTrace (p * (A * B)) - finiteDimensionalOperatorTrace (p * (C * D)) := by
  have h₁ : finiteDimensionalOperatorTrace (p * (A * D)) =
      -finiteDimensionalOperatorTrace (q * (B * A)) := by
    rw [← mul_assoc, finiteDimensionalOperatorTrace_mul_comm _ D, ← mul_assoc,
      hD, neg_mul, map_neg, mul_assoc]
  have h₂ : finiteDimensionalOperatorTrace (p * (C * B)) =
      -finiteDimensionalOperatorTrace (q * (B * A)) := by
    rw [← mul_assoc, hC, neg_mul, map_neg, mul_assoc,
      finiteDimensionalOperatorTrace_mul_comm A _, mul_assoc]
  have h₃ : finiteDimensionalOperatorTrace (p * (C * D)) =
      finiteDimensionalOperatorTrace (q * (B * A)) := by
    calc
      _ = finiteDimensionalOperatorTrace ((p * C) * (D * p)) := by
        rw [← mul_assoc (p * C) D p, finiteDimensionalOperatorTrace_mul_comm _ p,
          ← mul_assoc p (p * C) D, ← mul_assoc p p C, hp, mul_assoc]
      _ = _ := by
        rw [hC, hD, neg_mul_neg, ← mul_assoc (A * q) q B, mul_assoc A q q,
          hq, mul_assoc, finiteDimensionalOperatorTrace_mul_comm A _, mul_assoc]
  simp only [add_mul, mul_add, map_add, h₁, h₂, h₃]
  constructor <;> abel

end OrthogonalSum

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

/-- Traced Berry curvature adds across smooth orthogonal subspaces even when both
move with momentum. No choice of eigenvectors or internal nondegeneracy is needed.
See [Mera and Mitscherling, text following Eq. (11)](https://doi.org/10.1103/PhysRevB.106.165133)
and the ordered tensor in
[Mitscherling et al., Eqs. (16)–(19)](https://arxiv.org/pdf/2412.03637#page=5). -/
theorem berryCurvature_orthogonalSum {Lstar : Submodule ℤ K}
    (P Q : PeriodicBlochProjector (H := H) Lstar)
    (hPQ : ∀ k, P.projector k * Q.projector k = 0) (k u v : K) :
    (P.orthogonalSum Q hPQ).berryCurvature k u v = P.berryCurvature k u v + Q.berryCurvature k u v := by
  have hQP (x : K) : Q.projector x * P.projector x = 0 := by
    simpa [(P.isStarProjection x).isSelfAdjoint.star_eq, (Q.isStarProjection x).isSelfAdjoint.star_eq]
      using congrArg star (hPQ x)
  have h (w : K) : (P.orthogonalSum Q hPQ).directionalDerivative k w =
      P.directionalDerivative k w + Q.directionalDerivative k w := by
    have hp := P.smooth.differentiable (by simp) k
    have hq := Q.smooth.differentiable (by simp) k
    have _hs := hp.add hq
    exact DFunLike.congr_fun (fderiv_fun_add hp hq) w
  have block (R S : PeriodicBlochProjector (H := H) Lstar)
      (hrs : ∀ x, R.projector x * S.projector x = 0)
      (hsr : ∀ x, S.projector x * R.projector x = 0) (x y : K) :=
    trace_orthogonal_block (R.projector k) (S.projector k)
      (R.directionalDerivative k x) (R.directionalDerivative k y)
      (S.directionalDerivative k x) (S.directionalDerivative k y)
      (R.isStarProjection k).isIdempotentElem (S.isStarProjection k).isIdempotentElem
      (R.mul_directionalDerivative_of_orthogonal S hrs k x)
      (by rw [S.mul_directionalDerivative_of_orthogonal R hsr k y, neg_neg])
  apply Complex.ofReal_injective
  have hproj : (P.orthogonalSum Q hPQ).projector k = P.projector k + Q.projector k := rfl
  simp only [Complex.ofReal_add, coe_berryCurvature, BerryGeometry.projectorCurvatureComplex,
    hproj, h, mul_sub, map_sub, add_mul (P.projector k) (Q.projector k), map_add]
  rw [(block P Q hPQ hQP u v).1, (block P Q hPQ hQP v u).1,
    add_comm (P.directionalDerivative k u) (Q.directionalDerivative k u),
    add_comm (P.directionalDerivative k v) (Q.directionalDerivative k v),
    (block Q P hQP hPQ u v).2, (block Q P hQP hPQ v u).2]
  ring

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

open ContinuousLinearMap in
/-- In a moving frame with right logarithmic derivatives A and B, the
Maurer–Cartan identity gives the curl of the traced connection. The
operators C and D represent the cross derivatives of B and A. -/
theorem berryCurvature_eq_connection_curl {Lstar : Submodule ℤ K}
    (P : PeriodicBlochProjector (H := H) Lstar) (k u v : K) (A B C D : H →L[ℂ] H)
    (hu : P.directionalDerivative k u = A * P.projector k - P.projector k * A)
    (hv : P.directionalDerivative k v = B * P.projector k - P.projector k * B)
    (hMC : C - D = A * B - B * A) :
    -P.berryCurvature k u v =
      (finiteDimensionalOperatorTrace
        (P.directionalDerivative k u * B + P.projector k * C)).im -
      (finiteDimensionalOperatorTrace
        (P.directionalDerivative k v * A + P.projector k * D)).im := by
  let p := P.projector k
  have hp : p * p = p := (P.isStarProjection k).isIdempotentElem
  have block (X Y : H →L[ℂ] H) :
      finiteDimensionalOperatorTrace (p * ((X * p - p * X) * (Y * p - p * Y))) =
        finiteDimensionalOperatorTrace ((p * X) * (p * Y)) -
        finiteDimensionalOperatorTrace (p * (X * Y)) := by
    have hz : p * (X * p - p * X) * p = 0 := by
      rw [mul_sub, ← mul_assoc p p X, hp, ← mul_assoc p X p, sub_mul,
        mul_assoc (p * X) p p, hp, sub_self]
    rw [← mul_assoc, mul_sub, ← mul_assoc _ p Y, hz, zero_mul, sub_zero,
      ← mul_assoc _ Y p, finiteDimensionalOperatorTrace_mul_comm _ p,
      ← mul_assoc p _ Y, ← mul_assoc p p _, hp, mul_sub, sub_mul, map_sub]
    simp only [← mul_assoc, hp]
  have hc : finiteDimensionalOperatorTrace (p * C) -
      finiteDimensionalOperatorTrace (p * D) =
      finiteDimensionalOperatorTrace (p * (A * B)) -
      finiteDimensionalOperatorTrace (p * (B * A)) := by
    rw [← map_sub, ← mul_sub, hMC, mul_sub, map_sub]
  have h := congrArg Complex.re (P.coe_berryCurvature k u v)
  rw [Complex.ofReal_re, BerryGeometry.projectorCurvatureComplex, hu, hv,
    mul_sub, map_sub, block A B, block B A,
    finiteDimensionalOperatorTrace_mul_comm (p * A) (p * B)] at h
  rw [h, hu, hv]
  change _ = (finiteDimensionalOperatorTrace ((A * p - p * A) * B + p * C)).im -
    (finiteDimensionalOperatorTrace ((B * p - p * B) * A + p * D)).im
  simp only [sub_mul, map_add, map_sub, mul_assoc,
    finiteDimensionalOperatorTrace_mul_comm A (p * B),
    finiteDimensionalOperatorTrace_mul_comm B (p * A),
    Complex.add_im, Complex.sub_im, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul]
  have hc' := congrArg Complex.im hc
  simp only [Complex.sub_im] at hc'
  linear_combination -hc'

open ContinuousLinearMap in
/-- The imaginary trace of the projected frame derivative is a potential
for the signed curvature wherever the moving-frame equations hold. -/
theorem berryCurvature_eq_fderiv_trace {Lstar : Submodule ℤ K}
    (P : PeriodicBlochProjector (H := H) Lstar) (k u v : K)
    (A B : K → H →L[ℂ] H) (hA : DifferentiableAt ℝ A k) (hB : DifferentiableAt ℝ B k)
    (hu : P.directionalDerivative k u = A k * P.projector k - P.projector k * A k)
    (hv : P.directionalDerivative k v = B k * P.projector k - P.projector k * B k)
    (hMC : fderiv ℝ B k u - fderiv ℝ A k v = A k * B k - B k * A k) :
    -P.berryCurvature k u v =
      fderiv ℝ (fun x => (finiteDimensionalOperatorTrace (P.projector x * B x)).im) k u -
      fderiv ℝ (fun x => (finiteDimensionalOperatorTrace (P.projector x * A x)).im) k v := by
  have hp := P.smooth.differentiable (by simp) k
  let T := Complex.imCLM.comp
    ((finiteDimensionalOperatorTrace (H := H)).restrictScalars ℝ)
  have htr (F : K → H →L[ℂ] H) (hF : DifferentiableAt ℝ F k) (w : K) :
      fderiv ℝ (fun x => (finiteDimensionalOperatorTrace (P.projector x * F x)).im) k w =
        (finiteDimensionalOperatorTrace
          (P.directionalDerivative k w * F k + P.projector k * fderiv ℝ F k w)).im := by
    have hd := T.hasFDerivAt.comp k (hp.hasFDerivAt.mul' hF.hasFDerivAt)
    rw [add_comm]
    exact DFunLike.congr_fun hd.fderiv w
  rw [htr B hB, htr A hA]
  exact P.berryCurvature_eq_connection_curl k u v _ _ _ _ hu hv hMC

open ContinuousLinearMap in
/-- Trace connection in a smooth frame U with inverse V. The imaginary
part gives the sign used in the normalized Chern integral. -/
def frameTraceConnection {Lstar : Submodule ℤ K}
    (P : PeriodicBlochProjector (H := H) Lstar) (U V : K → H →L[ℂ] H) (hU : ContDiff ℝ ∞ U)
    (v k : K) : ℝ :=
  have _hd : DifferentiableAt ℝ U k := hU.differentiable (by simp) k
  (finiteDimensionalOperatorTrace (P.projector k * (fderiv ℝ U k v * V k))).im

open ContinuousLinearMap in
theorem differentiable_frameTraceConnection {Lstar : Submodule ℤ K}
    (P : PeriodicBlochProjector (H := H) Lstar) (U V : K → H →L[ℂ] H)
    (hU : ContDiff ℝ ∞ U) (hV : Differentiable ℝ V) (v : K) :
    Differentiable ℝ (P.frameTraceConnection U V hU v) := by
  have _hu : Differentiable ℝ U := hU.differentiable (by simp)
  have hd : Differentiable ℝ (fderiv ℝ U) :=
    (hU.fderiv_right (m := 1) (by simp)).differentiable (by simp)
  let T := Complex.imCLM.comp
    ((finiteDimensionalOperatorTrace (H := H)).restrictScalars ℝ)
  exact T.differentiable.comp ((P.smooth.differentiable (by simp)).mul
    ((hd.clm_apply (differentiable_const v)).mul hV))

/-- A smooth frame on the covering space identifies the projector with a
fixed occupied subspace. Its inverse need not be periodic. -/
theorem berryCurvature_eq_frame_curl {Lstar : Submodule ℤ K}
    (P : PeriodicBlochProjector (H := H) Lstar) (k u v : K)
    (U V : K → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hU : ContDiff ℝ ∞ U) (hV : Differentiable ℝ V)
    (hUV : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1)
    (hP : ∀ x, P.projector x * U x = U x * p) :
    have _hu : DifferentiableAt ℝ (P.frameTraceConnection U V hU u) k :=
      P.differentiable_frameTraceConnection U V hU hV u k
    have _hv : DifferentiableAt ℝ (P.frameTraceConnection U V hU v) k :=
      P.differentiable_frameTraceConnection U V hU hV v k
    (-P.berryCurvature k u v) =
      fderiv ℝ (P.frameTraceConnection U V hU v) k u -
      fderiv ℝ (P.frameTraceConnection U V hU u) k v := by
  intro _hu _hv
  let d (w : K) (x : K) :=
    have _hx : DifferentiableAt ℝ U x := hU.differentiable (by simp) x
    fderiv ℝ U x w
  let A (w : K) (x : K) := d w x * V x
  have hu := hU.differentiable (by simp) k
  have hd : DifferentiableAt ℝ (fderiv ℝ U) k :=
    (hU.fderiv_right (m := 1) (by simp)).differentiable (by simp) k
  have hdw (w : K) : DifferentiableAt ℝ (d w) k :=
    hd.clm_apply (differentiableAt_const w)
  have hA (w : K) : DifferentiableAt ℝ (A w) k := (hdw w).mul (hV k)
  have hAU (w x : K) : A w x * U x = d w x := by
    unfold A
    rw [mul_assoc, hVU, mul_one]
  have hcomm (w : K) :
      P.directionalDerivative k w = A w k * P.projector k - P.projector k * A w k := by
    have hp := P.smooth.differentiable (by simp) k
    have _hpU : DifferentiableAt ℝ (fun y => P.projector y * U y) k := hp.mul hu
    have _hUp : DifferentiableAt ℝ (fun y => U y * p) k := hu.mul (differentiableAt_const p)
    have _hc : DifferentiableAt ℝ (fun _ : K => p) k := differentiableAt_const p
    have he := congrArg (fun F : K → H →L[ℂ] H => fderiv ℝ F k w) (funext hP)
    rw [fderiv_fun_mul' hp hu, fderiv_fun_mul' hu (differentiableAt_const p),
      fderiv_const_apply] at he
    change P.projector k * d w k + P.directionalDerivative k w * U k =
      U k * 0 + d w k * p at he
    rw [mul_zero, zero_add, ← hAU w k, mul_assoc _ (U k) p, ← hP,
      ← mul_assoc (P.projector k) (A w k) (U k),
      ← mul_assoc (A w k) (P.projector k) (U k)] at he
    have ht := congrArg (fun X => X * V k) he
    rw [add_mul, mul_assoc _ (U k), mul_assoc _ (U k), mul_assoc _ (U k),
      hUV, mul_one, mul_one, mul_one] at ht
    exact eq_sub_of_add_eq' ht
  unfold frameTraceConnection
  apply P.berryCurvature_eq_fderiv_trace k u v (A u) (A v) (hA u) (hA v) (hcomm u) (hcomm v)
  have hcross (w r : K) :
      A w k * d r k + fderiv ℝ (A w) k r * U k = fderiv ℝ (fderiv ℝ U) k r w := by
    have _hAU : DifferentiableAt ℝ (fun y => A w y * U y) k := (hA w).mul hu
    have _hdw := hdw w
    have _hc : DifferentiableAt ℝ (fun _ : K => w) k := differentiableAt_const w
    have he := congrArg (fun F : K → H →L[ℂ] H => fderiv ℝ F k r) (funext (hAU w))
    unfold d at he
    rw [fderiv_fun_mul' (hA w) hu, fderiv_clm_apply hd (differentiableAt_const w),
      fderiv_const_apply] at he
    change A w k * d r k + fderiv ℝ (A w) k r * U k =
      fderiv ℝ U k 0 + fderiv ℝ (fderiv ℝ U) k r w at he
    rwa [map_zero, zero_add] at he
  have he := (hcross v u).trans ((hU.contDiffAt.isSymmSndFDerivAt (by simp) u v).trans
    (hcross u v).symm)
  rw [← hAU u k, ← hAU v k,
    ← mul_assoc (A v k) (A u k) (U k), ← mul_assoc (A u k) (A v k) (U k),
    ← add_mul, ← add_mul] at he
  have ht := congrArg (fun X => X * V k) he
  rw [mul_assoc _ (U k) (V k), mul_assoc _ (U k) (V k), hUV, mul_one, mul_one] at ht
  exact sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm] using ht)

section ChernIntegral

open MeasureTheory Real

variable {Lstar : Submodule ℤ (ℝ × ℝ)}
    (P Q : PeriodicBlochProjector (H := H) Lstar)

/-- Smoothness gives integrability of the curvature on every half-open rectangular cell. -/
theorem integrableOn_berryCurvature_Ico {a b c d : ℝ} :
    IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) (Set.Ico a b ×ˢ Set.Ico c d) :=
  ((P.continuous_berryCurvature (1, 0) (0, 1)).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)

/-- Periodicity transfers integrability between measurable fundamental domains. -/
theorem integrableOn_berryCurvature_of_isAddFundamentalDomain [Countable Lstar]
    {F G : Set (ℝ × ℝ)} (hF : IsAddFundamentalDomain Lstar F volume)
    (hG : IsAddFundamentalDomain Lstar G volume)
    (h : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) F) :
    IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) G := by
  have : VAddInvariantMeasure Lstar (ℝ × ℝ) volume :=
    ⟨fun g s _ => measure_preimage_add ((volume : Measure ℝ).prod (volume : Measure ℝ)) (g : ℝ × ℝ) s⟩
  exact (hF.integrableOn_iff hG (f := fun k => P.berryCurvature k (1, 0) (0, 1))
    (fun g k => P.berryCurvature_periodic g k (1, 0) (0, 1))).mp h

/-- Signed projector integral in ordered Cartesian wave-vector coordinates.
With `Ω = i Tr(P [∂ₓP, ∂ᵧP])`, the normalization of
[Monaco et al., Eq. (2.2)](https://arxiv.org/pdf/1612.09552#page=7)
is `−Ω/(2π)`. The curvature must be integrable on the cell.
Quantization is a separate statement. -/
def chernIntegral (F : Set (ℝ × ℝ))
    (_hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) F := by
      first | apply PeriodicBlochProjector.integrableOn_berryCurvature_Ico | assumption) : ℝ :=
  -(∫ k in F, P.berryCurvature k (1, 0) (0, 1)) / (2 * π)

/-- Changing the reciprocal cell does not change the integral. -/
theorem chernIntegral_eq_of_isAddFundamentalDomain [Countable Lstar]
    {F G : Set (ℝ × ℝ)} (hF : IsAddFundamentalDomain Lstar F volume)
    (hG : IsAddFundamentalDomain Lstar G volume)
    (hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) G) :
    P.chernIntegral F (P.integrableOn_berryCurvature_of_isAddFundamentalDomain hG hF hi) =
      P.chernIntegral G hi := by
  unfold chernIntegral
  have : VAddInvariantMeasure Lstar (ℝ × ℝ) volume :=
    ⟨fun g s _ => measure_preimage_add ((volume : Measure ℝ).prod (volume : Measure ℝ)) (g : ℝ × ℝ) s⟩
  rw [hF.setIntegral_eq hG (f := fun k => P.berryCurvature k (1, 0) (0, 1))
    (fun g k => P.berryCurvature_periodic g k (1, 0) (0, 1))]

/-- Two orthogonal band groups contribute additively on any common cell
where their separate curvatures are integrable. -/
theorem chernIntegral_orthogonalSum (hPQ : ∀ k, P.projector k * Q.projector k = 0)
    {F : Set (ℝ × ℝ)} (hP : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) F)
    (hQ : IntegrableOn (fun k => Q.berryCurvature k (1, 0) (0, 1)) F) :
    have hi : IntegrableOn (fun k => (P.orthogonalSum Q hPQ).berryCurvature k (1, 0) (0, 1)) F := by
      simp only [berryCurvature_orthogonalSum]
      exact hP.add hQ
    (P.orthogonalSum Q hPQ).chernIntegral F hi = P.chernIntegral F hP + Q.chernIntegral F hQ := by
  intro hi
  simp only [chernIntegral, berryCurvature_orthogonalSum]
  rw [integral_add hP hQ]
  ring

/-- Reduction of integrality to the boundary formula on a cut cell.
The two determinant transition phases are lifted along the edges parametrized
by the unit interval. Their products agree at the corner. The signed flux
identity is an explicit Stokes hypothesis, still to be derived from a frame
on the cell. No periodic frame or integer lift is assumed. -/
theorem exists_int_chernIntegral_of_edge_phases
    {F : Set (ℝ × ℝ)} (hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) F)
    (α β a b : ℝ → ℝ)
    (hα : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt α (a t) t)
    (hβ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt β (b t) t)
    (ha : IntervalIntegrable a volume 0 1) (hb : IntervalIntegrable b volume 0 1)
    (hcorner : Complex.exp (α 1 * Complex.I) * Complex.exp (β 0 * Complex.I) =
      Complex.exp (α 0 * Complex.I) * Complex.exp (β 1 * Complex.I))
    (hflux : -(∫ k in F, P.berryCurvature k (1, 0) (0, 1)) =
      (∫ t in (0 : ℝ)..1, a t) - (∫ t in (0 : ℝ)..1, b t)) :
    ∃ n : ℤ, P.chernIntegral F hi = (n : ℝ) := by
  rw [← Complex.exp_add, ← Complex.exp_add] at hcorner
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hcorner
  have hphase : α 1 + β 0 = α 0 + β 1 + (n : ℝ) * (2 * π) := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hn
  refine ⟨n, ?_⟩
  unfold chernIntegral
  rw [hflux, intervalIntegral.integral_eq_sub_of_hasDerivAt hα ha,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hβ hb,
    div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) Real.pi_ne_zero)]
  linear_combination hphase

private theorem edge_transport (a : ℝ → ℝ) (ha : Continuous a) (z : ℝ → ℂ)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt z (a t * Complex.I * z t) t) :
    z 1 = Complex.exp ((∫ t in (0 : ℝ)..1, a t) * Complex.I) * z 0 := by
  let A (u : ℝ) := ∫ t in (0 : ℝ)..u, a t
  let w (u : ℝ) := Complex.exp (-(A u * Complex.I)) * z u
  have hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w 0 t := by
    intro t ht
    have hA : HasDerivAt A (a t) t := (ha.integral_hasStrictDerivAt 0 t).hasDerivAt
    have h := ((hA.ofReal_comp.mul_const Complex.I).neg.cexp).mul (hz t ht)
    convert h using 1
    ring
  have he := constant_of_has_deriv_right_zero
    (show ContinuousOn w (Set.Icc 0 1) from fun t ht => (hw t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hw t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt)
    1 (Set.right_mem_Icc.mpr zero_le_one)
  unfold w at he
  have h := congrArg (fun c => Complex.exp (A 1 * Complex.I) * c) he
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul] at h
  simpa [A] using h

/-- Green's theorem on the cut unit square supplies the flux identity for
the edge-phase criterion. Write the signed connection as `-g dx + f dy`.
Its curl is the negative projector curvature in our Chern convention.
Only the connection coefficients extend continuously across the boundary
of the square in the plane. They need not be periodic. -/
theorem exists_int_chernIntegral_of_unit_square_connection
    (hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1))
      (Set.Icc (0, 0) (1, 1)))
    (f g : ℝ × ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (df dg : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (hdf : ∀ k ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, HasFDerivAt f (df k) k)
    (hdg : ∀ k ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, HasFDerivAt g (dg k) k)
    (hcurl : ∀ k ∈ Set.Icc (0, 0) (1, 1),
      -P.berryCurvature k (1, 0) (0, 1) = df k (1, 0) + dg k (0, 1))
    (z w : ℝ → ℂ) (hz0 : z 0 ≠ 0) (hw0 : w 0 ≠ 0)
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt z ((f (1, t) - f (0, t) : ℝ) * Complex.I * z t) t)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt w ((g (t, 0) - g (t, 1) : ℝ) * Complex.I * w t) t)
    (hcorner : z 1 * w 0 = z 0 * w 1) :
    ∃ n : ℤ, P.chernIntegral (Set.Icc (0, 0) (1, 1)) hi = (n : ℝ) := by
  have hfEdge (x : ℝ) : IntervalIntegrable (fun t => f (x, t)) volume 0 1 :=
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  have hgEdge (y : ℝ) : IntervalIntegrable (fun t => g (t, y)) volume 0 1 :=
    (hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1
  let a (t : ℝ) := f (1, t) - f (0, t)
  let b (t : ℝ) := g (t, 0) - g (t, 1)
  have ha : Continuous a := (hf.comp (continuous_const.prodMk continuous_id)).sub
    (hf.comp (continuous_const.prodMk continuous_id))
  have hb : Continuous b := (hg.comp (continuous_id.prodMk continuous_const)).sub
    (hg.comp (continuous_id.prodMk continuous_const))
  rw [edge_transport a ha z hz, edge_transport b hb w hw] at hcorner
  refine P.exists_int_chernIntegral_of_edge_phases hi
    (fun u => ∫ t in (0 : ℝ)..u, a t) (fun u => ∫ t in (0 : ℝ)..u, b t)
    a b (fun t _ => (ha.integral_hasStrictDerivAt 0 t).hasDerivAt)
    (fun t _ => (hb.integral_hasStrictDerivAt 0 t).hasDerivAt)
    (ha.intervalIntegrable 0 1) (hb.intervalIntegrable 0 1) ?_ ?_
  · simp only [intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, one_mul]
    apply mul_right_cancel₀ (mul_ne_zero hz0 hw0)
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hcorner
  unfold a b
  have heq : Set.EqOn (fun k => -P.berryCurvature k (1, 0) (0, 1))
      (fun k => df k (1, 0) + dg k (0, 1)) (Set.Icc (0, 0) (1, 1)) :=
    fun {k} hk => hcurl k hk
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g df dg
    (0, 0) (1, 1) ⟨zero_le_one, zero_le_one⟩ hf.continuousOn hg.continuousOn
    hdf hdg (hi.neg.congr_fun heq measurableSet_Icc)
  rw [← integral_neg, setIntegral_congr_fun measurableSet_Icc heq, hdiv,
    intervalIntegral.integral_sub (hfEdge 1) (hfEdge 0),
    intervalIntegral.integral_sub (hgEdge 0) (hgEdge 1)]
  abel

/-- Determinant of the occupied change of frame extended by the identity
on the complementary subspace of the reference projector. -/
def occupiedTransitionDet (U V : ℝ × ℝ → H →L[ℂ] H) (p : H →L[ℂ] H)
    (x y : ℝ × ℝ) : ℂ :=
  LinearMap.det ((V x * U y * p + (1 - p) : H →L[ℂ] H) : H →ₗ[ℂ] H)

omit [FiniteDimensional ℂ H] in
private theorem transition_mul
    (U V : ℝ × ℝ → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hUV : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1)
    (hP : ∀ x, P.projector x * U x = U x * p)
    (x y z : ℝ × ℝ) (hyz : P.projector y = P.projector z) :
    (V x * U y * p + (1 - p)) * (V y * U z * p + (1 - p)) =
      V x * U z * p + (1 - p) := by
  have hp : p * p = p := by
    have hpp : P.projector y * P.projector y = P.projector y :=
      (P.isStarProjection y).isIdempotentElem
    calc
      _ = V y * (U y * p * p) := by rw [← mul_assoc, ← mul_assoc, hVU, one_mul]
      _ = p := by
        rw [← hP, mul_assoc (P.projector y), ← hP, ← mul_assoc (P.projector y),
          hpp, hP, ← mul_assoc, hVU, one_mul]
  have hc : p * (V y * U z) = V y * U z * p := by
    have hv : p * V y = V y * P.projector y := by
      calc
        _ = V y * (U y * p) * V y := by rw [← mul_assoc, hVU, one_mul]
        _ = _ := by rw [← hP, ← mul_assoc, mul_assoc _ (U y), hUV, mul_one]
    rw [← mul_assoc, hv, mul_assoc, hyz, hP, mul_assoc]
  have hmul : (V x * U y * p + (1 - p)) * (V y * U z * p + (1 - p)) =
      V x * U z * p + (1 - p) := by
    have hh : V x * U y * p * (V y * U z * p) = V x * U z * p := by
      rw [← mul_assoc _ (V y * U z) p, mul_assoc _ p (V y * U z), hc,
        ← mul_assoc _ (V y * U z) p, mul_assoc _ p p, hp, ← mul_assoc _ (V y) (U z),
        mul_assoc (V x) (U y), hUV, mul_one]
    rw [add_mul, mul_add, mul_add, hh, mul_sub, mul_one, mul_assoc _ p p, hp,
      sub_self, add_zero, sub_mul, one_mul, ← mul_assoc p (V y * U z), hc,
      mul_assoc _ p p, hp, sub_self, zero_add, sub_mul, one_mul, mul_sub, mul_one,
      hp, sub_self, sub_zero]
  exact hmul

omit [FiniteDimensional ℂ H] in
theorem occupiedTransitionDet_mul
    (U V : ℝ × ℝ → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hUV : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1)
    (hP : ∀ x, P.projector x * U x = U x * p)
    (x y z : ℝ × ℝ) (hyz : P.projector y = P.projector z) :
    occupiedTransitionDet U V p x y * occupiedTransitionDet U V p y z =
      occupiedTransitionDet U V p x z := by
  have hmul := P.transition_mul U V p hUV hVU hP x y z hyz
  unfold occupiedTransitionDet
  rw [← map_mul, ← hmul]
  rfl

open ContinuousLinearMap in
private theorem trace_frame_derivative
    (U V : ℝ × ℝ → H →L[ℂ] H) (hU : ContDiff ℝ ∞ U) (hV : Differentiable ℝ V)
    (hUV : ∀ x, U x * V x = 1) (hstar : ∀ x, star (U x) = V x)
    (x v : ℝ × ℝ) :
    have _hd : DifferentiableAt ℝ U x := hU.differentiable (by simp) x
    finiteDimensionalOperatorTrace (P.projector x * (fderiv ℝ U x v * V x)) =
      P.frameTraceConnection U V hU v x * Complex.I := by
  intro hd
  have _hv := hV x
  have _hp : DifferentiableAt ℝ (fun q => U q * V q) x := hd.mul (hV x)
  have _hc : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (1 : H →L[ℂ] H)) x :=
    differentiableAt_const _
  have _hs : DifferentiableAt ℝ (fun q => star (U q)) x := hd.star
  have h := fderiv_fun_mul' hd (hV x)
  rw [funext hUV, fderiv_const_apply] at h
  have ht := DFunLike.congr_fun h.symm v
  change U x * fderiv ℝ V x v + fderiv ℝ U x v * V x = 0 at ht
  have hs := fderiv_star (𝕜 := ℝ) (f := U) (x := x)
  rw [funext hstar] at hs
  have hv : star (fderiv ℝ U x v) = fderiv ℝ V x v := DFunLike.congr_fun hs.symm v
  have ha : star (fderiv ℝ U x v * V x) = -(fderiv ℝ U x v * V x) := by
    have hvx : star (V x) = U x := by rw [← hstar, star_star]
    rw [star_mul, hvx, hv]
    exact eq_neg_of_add_eq_zero_left ht
  let z := finiteDimensionalOperatorTrace (P.projector x * (fderiv ℝ U x v * V x))
  have hz : star z = -z := by
    unfold z
    rw [← finiteDimensionalOperatorTrace_star, star_mul, ha,
      (P.isStarProjection x).isSelfAdjoint.star_eq, neg_mul, map_neg,
      finiteDimensionalOperatorTrace_mul_comm]
  change z = (z.im : ℂ) * Complex.I
  have hr : z.re = -z.re := by simpa using congrArg Complex.re hz
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]
    linear_combination hr / 2
  · simp

open ContinuousLinearMap in
private theorem hasDerivAt_occupiedTransitionDet
    (U V : ℝ × ℝ → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hU : ContDiff ℝ ∞ U) (hV : Differentiable ℝ V)
    (hUV : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1)
    (hstar : ∀ x, star (U x) = V x)
    (hP : ∀ x, P.projector x * U x = U x * p)
    {x y : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hx : HasDerivAt x v t) (hy : HasDerivAt y v t)
    (he : P.projector (x t) = P.projector (y t)) :
    HasDerivAt (fun s => occupiedTransitionDet U V p (x s) (y s))
      ((P.frameTraceConnection U V hU v (y t) - P.frameTraceConnection U V hU v (x t) : ℝ) *
        Complex.I * occupiedTransitionDet U V p (x t) (y t)) t := by
  have hu := hU.differentiable (by simp)
  have hi (a b : ℝ × ℝ) (hab : P.projector a = P.projector b) :
      (V a * U b * p + (1 - p)) * (V b * U a * p + (1 - p)) = 1 := by
    rw [P.transition_mul U V p hUV hVU hP a b a hab.symm, hVU, one_mul,
      add_comm p, sub_add_cancel]
  have hd := ((((hV (x t)).hasFDerivAt.comp_hasDerivAt t hx).mul
    ((hu (y t)).hasFDerivAt.comp_hasDerivAt t hy)).mul_const p).add_const (1 - p)
  have hdet := ContinuousLinearMap.hasDerivAt_det hd _ (hi _ _ he) (hi _ _ he.symm)
  let X := x t
  let Y := y t
  have _hx := hu X
  have _hy := hu Y
  have _hv := hV X
  have _hp : DifferentiableAt ℝ (fun q => V q * U q) X := (hV X).mul (hu X)
  have _hc : DifferentiableAt ℝ (fun _ : ℝ × ℝ => (1 : H →L[ℂ] H)) X :=
    differentiableAt_const _
  let A := fderiv ℝ V X v
  let B := fderiv ℝ U Y v
  have hv (a : ℝ × ℝ) : p * V a = V a * P.projector a := by
    calc
      _ = V a * (U a * p) * V a := by rw [← mul_assoc, hVU, one_mul]
      _ = _ := by rw [← hP, ← mul_assoc, mul_assoc _ (U a), hUV, mul_one]
  have hp : p * p = p := by
    rw [← one_mul (p * p), ← hVU X, mul_assoc, ← mul_assoc (U X), ← hP,
      mul_assoc (P.projector X), ← hP, ← mul_assoc (P.projector X),
      show P.projector X * P.projector X = P.projector X from
        (P.isStarProjection X).isIdempotentElem, hP, ← mul_assoc, hVU, one_mul]
  have hred : p * (V Y * U X * p + (1 - p)) = V Y * U X * p := by
    rw [mul_add, mul_sub, mul_one, hp, sub_self, add_zero,
      ← mul_assoc p (V Y * U X), ← mul_assoc p (V Y), hv, mul_assoc (V Y) (P.projector Y) (U X),
      ← he, hP, ← mul_assoc (V Y) (U X) p, mul_assoc _ p p, hp]
  have hdx := fderiv_fun_mul' (hV X) (hu X)
  rw [funext hVU, fderiv_const_apply] at hdx
  have hdx' := DFunLike.congr_fun hdx.symm v
  change V X * fderiv ℝ U X v + A * U X = 0 at hdx'
  have hneg : A * U X = -(V X * fderiv ℝ U X v) := eq_neg_of_add_eq_zero_right hdx'
  have h1 : finiteDimensionalOperatorTrace (A * U Y * (V Y * U X * p)) =
      -finiteDimensionalOperatorTrace (P.projector X * (fderiv ℝ U X v * V X)) := by
    rw [← mul_assoc _ (V Y * U X) p, ← mul_assoc _ (V Y) (U X),
      mul_assoc A (U Y) (V Y), hUV, mul_one, hneg, neg_mul, map_neg,
      mul_assoc (V X), finiteDimensionalOperatorTrace_mul_comm (V X), mul_assoc,
      hv, ← mul_assoc, finiteDimensionalOperatorTrace_mul_comm _ (P.projector X)]
  have h2 : finiteDimensionalOperatorTrace (V X * B * (V Y * U X * p)) =
      finiteDimensionalOperatorTrace (P.projector Y * (B * V Y)) := by
    rw [mul_assoc (V X), finiteDimensionalOperatorTrace_mul_comm (V X),
      mul_assoc, mul_assoc (V Y * U X), hv,
      ← mul_assoc _ (V X) (P.projector X), mul_assoc (V Y) (U X), hUV, mul_one,
      he, ← mul_assoc, finiteDimensionalOperatorTrace_mul_comm _ (P.projector Y)]
  have htr : finiteDimensionalOperatorTrace
      ((A * U Y + V X * B) * p * (V Y * U X * p + (1 - p))) =
      (P.frameTraceConnection U V hU v Y - P.frameTraceConnection U V hU v X : ℝ) *
        Complex.I := by
    rw [mul_assoc _ p, hred, add_mul, map_add, h1, h2, add_comm, ← sub_eq_add_neg,
      P.trace_frame_derivative U V hU hV hUV hstar X v,
      P.trace_frame_derivative U V hU hV hUV hstar Y v, ← sub_mul, Complex.ofReal_sub]
  rw [← htr]
  exact hdet

open ContinuousLinearMap in
/-- Integrality from a smooth unitary frame on the cover. -/
theorem exists_int_chernIntegral_of_frame
    (U V : ℝ × ℝ → H →L[ℂ] H) (p : H →L[ℂ] H)
    (hU : ContDiff ℝ ∞ U) (hV : Differentiable ℝ V)
    (hUV : ∀ x, U x * V x = 1) (hVU : ∀ x, V x * U x = 1)
    (hstar : ∀ x, star (U x) = V x)
    (hP : ∀ x, P.projector x * U x = U x * p)
    (hx : (1, 0) ∈ Lstar) (hy : (0, 1) ∈ Lstar) :
    let hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1))
        (Set.Icc (0, 0) (1, 1)) :=
      (P.continuous_berryCurvature _ _).continuousOn.integrableOn_compact isCompact_Icc
    ∃ n : ℤ, P.chernIntegral (Set.Icc (0, 0) (1, 1)) hi = (n : ℝ) := by
  intro hi
  let z := fun t => occupiedTransitionDet U V p (0, t) (1, t)
  let w := fun t => occupiedTransitionDet U V p (t, 0) (t, 1)
  have hX (t : ℝ) : P.projector (1, t) = P.projector (0, t) := by
    have h := P.periodic ⟨(1, 0), hx⟩ (0, t)
    change P.projector (1 + 0, 0 + t) = _ at h
    simpa using h
  have hY (t : ℝ) : P.projector (t, 1) = P.projector (t, 0) := by
    have h := P.periodic ⟨(0, 1), hy⟩ (t, 0)
    change P.projector (0 + t, 1 + 0) = _ at h
    simpa using h
  have hz (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt z
      ((P.frameTraceConnection U V hU (0, 1) (1, t) - P.frameTraceConnection U V hU (0, 1) (0, t) : ℝ) *
        Complex.I * z t) t :=
    P.hasDerivAt_occupiedTransitionDet U V p hU hV hUV hVU hstar hP
      ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t))
      ((hasDerivAt_const t (1 : ℝ)).prodMk (hasDerivAt_id' t)) (hX t).symm
  have hw (t : ℝ) (_ht : t ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt w
      ((P.frameTraceConnection U V hU (1, 0) (t, 1) - P.frameTraceConnection U V hU (1, 0) (t, 0) : ℝ) *
        Complex.I * w t) t :=
    P.hasDerivAt_occupiedTransitionDet U V p hU hV hUV hVU hstar hP
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (0 : ℝ)))
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (1 : ℝ))) (hY t).symm
  have hmul := P.occupiedTransitionDet_mul U V p hUV hVU hP
  have hn (y : ℝ × ℝ) (he : P.projector y = P.projector (0, 0)) :
      occupiedTransitionDet U V p (0, 0) y ≠ 0 := by
    have h := hmul (0, 0) y (0, 0) he
    have h1 : occupiedTransitionDet U V p (0, 0) (0, 0) = 1 := by
      unfold occupiedTransitionDet
      rw [hVU, one_mul, add_comm p, sub_add_cancel]
      change LinearMap.det (1 : H →ₗ[ℂ] H) = 1
      exact map_one _
    rw [h1] at h
    intro hzero
    rw [hzero, zero_mul] at h
    exact zero_ne_one h
  have hz0 : z 0 ≠ 0 := hn (1, 0) (hX 0)
  have hw0 : w 0 ≠ 0 := hn (0, 1) (hY 0)
  have hcorner : z 1 * w 0 = z 0 * w 1 := by
    rw [mul_comm]
    exact (hmul (0, 0) (0, 1) (1, 1) (hX 1).symm).trans
      (hmul (0, 0) (1, 0) (1, 1) (hY 1).symm).symm
  have hA := P.differentiable_frameTraceConnection U V hU hV
  refine P.exists_int_chernIntegral_of_unit_square_connection hi
    (P.frameTraceConnection U V hU (0, 1)) (fun k => -P.frameTraceConnection U V hU (1, 0) k)
    (hA _).continuous (hA _).continuous.neg
    (fderiv ℝ (P.frameTraceConnection U V hU (0, 1)))
    (fun k => -fderiv ℝ (P.frameTraceConnection U V hU (1, 0)) k)
    (fun k _ => (hA _ k).hasFDerivAt) (fun k _ => (hA _ k).hasFDerivAt.neg)
    ?_ z w hz0 hw0 hz ?_ hcorner
  · intro k _
    change _ = _ + -fderiv ℝ (P.frameTraceConnection U V hU (1, 0)) k (0, 1)
    rw [← sub_eq_add_neg]
    exact P.berryCurvature_eq_frame_curl k (1, 0) (0, 1) U V p hU hV hUV hVU hP
  · intro t ht
    rw [neg_sub_neg]
    exact hw t ht

/-- A smooth periodic orthogonal projector has integral signed Berry
flux on a Cartesian unit cell. No frame or phase data are inputs. -/
theorem exists_int_chernIntegral_unitSquare
    (hx : (1, 0) ∈ Lstar) (hy : (0, 1) ∈ Lstar) :
    let hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1))
        (Set.Icc (0, 0) (1, 1)) :=
      (P.continuous_berryCurvature _ _).continuousOn.integrableOn_compact isCompact_Icc
    ∃ n : ℤ, P.chernIntegral (Set.Icc (0, 0) (1, 1)) hi = (n : ℝ) := by
  let r (x : ℝ × ℝ) := x.1 ^ 2 + x.2 ^ 2
  have hr : ContDiff ℝ ∞ r := by unfold r; fun_prop
  have hn (x : ℝ × ℝ) : 0 ≤ r x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hk (a : ℝ) : IsCompact {x | r x ≤ a} := by
    apply (isCompact_Icc (a := (-a-1, -a-1)) (b := (a+1, a+1))).of_isClosed_subset
      (isClosed_le hr.continuous continuous_const)
    intro x h
    change x.1 ^ 2 + x.2 ^ 2 ≤ a at h
    change (-a-1 ≤ x.1 ∧ -a-1 ≤ x.2) ∧ x.1 ≤ a+1 ∧ x.2 ≤ a+1
    exact ⟨⟨by nlinarith [sq_nonneg (x.1+1), sq_nonneg x.2, sq_nonneg x.1],
      by nlinarith [sq_nonneg (x.2+1), sq_nonneg x.1, sq_nonneg x.2]⟩,
      ⟨by nlinarith [sq_nonneg (x.1-1), sq_nonneg x.2, sq_nonneg x.1],
      by nlinarith [sq_nonneg (x.2-1), sq_nonneg x.1, sq_nonneg x.2]⟩⟩
  obtain ⟨U, hU, hu⟩ := exists_unitary_frame_of_exhaustion P.projector
    P.smooth P.isStarProjection r hr hn hk
  exact P.exists_int_chernIntegral_of_frame U (fun x => star (U x)) (P.projector 0)
    hU (hU.differentiable (by simp)).star (fun x => (hu x).2.1)
    (fun x => (hu x).1) (fun _ => rfl) (fun x => (hu x).2.2) hx hy

/-- The two coordinate derivatives transform the commutator by the
signed determinant, including for a reversed orientation. -/
theorem berryCurvature_map_basis (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (k : ℝ × ℝ) :
    P.berryCurvature k (e (1, 0)) (e (0, 1)) =
      e.toContinuousLinearMap.det * P.berryCurvature k (1, 0) (0, 1) := by
  let u := e (1, 0)
  let v := e (0, 1)
  have hdet : e.toContinuousLinearMap.det = u.1 * v.2 - v.1 * u.2 := by
    change LinearMap.det e.toLinearEquiv.toLinearMap = _
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Module.Basis.coe_finTwoProd_repr, u, v]
  have _hp := P.smooth.differentiable (by simp) k
  let D := P.directionalDerivative k
  have he (w : ℝ × ℝ) : D w = w.1 • D (1, 0) + w.2 • D (0, 1) := by
    have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    change fderiv ℝ P.projector k w = _
    conv_lhs => rw [hw, map_add, map_smul, map_smul]
    rfl
  have hcomm : D u * D v - D v * D u = e.toContinuousLinearMap.det •
      (D (1, 0) * D (0, 1) - D (0, 1) * D (1, 0)) := by
    rw [hdet, he u, he v]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, coe_berryCurvature, coe_berryCurvature]
  unfold BerryGeometry.projectorCurvatureComplex
  have ht (a : ℝ) (X : H →L[ℂ] H) :
      ContinuousLinearMap.finiteDimensionalOperatorTrace (a • X) =
      a • ContinuousLinearMap.finiteDimensionalOperatorTrace X :=
    map_smul ((ContinuousLinearMap.finiteDimensionalOperatorTrace (H := H)).restrictScalars ℝ) a X
  rw [hcomm, mul_smul_comm, ht, Complex.real_smul]
  exact mul_left_comm _ _ _


/-- The signed curvature integral on the Brillouin quotient, written using
representatives and the unnormalized wave-vector volume. The ordered axes
are fixed on the cover. A fundamental domain counts the quotient once. -/
theorem chernIntegral_on_quotient (F : Set (ℝ × ℝ))
    (hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) F) :
    ∃ Ω : ((ℝ × ℝ) ⧸ Lstar.toAddSubgroup) → ℝ,
      (∀ k : ℝ × ℝ, Ω k = P.berryCurvature k (1, 0) (0, 1)) ∧
      IntegrableOn (fun k : ℝ × ℝ => Ω k) F ∧
      P.chernIntegral F hi = -(∫ k in F, Ω k) / (2 * π) := by
  let Ω := fun q : ((ℝ × ℝ) ⧸ Lstar.toAddSubgroup) =>
    P.berryCurvature (Quotient.out q) (1, 0) (0, 1)
  have h (k : ℝ × ℝ) : Ω k = P.berryCurvature k (1, 0) (0, 1) := by
    let q : ((ℝ × ℝ) ⧸ Lstar.toAddSubgroup) := k
    have hg : Quotient.out q - k ∈ Lstar :=
      (QuotientAddGroup.eq_iff_sub_mem (N := Lstar.toAddSubgroup) (x := Quotient.out q) (y := k)).mp (Quotient.out_eq q)
    have he := P.berryCurvature_periodic ⟨_, hg⟩ k (1, 0) (0, 1)
    change P.berryCurvature (Quotient.out q - k + k) _ _ = _ at he
    rw [sub_add_cancel] at he
    exact he
  have hi' : IntegrableOn (fun k : ℝ × ℝ => Ω k) F := by
    simp only [h]
    exact hi
  exact ⟨Ω, h, hi', by simp only [chernIntegral, h]⟩

private theorem integral_change_variables_integer
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (hf : Continuous f)
    (n : ℤ)
    (hn : -(∫ x in Set.Icc (0, 0) (1, 1), e.toContinuousLinearMap.det * f (e x)) /
      (2 * π) = (n : ℝ)) :
    ∃ m : ℤ, -(∫ y in e '' Set.Icc (0, 0) (1, 1), f y) / (2 * π) = (m : ℝ) := by
  have _hi : IntegrableOn f (e '' Set.Icc (0, 0) (1, 1)) :=
    hf.continuousOn.integrableOn_compact (isCompact_Icc.image e.continuous)
  haveI : Measure.IsAddHaarMeasure volume (G := ℝ × ℝ) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hw (a : ℝ) : IntegrableOn (fun x => a • f (e x))
      (Set.Icc (0, 0) (1, 1)) :=
    ((continuous_const (y := a)).smul (hf.comp e.continuous)).continuousOn.integrableOn_compact isCompact_Icc
  have _habs := hw |e.toContinuousLinearMap.det|
  have _hdet := hw e.toContinuousLinearMap.det
  have _hneg := hw (-e.toContinuousLinearMap.det)
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := ⇑e) (f' := fun _ => e.toContinuousLinearMap)
    (measurableSet_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (1, 1)))
    (fun _ _ => e.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt)
    e.injective.injOn f
  rw [hj]
  simp only [smul_eq_mul]
  rcases le_total 0 e.toContinuousLinearMap.det with h | h
  · exact ⟨n, by rwa [abs_of_nonneg h]⟩
  · refine ⟨-n, ?_⟩
    simp only [abs_of_nonpos h, neg_mul, integral_neg, neg_neg, Int.cast_neg]
    rw [← hn]
    ring

/-- The sign in an oriented pullback is canceled by choosing the
corresponding signed integer. No covolume factor remains. -/
theorem exists_int_chernIntegral_parallelogram
    (e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hx : e (1, 0) ∈ Lstar) (hy : e (0, 1) ∈ Lstar) :
    let F := e '' Set.Icc (0, 0) (1, 1)
    let hi : IntegrableOn (fun k => P.berryCurvature k (1, 0) (0, 1)) F :=
      (P.continuous_berryCurvature _ _).continuousOn.integrableOn_compact
        (isCompact_Icc.image e.continuous)
    ∃ n : ℤ, P.chernIntegral F hi = (n : ℝ) := by
  intro F hi
  let L := Lstar.comap (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)
  let Q : PeriodicBlochProjector (H := H) L :=
    { projector := fun k => P.projector (e k)
      isStarProjection := fun k => P.isStarProjection (e k)
      periodic := by
        intro g k
        change P.projector (e ((g : ℝ × ℝ) + k)) = _
        rw [map_add]
        exact P.periodic ⟨e g, g.property⟩ (e k)
      smooth := P.smooth.comp e.toContinuousLinearMap.contDiff }
  have hcurv (k : ℝ × ℝ) : Q.berryCurvature k (1, 0) (0, 1) =
      e.toContinuousLinearMap.det * P.berryCurvature (e k) (1, 0) (0, 1) := by
    have hp := P.smooth.differentiable (by simp) (e k)
    have _hq := Q.smooth.differentiable (by simp) k
    have hd (w : ℝ × ℝ) : Q.directionalDerivative k w =
        P.directionalDerivative (e k) (e w) :=
      DFunLike.congr_fun (hp.hasFDerivAt.comp k e.toContinuousLinearMap.hasFDerivAt).fderiv w
    rw [← P.berryCurvature_map_basis e]
    apply Complex.ofReal_injective
    rw [Q.coe_berryCurvature, P.coe_berryCurvature, hd, hd]
  obtain ⟨n, hn⟩ := Q.exists_int_chernIntegral_unitSquare hx hy
  have _hpull : IntegrableOn (fun k => e.toContinuousLinearMap.det *
      P.berryCurvature (e k) (1, 0) (0, 1)) (Set.Icc (0, 0) (1, 1)) := by
    simp_rw [← hcurv]
    exact (Q.continuous_berryCurvature _ _).continuousOn.integrableOn_compact isCompact_Icc
  unfold chernIntegral at hn ⊢
  simp only [hcurv] at hn
  exact integral_change_variables_integer e _ (P.continuous_berryCurvature _ _) n hn

end ChernIntegral

end PeriodicBlochProjector

namespace GappedBlochSystem

open ContinuousLinearMap

variable [FiniteDimensional ℂ H]
variable {Lstar : Submodule ℤ K} (S : GappedBlochSystem (H := H) Lstar)

/-- Wave-vector derivative of the Bloch Hamiltonian, before current normalization. -/
def hamiltonianDerivative (k u : K) : H →L[ℂ] H :=
  have _hd : DifferentiableAt ℝ S.blochHamiltonian.hamiltonian k :=
    S.blochHamiltonian.smooth.differentiable (by simp) k
  fderiv ℝ S.blochHamiltonian.hamiltonian k u

private theorem occupied_commutes (k : K) :
    S.blochHamiltonian.hamiltonian k * S.occupiedProjector.projector k =
      S.occupiedProjector.projector k * S.blochHamiltonian.hamiltonian k := by
  rw [S.occupiedProjector_eq_cfc k]
  let T := S.blochHamiltonian.hamiltonian k
  let f := fun E : ℝ => if E < S.fermiLevel then (1 : ℝ) else 0
  have h := (cfc_commute_cfc (id : ℝ → ℝ) f T).eq
  rw [cfc_id ℝ T (S.blochHamiltonian.selfAdjoint k)] at h
  exact h

variable {ι : Type*} [Fintype ι]

private theorem interbandGap_ne_zero {x y μ : ℝ} (hx : x < μ) (hy : ¬ y < μ) :
    (x : ℂ) - (y : ℂ) ≠ 0 :=
  sub_ne_zero.mpr (Complex.ofReal_injective.ne (ne_of_lt (hx.trans_le (le_of_not_gt hy))))

/-- The antisymmetrized two-vertex interband dc weight in a pointwise energy basis,
before the overall charge, reduced Planck constant and momentum measure factors.
Energies need not be distinct within an occupied or an empty group. -/
def interbandHallWeightInBasis (k u v : K) (b : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) : ℂ :=
  -Complex.I * BerryGeometry.interbandSum b E (fun i => E i < S.fermiLevel)
    (fun hi hj => interbandGap_ne_zero hi hj)
    (S.hamiltonianDerivative k u) (S.hamiltonianDerivative k v)

/-- The zero-temperature antisymmetric interband expression is the negative
occupied projector curvature, with the ordered vertices of
[Qi–Wu–Zhang, Eq. (A2)](https://arxiv.org/pdf/cond-mat/0505308#page=7).
Differentiating commutation gives the gap denominator. Trace cyclicity lets
us insert the complementary projector to retain only transitions across
the Fermi gap. No differentiable frame or nondegeneracy within a group is needed. -/
theorem interbandHallWeightInBasis_eq_neg_berryCurvature (k u v : K)
    (b : OrthonormalBasis ι ℂ H) (E : ι → ℝ)
    (he : ∀ i, S.blochHamiltonian.hamiltonian k (b i) = (E i : ℂ) • b i) :
    S.interbandHallWeightInBasis k u v b E = -(S.occupiedProjector.berryCurvature k u v : ℂ) := by
  classical
  let Q := S.occupiedProjector
  let P := Q.projector k
  let T := S.blochHamiltonian.hamiltonian k
  let D (w : K) := Q.directionalDerivative k w
  let V (w : K) := S.hamiltonianDerivative k w
  let p (i : ι) : ℝ := if E i < S.fermiLevel then 1 else 0
  have hP (i : ι) : P (b i) = (p i : ℂ) • b i := by
    have h := S.occupiedProjector_apply_eigenvector k (E i) (b i) (he i)
    by_cases hi : E i < S.fermiLevel <;> simpa [P, Q, p, hi] using h
  have hPstar : IsSelfAdjoint P := (Q.isStarProjection k).isSelfAdjoint
  have hTstar : IsSelfAdjoint T := S.blochHamiltonian.selfAdjoint k
  have hdP := Q.smooth.differentiable (by simp) k
  have hdT := S.blochHamiltonian.smooth.differentiable (by simp) k
  have hdComm (w : K) : V w * P + T * D w = D w * T + P * V w := by
    have _htp := hdT.mul hdP
    have _hpt := hdP.mul hdT
    have h₁ := fderiv_fun_mul' hdT hdP
    have h₂ := fderiv_fun_mul' hdP hdT
    rw [funext S.occupied_commutes, h₂] at h₁
    rw [add_comm (V w * P), add_comm (D w * T)]
    exact DFunLike.congr_fun h₁.symm w
  have hgap {i j : ι} (hi : E i < S.fermiLevel) (hj : ¬ E j < S.fermiLevel) :
      (E i : ℂ) - (E j : ℂ) ≠ 0 :=
    interbandGap_ne_zero hi hj
  rw [PeriodicBlochProjector.coe_berryCurvature, interbandHallWeightInBasis, neg_mul]
  exact congrArg Neg.neg (BerryGeometry.interbandSum_eq_projectorCurvature b E
    (fun i => E i < S.fermiLevel) hgap T P D V u v hTstar hPstar he hP hdComm)

/-- Real dc interband weight, evaluated in the pointwise spectral basis.
The interband formula above shows independence from any basis choices,
including rotations inside degenerate bands. -/
def interbandHallWeight (k u v : K) : ℝ :=
  let hT := (S.blochHamiltonian.selfAdjoint k).isSymmetric
  (S.interbandHallWeightInBasis k u v (hT.eigenvectorBasis rfl) (hT.eigenvalues rfl)).re

theorem interbandHallWeight_eq_neg_berryCurvature (k u v : K) :
    S.interbandHallWeight k u v = -S.occupiedProjector.berryCurvature k u v := by
  let hT := (S.blochHamiltonian.selfAdjoint k).isSymmetric
  have h := S.interbandHallWeightInBasis_eq_neg_berryCurvature k u v
    (hT.eigenvectorBasis rfl) (hT.eigenvalues rfl) (hT.apply_eigenvectorBasis rfl)
  simpa only [interbandHallWeight, Complex.neg_re, Complex.ofReal_re] using congrArg Complex.re h

/-- In a two-dimensional reciprocal cell, integrating the finite-band clean dc
interband weight produces the normalized curvature formula. The signed axes
are Cartesian wave-vector directions; the measure is Lebesgue divided by
the square of two pi. This is not an integrality statement or a limit of
an interacting response. -/
theorem interbandHallIntegral_eq_chernIntegral
    {L : Submodule ℤ (ℝ × ℝ)} (B : GappedBlochSystem (H := H) L)
    (F : Set (ℝ × ℝ)) (e hbar : ℝ) (hhbar : 0 < hbar)
    (hi : MeasureTheory.IntegrableOn (fun k => B.occupiedProjector.berryCurvature k (1, 0) (0, 1)) F) :
    (e ^ 2 / hbar) * (∫ k in F, B.interbandHallWeight k (1, 0) (0, 1)) /
        (2 * Real.pi) ^ 2 =
      (e ^ 2 / planckConstantFromReduced hbar) * B.occupiedProjector.chernIntegral F hi := by
  have _hW : MeasureTheory.IntegrableOn (fun k => B.interbandHallWeight k (1, 0) (0, 1)) F := by
    simp only [interbandHallWeight_eq_neg_berryCurvature]
    exact hi.neg
  simp only [interbandHallWeight_eq_neg_berryCurvature,
    MeasureTheory.integral_neg, PeriodicBlochProjector.chernIntegral, planckConstantFromReduced]
  field_simp [Real.pi_ne_zero, hhbar.ne']

/-- Quantization of the clean interband expression on a reciprocal
parallelogram. Both equalities use the same integer. -/
theorem exists_int_interbandHallIntegral
    {L : Submodule ℤ (ℝ × ℝ)} (B : GappedBlochSystem (H := H) L)
    (b : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ))
    (hx : b (1, 0) ∈ L) (hy : b (0, 1) ∈ L)
    (e hbar : ℝ) (hhbar : 0 < hbar) :
    let F := b '' Set.Icc (0, 0) (1, 1)
    let hi : MeasureTheory.IntegrableOn
        (fun k => B.occupiedProjector.berryCurvature k (1, 0) (0, 1)) F :=
      (B.occupiedProjector.continuous_berryCurvature _ _).continuousOn.integrableOn_compact
        (isCompact_Icc.image b.continuous)
    have _hW : MeasureTheory.IntegrableOn (fun k => B.interbandHallWeight k (1, 0) (0, 1)) F := by
      simp only [interbandHallWeight_eq_neg_berryCurvature]
      exact hi.neg
    ∃ n : ℤ, B.occupiedProjector.chernIntegral F hi = (n : ℝ) ∧
      (e ^ 2 / hbar) * (∫ k in F, B.interbandHallWeight k (1, 0) (0, 1)) /
        (2 * Real.pi) ^ 2 = (e ^ 2 / planckConstantFromReduced hbar) * (n : ℝ) := by
  intro F hi _hW
  obtain ⟨n, hn⟩ := B.occupiedProjector.exists_int_chernIntegral_parallelogram b hx hy
  refine ⟨n, hn, ?_⟩
  rw [B.interbandHallIntegral_eq_chernIntegral F e hbar hhbar hi, hn]

end GappedBlochSystem

end

end QuantumTheory.Transport.Topology
