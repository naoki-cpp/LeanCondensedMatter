import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import LeanCondensedMatter.Math.FunctionalAnalysis.InnerProductSpace.HilbertBasis

set_option linter.style.header false

/-!
# Pointwise Berry spectral data for the massive-Dirac model

At nonzero energy the two nonzero orthogonal band projections determine an orthonormal
eigenbasis up to phases. Its labels are the physical bands, and the Hamiltonian
derivatives are the two velocity operators.

This is pointwise spectral data only. No global eigenvector gauge, Brillouin-zone patching, or
topological claim is made here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open BerryGeometry

private theorem exists_bandEigenbasis (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    ∃ b : OrthonormalBasis TwoBand ℂ DiracHilbert, ∀ band,
      bandProjectorOperator band v m px py = InnerProductSpace.rankOne ℂ (b band) (b band) := by
  have hP := (bandProjectorOperator_completeOrthogonalIdempotents v m px py hE).toOrthogonalIdempotents
  refine hP.exists_orthonormalBasis_rankOne ?_ (fun band => bandProjectorOperator_ne_zero band v m px py) ?_
  · intro band
    unfold bandProjectorOperator bandProjector
    rw [map_smul, map_add, map_one, map_smul]
    have hs := (hamiltonianOperator_isSelfAdjoint v m px py).star_eq
    unfold hamiltonianOperator at hs
    rw [isSelfAdjoint_iff, star_smul, star_add, star_one, star_smul, hs]
    simp
  · have hcard : Fintype.card TwoBand = 2 := by decide
    simp [DiracHilbert, hcard]

/-- Generic pointwise Berry eigenbasis data for the nondegenerate massive-Dirac Hamiltonian.

The band index is the physical `TwoBand` type, the energy field is `bandEnergy`, and the two
Hamiltonian-derivative directions are exactly the bounded velocity operators. -/
noncomputable def pointwiseEigenbasisData
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    PointwiseEigenbasisData (Fin 2) TwoBand DiracHilbert :=
  PointwiseEigenbasisData.ofSimpleSpectrum
    (hamiltonianOperator v m px py)
    (hamiltonianOperator_isSelfAdjoint v m px py)
    (exists_bandEigenbasis v m px py hE).choose
    (fun band => bandEnergy band v m px py)
    (by
      intro band
      let b := (exists_bandEigenbasis v m px py hE).choose
      have hfix : bandProjectorOperator band v m px py (b band) = b band := by
        rw [show bandProjectorOperator band v m px py =
          InnerProductSpace.rankOne ℂ (b band) (b band) from
            (exists_bandEigenbasis v m px py hE).choose_spec band]
        simp [InnerProductSpace.rankOne_apply]
      have h := congrArg (fun T : DiracHilbert →L[ℂ] DiracHilbert => T (b band))
        (hamiltonianOperator_mul_bandProjectorOperator band v m px py hE)
      change hamiltonianOperator v m px py (bandProjectorOperator band v m px py (b band)) =
        (bandEnergy band v m px py : ℂ) • bandProjectorOperator band v m px py (b band) at h
      rw [hfix] at h
      exact h)
    (fun direction => velocityOperator direction v)
    (fun direction => velocityOperator_isSelfAdjoint direction v)
    (bandEnergy_injective v m px py hE)

@[simp] theorem pointwiseEigenbasisData_energy
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) (band : TwoBand) :
    (pointwiseEigenbasisData v m px py hE).energy band =
      bandEnergy band v m px py := rfl

@[simp] theorem pointwiseEigenbasisData_hamiltonianDerivative
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) (direction : Fin 2) :
    (pointwiseEigenbasisData v m px py hE).hamiltonianDerivative direction =
      velocityOperator direction v := rfl

/-- Away from the Dirac degeneracy, the gauge-independent band projector is the rank-one
projector onto the corresponding vector of the generic pointwise Berry eigenbasis. -/
theorem bandProjectorOperator_eq_rankOne_pointwiseEigenbasis
    (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    bandProjectorOperator band v m px py =
      InnerProductSpace.rankOne ℂ
        ((pointwiseEigenbasisData v m px py hE).eigenbasis band)
        ((pointwiseEigenbasisData v m px py hE).eigenbasis band) :=
  (exists_bandEigenbasis v m px py hE).choose_spec band

end

end QuantumTheory.Models.MassiveDirac
