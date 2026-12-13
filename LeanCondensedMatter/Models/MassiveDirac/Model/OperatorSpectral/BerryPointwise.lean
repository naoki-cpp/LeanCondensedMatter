import LeanCondensedMatter.Math.Geometry.Berry.Pointwise
import LeanCondensedMatter.QuantumTheory.TwoBand
import LeanCondensedMatter.Models.MassiveDirac.Model.OperatorSpectral
import Mathlib.Analysis.InnerProductSpace.Spectrum

set_option linter.style.header false

/-!
# Pointwise Berry spectral data for the massive-Dirac model

This file connects the nondegenerate massive-Dirac Hamiltonian to the generic pointwise Berry
eigenbasis API. The construction uses Mathlib's finite-dimensional spectral theorem and only
relabels its sorted eigenbasis by the physical two-band index.

At a fixed momentum with `E ≠ 0`, the sorted eigenvalues are `+E` then `-E`, so the resulting
basis is indexed by `TwoBand.upper` and `TwoBand.lower`. The Hamiltonian derivatives supplied to the
generic adapter are exactly the two model velocity operators.

This is pointwise spectral data only. No global eigenvector gauge, Brillouin-zone patching, or
topological claim is made here.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open QuantumTheory.Transport QuantumTheory.TwoBand

open BerryGeometry

private theorem diracHilbert_finrank : Module.finrank ℂ DiracHilbert = 2 := by
  simp [DiracHilbert]

private noncomputable def sortedEigenvalues (v m px py : ℝ) : Fin 2 → ℝ :=
  (hamiltonianOperator_isSelfAdjoint v m px py).isSymmetric.eigenvalues diracHilbert_finrank

private noncomputable def sortedEigenbasis (v m px py : ℝ) :
    OrthonormalBasis (Fin 2) ℂ DiracHilbert :=
  (hamiltonianOperator_isSelfAdjoint v m px py).isSymmetric.eigenvectorBasis
    diracHilbert_finrank

private theorem bandEnergy_hasEigenvalue
    (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    Module.End.HasEigenvalue
      (hamiltonianOperator v m px py : DiracHilbert →ₗ[ℂ] DiracHilbert)
      ((bandEnergy band v m px py : ℝ) : ℂ) := by
  have hPne := bandProjectorOperator_ne_zero band v m px py
  obtain ⟨x, hx⟩ : ∃ x : DiracHilbert, bandProjectorOperator band v m px py x ≠ 0 := by
    by_contra h
    push Not at h
    apply hPne
    apply ContinuousLinearMap.ext
    intro x
    exact h x
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨?_, hx⟩)
  rw [Module.End.mem_eigenspace_iff]
  have happ := congrArg
    (fun T : DiracHilbert →L[ℂ] DiracHilbert => T x)
    (hamiltonianOperator_mul_bandProjectorOperator band v m px py hE)
  simpa using happ

private theorem sortedEigenvalues_eq_bandEnergy
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    sortedEigenvalues v m px py 0 = bandEnergy .upper v m px py ∧
      sortedEigenvalues v m px py 1 = bandEnergy .lower v m px py := by
  let hsymm := (hamiltonianOperator_isSelfAdjoint v m px py).isSymmetric
  have exists_index (band : TwoBand) :
      ∃ i, sortedEigenvalues v m px py i = bandEnergy band v m px py := by
    obtain ⟨i, hi⟩ := hsymm.exists_eigenvalues_eq diracHilbert_finrank
      (bandEnergy_hasEigenvalue band v m px py hE)
    exact ⟨i, Complex.ofReal_injective hi⟩
  obtain ⟨iu, hiu⟩ := exists_index .upper
  obtain ⟨il, hil⟩ := exists_index .lower
  have hEpos : 0 < energy v m px py :=
    lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hE)
  have hanti : Antitone (sortedEigenvalues v m px py) := by
    exact hsymm.eigenvalues_antitone diracHilbert_finrank
  have hgap : bandEnergy .lower v m px py < bandEnergy .upper v m px py := by
    simp [bandEnergy]
    linarith
  have hlt : iu < il := by
    by_contra! hle
    exact hgap.not_ge (hiu ▸ hil ▸ hanti hle)
  have hu : iu = 0 := by omega
  have hl : il = 1 := by omega
  exact ⟨hu ▸ hiu, hl ▸ hil⟩

private def finTwoEquivBand : Fin 2 ≃ TwoBand where
  toFun := Fin.cases .upper (fun _ => .lower)
  invFun
    | .upper => 0
    | .lower => 1
  left_inv i := by
    fin_cases i <;> rfl
  right_inv band := by
    cases band <;> rfl

private noncomputable def bandEigenbasis (v m px py : ℝ) :
    OrthonormalBasis TwoBand ℂ DiracHilbert :=
  (sortedEigenbasis v m px py).reindex finTwoEquivBand

private theorem hamiltonianOperator_bandEigenbasis
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) (band : TwoBand) :
    hamiltonianOperator v m px py (bandEigenbasis v m px py band) =
      ((bandEnergy band v m px py : ℝ) : ℂ) • bandEigenbasis v m px py band := by
  have hspectral := sortedEigenvalues_eq_bandEnergy v m px py hE
  have happ := (hamiltonianOperator_isSelfAdjoint v m px py).isSymmetric.apply_eigenvectorBasis
    diracHilbert_finrank
  cases band <;>
    simp only [bandEigenbasis, OrthonormalBasis.reindex_apply, finTwoEquivBand]
  · rw [← hspectral.2]
    exact happ (1 : Fin 2)
  · rw [← hspectral.1]
    exact happ (0 : Fin 2)

/-- Generic pointwise Berry eigenbasis data for the nondegenerate massive-Dirac Hamiltonian.

The band index is the physical `TwoBand` type, the energy field is `bandEnergy`, and the two
Hamiltonian-derivative directions are exactly the bounded velocity operators. -/
noncomputable def pointwiseEigenbasisData
    (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    PointwiseEigenbasisData (Fin 2) TwoBand DiracHilbert :=
  PointwiseEigenbasisData.ofSimpleSpectrum
    (hamiltonianOperator v m px py)
    (hamiltonianOperator_isSelfAdjoint v m px py)
    (bandEigenbasis v m px py)
    (fun band => bandEnergy band v m px py)
    (hamiltonianOperator_bandEigenbasis v m px py hE)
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

private theorem bandProjectorOperator_apply_pointwiseEigenbasis
    (target source : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    bandProjectorOperator target v m px py
        ((pointwiseEigenbasisData v m px py hE).eigenbasis source) =
      if source = target then
        (pointwiseEigenbasisData v m px py hE).eigenbasis source
      else 0 := by
  unfold bandProjectorOperator bandProjector
  rw [map_smul, map_add, map_one, map_smul]
  simp only [add_apply, smul_apply, one_apply_eq_self]
  have heigen :=
    (pointwiseEigenbasisData v m px py hE).hamiltonian_eigenvector source
  change
    hamiltonianOperator v m px py
        ((pointwiseEigenbasisData v m px py hE).eigenbasis source) =
      ((bandEnergy source v m px py : ℝ) : ℂ) •
        (pointwiseEigenbasisData v m px py hE).eigenbasis source at heigen
  unfold hamiltonianOperator at heigen
  rw [heigen]
  have hEc : (((energy v m px py : ℝ) : ℂ)) ≠ 0 := by
    exact_mod_cast hE
  cases target <;> cases source <;>
    simp only [one_div, bandSign_lower, bandSign_upper,
      Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_inv, bandEnergy_lower, bandEnergy_upper,
      neg_smul, Complex.coe_smul, smul_neg, smul_add, reduceCtorEq,
      ↓reduceIte] <;>
    match_scalars <;>
    field_simp [hEc] <;>
    simp [two_mul]

/-- Away from the Dirac degeneracy, the gauge-independent band projector is the rank-one
projector onto the corresponding vector of the generic pointwise Berry eigenbasis. -/
theorem bandProjectorOperator_eq_rankOne_pointwiseEigenbasis
    (band : TwoBand) (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    bandProjectorOperator band v m px py =
      InnerProductSpace.rankOne ℂ
        ((pointwiseEigenbasisData v m px py hE).eigenbasis band)
        ((pointwiseEigenbasisData v m px py hE).eigenbasis band) := by
  apply ContinuousLinearMap.ext
  intro x
  let data := pointwiseEigenbasisData v m px py hE
  have hrepr := data.eigenbasis.sum_repr' x
  conv_lhs => rw [← hrepr]
  conv_rhs => rw [← hrepr]
  simp only [map_sum, map_smul, InnerProductSpace.rankOne_apply]
  apply Finset.sum_congr rfl
  intro source _
  by_cases hsource : source = band
  · subst source
    rw [bandProjectorOperator_apply_pointwiseEigenbasis]
    simp [data]
  · rw [bandProjectorOperator_apply_pointwiseEigenbasis]
    simp only [ite_eq_right hsource, smul_zero]
    have horth :
        inner ℂ (data.eigenbasis band) (data.eigenbasis source) = 0 :=
      data.eigenbasis.inner_eq_zero (Ne.symm hsource)
    simp [data, horth]

end

end QuantumTheory.Models.MassiveDirac
