import LeanCondensedMatter.Models.MassiveDirac.ManyBody.FiniteGridResponse
import LeanCondensedMatter.Models.MassiveDirac.ManyBody.PointwiseHall
import Mathlib.Order.Prod.Lex.Basic

set_option linter.style.header false

/-! # Clean response on a finite massive-Dirac momentum grid -/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.TwoBand QuantumTheory.LinearResponse QuantumTheory.Transport
open scoped BigOperators

noncomputable section

variable {Grid : Type*} [Fintype Grid] [LinearOrder Grid]

local notation "Spinor" => EuclideanSpace ℂ (Fin 2 × Grid)
local notation "Mode" => Grid ×ₗ Fin 2

private def cellBand (i : Fin 2) : TwoBand := if i = 0 then .lower else .upper

private def cellBandEquiv : Fin 2 ≃ TwoBand where
  toFun := cellBand
  invFun := fun b => if b = .lower then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by cases i <;> rfl

private def cellBasis (v m px py : ℝ) (hE : energy v m px py ≠ 0) :
    OrthonormalBasis (Fin 2) ℂ DiracHilbert :=
  (pointwiseEigenbasisData v m px py hE).eigenbasis.reindex cellBandEquiv.symm

private def gridSpinorEquiv : PiLp 2 (fun _ : Grid => DiracHilbert) ≃ₗᵢ[ℂ] Spinor :=
  (LinearIsometryEquiv.piLpCurry ℂ 2 (fun _ : Grid => fun _ : Fin 2 => ℂ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      ((Equiv.sigmaEquivProd Grid (Fin 2)).trans (Equiv.prodComm Grid (Fin 2))))

omit [LinearOrder Grid] in
private theorem gridSpinorEquiv_apply (x : PiLp 2 (fun _ : Grid => DiracHilbert))
    (j : Fin 2) (l : Grid) : gridSpinorEquiv x (j, l) = x l j := rfl

private def gridCellBasis (v m : ℝ) (px py : Grid → ℝ)
    (hE : ∀ k, energy v m (px k) (py k) ≠ 0) :
    OrthonormalBasis Mode ℂ Spinor :=
  ((Pi.orthonormalBasis (fun k => cellBasis v m (px k) (py k) (hE k))).map
    gridSpinorEquiv).reindex ((Equiv.sigmaEquivProd Grid (Fin 2)).trans toLex)

private theorem gridCellBasis_apply_coord (v m : ℝ) (px py : Grid → ℝ)
    (hE : ∀ k, energy v m (px k) (py k) ≠ 0)
    (k l : Grid) (i j : Fin 2) :
    gridCellBasis v m px py hE (toLex (k, i)) (j, l) =
      if l = k then cellBasis v m (px k) (py k) (hE k) i j else 0 := by
  classical
  rw [gridCellBasis, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply]
  have hk : ((Equiv.sigmaEquivProd Grid (Fin 2)).trans toLex).symm (toLex (k, i)) =
      ⟨k, i⟩ := rfl
  rw [hk, gridSpinorEquiv_apply, Pi.orthonormalBasis_apply]
  by_cases h : l = k
  · subst l
    rw [PiLp.single_eq_same, ite_eq_left rfl]
  · rw [PiLp.single_eq_of_ne 2 h, ite_eq_right h]
    rfl

private def gridBlockOperator (M : Grid → Matrix (Fin 2) (Fin 2) ℂ) : Spinor →L[ℂ] Spinor := by
  letI : DecidableEq Grid := fun a b => Classical.propDecidable (a = b)
  exact Matrix.toEuclideanCLM (n := Fin 2 × Grid) (𝕜 := ℂ) (Matrix.blockDiagonal M)

private theorem blockDiagonal_mulVec_gridCellBasis (M : Grid → Matrix (Fin 2) (Fin 2) ℂ)
    (v m : ℝ) (px py : Grid → ℝ) (hE : ∀ k, energy v m (px k) (py k) ≠ 0)
    (k l : Grid) (i j : Fin 2) :
    (gridBlockOperator M (gridCellBasis v m px py hE (toLex (k, i)))) (j, l) =
      if l = k then
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M k) (cellBasis v m (px k) (py k) (hE k) i)) j
      else 0 := by
  letI : DecidableEq Grid := fun a b => Classical.propDecidable (a = b)
  change (Matrix.mulVec (Matrix.blockDiagonal M)
    (gridCellBasis v m px py hE (toLex (k, i)) : Fin 2 × Grid → ℂ)) (j, l) = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  by_cases h : l = k
  · subst l
    rw [ite_eq_left rfl]
    change _ = ∑ u, M k j u * cellBasis v m (px k) (py k) (hE k) i u
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single k]
    · simp [gridCellBasis_apply_coord]
    · intro b _ hb
      simp [hb, gridCellBasis_apply_coord]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro q _
    rw [gridCellBasis_apply_coord]
    split_ifs with h1 h2
    · exact (h (h1.trans h2)).elim
    all_goals simp

private def gridCellEnergy (v m : ℝ) (px py : Grid → ℝ) (a : Mode) : ℝ :=
  bandEnergy (cellBand (ofLex a).2) v m (px (ofLex a).1) (py (ofLex a).1)

private theorem gridCellBasis_eigen (v m : ℝ) (px py : Grid → ℝ)
    (hE : ∀ k, energy v m (px k) (py k) ≠ 0) (a : Mode) :
    finiteGridHamiltonian px py v m 0 (gridCellBasis v m px py hE a) =
      (gridCellEnergy v m px py a : ℂ) • gridCellBasis v m px py hE a := by
  obtain ⟨k, i, rfl⟩ := show ∃ k i, a = toLex (k, i) from ⟨(ofLex a).1, (ofLex a).2, rfl⟩
  classical
  apply PiLp.ext
  rintro ⟨j, l⟩
  have hcoord :
      (finiteGridHamiltonian px py v m 0 (gridCellBasis v m px py hE (toLex (k, i)))) (j, l) =
        if l = k then
          (hamiltonianOperator v m (px k) (py k) (cellBasis v m (px k) (py k) (hE k) i)) j
        else 0 := by
    rw [finiteGridHamiltonian, add_zero]
    have hblock := blockDiagonal_mulVec_gridCellBasis (fun q => hamiltonian v m (px q) (py q))
      v m px py hE k l i j
    by_cases h : l = k
    · simpa [gridBlockOperator, hamiltonianOperator, h] using hblock
    · simpa [gridBlockOperator, h] using hblock
  rw [hcoord]
  change _ = (gridCellEnergy v m px py (toLex (k, i)) : ℂ) *
    gridCellBasis v m px py hE (toLex (k, i)) (j, l)
  rw [gridCellBasis_apply_coord]
  have he := (pointwiseEigenbasisData v m (px k) (py k) (hE k)).hamiltonian_eigenvector
    (cellBand i)
  change hamiltonianOperator v m (px k) (py k)
      ((pointwiseEigenbasisData v m (px k) (py k) (hE k)).eigenbasis (cellBand i)) =
    (bandEnergy (cellBand i) v m (px k) (py k) : ℂ) •
      (pointwiseEigenbasisData v m (px k) (py k) (hE k)).eigenbasis (cellBand i) at he
  split_ifs
  · simpa [cellBasis, OrthonormalBasis.reindex_apply, gridCellEnergy, cellBandEquiv] using
      congrArg (fun x : DiracHilbert => x j) he
  · simp

private theorem gridCellCurrent_matrix (v m : ℝ) (px py : Grid → ℝ)
    (hE : ∀ k, energy v m (px k) (py k) ≠ 0) (direction : Fin 2) (e : ℝ)
    (k l : Grid) (i j : Fin 2) :
    inner ℂ (gridCellBasis v m px py hE (toLex (k, i)))
      (finiteGridCurrent direction e v (gridCellBasis v m px py hE (toLex (l, j)))) =
      if l = k then
        inner ℂ (cellBasis v m (px k) (py k) (hE k) i)
          (currentOperator direction e v (cellBasis v m (px k) (py k) (hE k) j))
      else 0 := by
  classical
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  have hcurr (k b : Grid) (i q : Fin 2) :
      (finiteGridCurrent direction e v (gridCellBasis v m px py hE (toLex (k, i)))) (q, b) =
        if b = k then
          (currentOperator direction e v (cellBasis v m (px k) (py k) (hE k) i)) q
        else 0 := by
    have hblock := blockDiagonal_mulVec_gridCellBasis
      (fun _ => current direction e v) v m px py hE k b i q
    by_cases h : b = k
    · simpa [gridBlockOperator, finiteGridCurrent, currentOperator, h] using hblock
    · simpa [gridBlockOperator, finiteGridCurrent, h] using hblock
  simp only [gridCellBasis_apply_coord, hcurr]
  by_cases h : l = k
  · subst l
    rw [ite_eq_left rfl, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = k
    · simp [hb, Ne.symm h]
    · simp [hb]

private theorem gridCellLehmann (v m : ℝ) (px py : Grid → ℝ)
    (hE : ∀ k, energy v m (px k) (py k) ≠ 0) (measured source : Fin 2)
    (e β μ hbar ω η : ℝ) (_hhbar : hbar ≠ 0) :
    finiteLehmannTableResponse hbar (hscale := ⟨_hhbar⟩) ω η
      (finiteGridConductivityTable (gridCellBasis v m px py hE) (gridCellEnergy v m px py)
        measured source e v β μ 0).lehmann =
      ∑ k, finiteLehmannTableResponse hbar (hscale := ⟨_hhbar⟩) ω η
        (pointwiseThermalLehmannTable measured source β μ e v m (px k) (py k) (hE k)) := by
  classical
  letI : NeZero hbar := ⟨_hhbar⟩
  let T := (finiteGridConductivityTable (gridCellBasis v m px py hE) (gridCellEnergy v m px py)
    measured source e v β μ 0).lehmann
  let f : Mode → Mode → ℂ := fun a b =>
    (finiteLehmannTableTransitionData hbar T (a, b)).frequencyTerm ω η
  have hmode (g : Mode → ℂ) : (∑ a, g a) = ∑ k, ∑ i, g (toLex (k, i)) := by
    calc
      _ = ∑ a : Grid × Fin 2, g (toLex a) := ((toLex : (Grid × Fin 2) ≃ Mode).sum_comp g).symm
      _ = _ := Fintype.sum_prod_type (fun a : Grid × Fin 2 => g (toLex a))
  unfold finiteLehmannTableResponse
  simp only [Fintype.sum_prod_type]
  change (∑ a, ∑ b, f a b) = _
  rw [hmode (fun a => ∑ b, f a b)]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  rw [hmode (f (toLex (k, i))), Finset.sum_eq_single k]
  · apply Finset.sum_congr rfl
    intro j _
    simp [f, T, finiteLehmannTableTransitionData, finiteGridConductivityTable, gridCellEnergy,
      gridCellCurrent_matrix, pointwiseThermalLehmannTable, pointwiseFockCurrentMatrix,
      cellBasis, OrthonormalBasis.reindex_apply, cellBandEquiv, cellBand,
      SecondQuantization.Common.thermalOccupation]; rfl
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro j _
    simp [f, T, finiteLehmannTableTransitionData, orderedLehmannTransitionData, orderedLehmannTransitionWeight,
      finiteGridConductivityTable, gridCellCurrent_matrix, hl, Ne.symm hl,
      LehmannTransitionData.frequencyTerm, lehmannTerm]
  · simp

/-- The antisymmetric clean Fock response of the physical finite grid at positive
switching rate. A linear, spatially uniform vector potential applied to the clean Dirac
Hamiltonian has zero explicit second-derivative contact. -/
def finiteGridCleanFockHall (vol : PositiveVolume) (px py : Grid → ℝ)
    (e v m β μ : ℝ) (hE : ∀ k, energy v m (px k) (py k) ≠ 0)
    (hbar : ℝ) (hhbar : 0 < hbar) (η : ℝ) (_hη : 0 < η) : ℂ :=
  let b := gridCellBasis v m px py hE
  let ε := gridCellEnergy v m px py
  (finiteGridFockConductivity vol b ε px py e v m β μ 0 0 (IsSelfAdjoint.zero (Spinor →L[ℂ] Spinor)) 0 1 hbar hhbar 0 η -
    finiteGridFockConductivity vol b ε px py e v m β μ 0 0 (IsSelfAdjoint.zero (Spinor →L[ℂ] Spinor)) 1 0 hbar hhbar 0 η) / 2

/-- At positive switching rate the actual clean-grid Gibbs Fock response is
the sum of existing four-state pointwise Fock responses, with the physical
volume applied exactly once. The finite grid is held fixed. -/
theorem finiteGridCleanFockHall_eq_sum (vol : PositiveVolume) (px py : Grid → ℝ)
    (e v m β μ : ℝ) (hE : ∀ k, energy v m (px k) (py k) ≠ 0)
    (hbar : ℝ) (hhbar : 0 < hbar) (η : ℝ) (hη : 0 < η) :
    finiteGridCleanFockHall vol px py e v m β μ hE hbar hhbar η hη =
      (∑ k, pointwiseGrandCanonicalFockHallResponse β μ e v m (px k) (py k) hbar hhbar η hη
        (hE k)) / (vol.volume : ℂ) := by
  classical
  unfold finiteGridCleanFockHall
  dsimp only
  rw [finiteGridFockConductivity_eq_finiteTable _ _ _ _ _ _ _ _ _ _ _ _ _
    (gridCellBasis_eigen v m px py hE) _ _ _ _ _ _ hη,
    finiteGridFockConductivity_eq_finiteTable _ _ _ _ _ _ _ _ _ _ _ _ _
    (gridCellBasis_eigen v m px py hE) _ _ _ _ _ _ hη]
  have hc (d s : Fin 2) : (finiteGridConductivityTable (gridCellBasis v m px py hE)
      (gridCellEnergy v m px py) d s e v β μ 0).contact = 0 := by
    simp [finiteGridConductivityTable]
  simp only [finiteConductivityTableValue, finiteVolumeConductivityFromVectorPotential,
    gridCellLehmann v m px py hE _ _ e β μ hbar 0 η hhbar.ne', hc, add_zero]
  simp_rw [pointwiseGrandCanonicalFockHallResponse_eq_lehmann β μ e v m _ _ hbar hhbar η hη]
  rw [← Finset.sum_div, Finset.sum_sub_distrib]
  simp only [finiteVolumeConductivityNormalization, adiabaticElectricFieldFactor,
    Complex.ofReal_zero, mul_zero, add_zero, div_eq_mul_inv, mul_inv_rev]
  ring

open Filter Topology in
/-- The real fixed-grid DC Hall limit is the established pointwise Berry sum.
This does not send grid spacing to zero or infer a continuum Hall response. -/
theorem tendsto_finiteGridCleanFockHall_re (vol : PositiveVolume) (px py : Grid → ℝ)
    (e v m β μ : ℝ) (hE : ∀ k, energy v m (px k) (py k) ≠ 0)
    (hbar : ℝ) (hhbar : 0 < hbar) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (finiteGridCleanFockHall vol px py e v m β μ hE hbar hhbar η.1 η.2).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds ((∑ k, hbar * ∑ band : TwoBand,
        (Real.exp (β * (bandEnergy band v m (px k) (py k) - μ)) + 1)⁻¹ *
          (-(e ^ 2 * berryCurvature band v m (px k) (py k)))) / vol.volume)) := by
  have h := tendsto_finsetSum (Finset.univ : Finset Grid) (fun k _ =>
    tendsto_pointwiseGrandCanonicalFockHallResponse_re β μ e v m (px k) (py k) hbar hhbar (hE k))
  rw [show (∑ k, hbar * ∑ band : TwoBand,
      (Real.exp (β * (bandEnergy band v m (px k) (py k) - μ)) + 1)⁻¹ *
        (-(e ^ 2 * berryCurvature band v m (px k) (py k)))) =
      ∑ k, hbar * ∑ band : TwoBand,
        (Real.exp (β * (bandEnergy band v m (px k) (py k) - μ)) + 1)⁻¹ *
          cleanBandFockHallDensity band e v m (px k) (py k) (hE k) from by
            simp only [cleanBandFockHallDensity_eq_neg_chargeSq_berryCurvature]]
  refine (h.div_const vol.volume).congr' (Eventually.of_forall fun η => ?_)
  dsimp only
  rw [finiteGridCleanFockHall_eq_sum vol px py e v m β μ hE hbar hhbar η.1 η.2,
    Complex.div_ofReal_re, Complex.re_sum]

end

end QuantumTheory.Models.MassiveDirac
