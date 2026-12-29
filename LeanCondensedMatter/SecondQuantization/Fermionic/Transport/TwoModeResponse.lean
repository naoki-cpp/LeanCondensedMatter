import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.SecondQuantization.Common.Algebra.FiniteHilbertOperator
import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Eigenbasis.FrequencyDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

set_option linter.style.header false

/-! # Full-Fock Lehmann response of two fermionic modes

The current vertices are creation-annihilation bilinears on all four occupation states.
The only off-diagonal transitions are between the two singleton occupations; vacuum and
double occupation do not contribute to the commutator response. The many-body singleton
probability difference is the difference of mean occupations: double occupation cancels.
Compare the occupation difference in [Qi, Wu and Zhang, Eq. (4)](https://arxiv.org/pdf/cond-mat/0505308#page=2);
here the switching rate is finite and no Brillouin-zone integration is assumed.
-/

namespace SecondQuantization.Fermionic.Transport

open QuantumTheory.LinearResponse
open scoped BigOperators

noncomputable section

private def twoModeVertex (A : Matrix (Fin 2) (Fin 2) ℂ) :
    OccupationFock (Fin 2) →ₗ[ℂ] OccupationFock (Fin 2) :=
  ∑ i, ∑ j, A i j • (create i).comp (annihilate j)

/-- The full four-state Fock spectral table of two independent modes and one-body vertices.
Physical diagonal states supply nonnegative probabilities whose sum is one. -/
private def twoModeFockLehmannTable (energy : Fin 2 → ℝ)
    (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    FiniteLehmannTable (Occupation (Fin 2)) where
  energy := fermionEnergy energy
  probability := probability
  matrixA := Common.matrixCoeff (twoModeVertex A)
  matrixB := Common.matrixCoeff (twoModeVertex B)

/-- Bounded full-Fock dynamics of the two independent energy modes. -/
private def twoModeFockSystem (energy : Fin 2 → ℝ) (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem (Common.FiniteHilbertFock (Occupation (Fin 2))) where
  hamiltonian := ⟨Common.finiteHilbertOperatorAlgEquiv (freeHamiltonian energy), by
    rw [isSelfAdjoint_iff, Common.star_finiteHilbertOperator_eq_iff_matrixCoeff]
    intro m n
    by_cases h : m = n
    · subst n
      simp [freeHamiltonian, Common.matrixCoeff_diagonalOperator]
    · simp [freeHamiltonian, Common.matrixCoeff_diagonalOperator, h, Ne.symm h]⟩
  hbar := hbar
  hbar_pos := hhbar

/-- A normalized diagonal probability on all four Fock states supplies the actual state data
of the Kubo theorem, without replacing those probabilities by one-particle occupations. -/
private def twoModeFockEigenbasisData (energy : Fin 2 → ℝ)
    (probability : Occupation (Fin 2) → ℝ) (hbar : ℝ) (hhbar : 0 < hbar)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1) :
    EnergyEigenbasisLehmannData (twoModeFockSystem energy hbar hhbar) (Occupation (Fin 2)) where
  basis := (EuclideanSpace.basisFun (Occupation (Fin 2)) ℂ).toHilbertBasis
  energy := fermionEnergy energy
  probability := probability
  probability_nonneg := hpos
  probability_hasSum := hsum
  hamiltonian_apply_basis := by
    intro n
    simp only [twoModeFockSystem, OrthonormalBasis.coe_toHilbertBasis,
      ← Common.finiteHilbertBasisState.eq_def,
      Common.finiteHilbertOperator_basisState, freeHamiltonian_basisState, map_smul,
      Common.finiteHilbertFockEquiv_basisState]

/-- The four-state scalar response is supplied by the existing operator-level causal Kubo
theorem for the bounded creation-annihilation vertices and the normalized diagonal state. -/
private theorem twoModeFockLehmannTableResponse_eq_kubo
    (energy : Fin 2 → ℝ) (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar omega eta : ℝ) (hhbar : 0 < hbar)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1) (heta : 0 < eta) :
    let S := twoModeFockSystem energy hbar hhbar
    let D := twoModeFockEigenbasisData energy probability hbar hhbar hpos hsum
    finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) omega eta (twoModeFockLehmannTable energy probability A B) =
      adiabaticFrequencyDomainSusceptibility (freePropagatorGroup S) S.hbar
        ((eigenbasisDensityOperator S D).expectation)
        (Common.finiteHilbertOperatorAlgEquiv (twoModeVertex A))
        (Common.finiteHilbertOperatorAlgEquiv (twoModeVertex B)) omega eta := by
  simpa only [finiteLehmannTableResponse, finiteLehmannTableTransitionData,
    twoModeFockLehmannTable, eigenbasisTransitionData, twoModeFockEigenbasisData,
    OrthonormalBasis.coe_toHilbertBasis,
    ← Common.finiteHilbertBasisState.eq_def, Common.inner_finiteHilbertOperator_basisState,
    twoModeFockSystem] using (adiabaticFrequencyDomainSusceptibility_eigenbasis_eq_finite_sum
      (twoModeFockSystem energy hbar hhbar)
      (twoModeFockEigenbasisData energy probability hbar hhbar hpos hsum)
      (Common.finiteHilbertOperatorAlgEquiv (twoModeVertex A))
      (Common.finiteHilbertOperatorAlgEquiv (twoModeVertex B)) omega eta heta).symm

/-- Summing all many-body transitions leaves exactly the two one-particle transfer terms.
No normalization or thermal assumption is needed for this algebraic reduction. -/
private theorem twoModeFockLehmannTableResponse_eq
    (energy : Fin 2 → ℝ) (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar omega eta : ℝ) [NeZero hbar] :
    finiteLehmannTableResponse hbar omega eta
        (twoModeFockLehmannTable energy probability A B) =
      (orderedLehmannTransitionData hbar (energy 0) (energy 1)
        (probability {0}) (probability {1}) (A 0 1) (B 1 0)).frequencyTerm omega eta +
      (orderedLehmannTransitionData hbar (energy 1) (energy 0)
        (probability {1}) (probability {0}) (A 1 0) (B 0 1)).frequencyTerm omega eta := by
  classical
  have hstates : (Finset.univ : Finset (Occupation (Fin 2))) =
      {∅, {0}, {1}, {0, 1}} := by decide
  have hsum (f : Occupation (Fin 2) → ℂ) :
      (∑ n, f n) = f ∅ + f {0} + f {1} + f {0, 1} := by
    rw [hstates]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have ha (i : Fin 2) (n : Occupation (Fin 2)) :
      annihilate i (Common.basisState n) =
        if i ∈ n then (fermionSign i n : ℂ) • Common.basisState (removeOccupation i n) else 0 := by
    simpa only [basisState, annihilateBasis] using annihilate_basisState i n
  have hc (i : Fin 2) (n : Occupation (Fin 2)) :
      create i (Common.basisState n) =
        if i ∈ n then 0 else (fermionSign i n : ℂ) • Common.basisState (insertOccupation i n) := by
    simpa only [basisState, createBasis] using create_basisState i n
  have hf : ({1} : Occupation (Fin 2)).filter (fun i => i = 0) = ∅ := by decide
  have hn : ({0} : Occupation (Fin 2)) ≠ {0, 1} := by decide
  have hvac (M : Matrix (Fin 2) (Fin 2) ℂ) :
      twoModeVertex M (Common.basisState ∅) = 0 := by
    simp only [twoModeVertex, Fin.sum_univ_two, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    simp [ha]
  have hzero (M : Matrix (Fin 2) (Fin 2) ℂ) :
      twoModeVertex M (Common.basisState {0}) =
        M 0 0 • Common.basisState {0} + M 1 0 • Common.basisState {1} := by
    simp only [twoModeVertex, Fin.sum_univ_two, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    simp [ha, hc, fermionSign, insertOccupation, removeOccupation]
  have hone (M : Matrix (Fin 2) (Fin 2) ℂ) :
      twoModeVertex M (Common.basisState {1}) =
        M 0 1 • Common.basisState {0} + M 1 1 • Common.basisState {1} := by
    simp only [twoModeVertex, Fin.sum_univ_two, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    simp [ha, hc, fermionSign, insertOccupation, removeOccupation, hf]
  have hfull (M : Matrix (Fin 2) (Fin 2) ℂ) :
      twoModeVertex M (Common.basisState {0, 1}) =
        M 0 0 • Common.basisState {0, 1} + M 1 1 • Common.basisState {0, 1} := by
    simp only [twoModeVertex, Fin.sum_univ_two, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply]
    have hcard : ({x ∈ ({0, 1} : Occupation (Fin 2)) | x = 0}).card = 1 := by decide
    have hcardErase :
        ({x ∈ (Finset.erase ({0, 1} : Occupation (Fin 2)) 1) | x = 0}).card = 1 := by decide
    simp [ha, hc, fermionSign, insertOccupation, removeOccupation, hcard, hcardErase]
  unfold finiteLehmannTableResponse
  rw [Fintype.sum_prod_type]
  simp_rw [hsum]
  simp only [LehmannTransitionData.frequencyTerm, lehmannTerm,
    finiteLehmannTableTransitionData_weight_diag, Complex.simplePoleFinitePart_zero]
  simp only [twoModeFockLehmannTable, finiteLehmannTableTransitionData,
    orderedLehmannTransitionData, Common.matrixCoeff, hvac, hzero, hone, hfull]
  simp [Common.basisState, fermionEnergy_eq_sum, hn, Ne.symm hn]

/-- Real clean Hall coefficient obtained from the full Fock response. The imaginary part is
the antisymmetric spectral current numerator, not a real-valued conversion of an operator. -/
def twoModeFockHallCleanResponse (energy : Fin 2 → ℝ)
    (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar : ℝ) (_hgap : energy 0 - energy 1 ≠ 0) : ℝ :=
  hbar * (probability {0} - probability {1}) *
    (A 0 1 * B 1 0 - B 0 1 * A 1 0).im / (energy 0 - energy 1) ^ 2

/-- Antisymmetric physical Kubo susceptibility in the normalized full-Fock state, including
the zero-frequency vector-potential to electric-field factor at a positive switching rate. -/
def twoModeFockHallKuboResponse (energy : Fin 2 → ℝ)
    (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar : ℝ) (hhbar : 0 < hbar)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1)
    (eta : ℝ) (_heta : 0 < eta) : ℂ :=
  let S := twoModeFockSystem energy hbar hhbar
  let D := twoModeFockEigenbasisData energy probability hbar hhbar hpos hsum
  let omega := (eigenbasisDensityOperator S D).expectation
  let VA := Common.finiteHilbertOperatorAlgEquiv (twoModeVertex A)
  let VB := Common.finiteHilbertOperatorAlgEquiv (twoModeVertex B)
  (adiabaticFrequencyDomainSusceptibility (freePropagatorGroup S) S.hbar omega VA VB 0 eta -
    adiabaticFrequencyDomainSusceptibility (freePropagatorGroup S) S.hbar omega VB VA 0 eta) /
      (2 * (-(eta : ℂ)))

/-- The antisymmetric four-state response is the corresponding one-body table
response whenever the occupation difference agrees. The doubly occupied sector
adds the same amount to both marginals. -/
theorem twoModeFockHallKuboResponse_eq_oneBodyTable
    (energy : Fin 2 → ℝ) (probability : Occupation (Fin 2) → ℝ)
    (f : Fin 2 → ℝ) (hf : f 0 - f 1 = probability {0} - probability {1})
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar : ℝ) (hhbar : 0 < hbar)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1)
    (eta : ℝ) (heta : 0 < eta) :
    twoModeFockHallKuboResponse energy probability A B hbar hhbar hpos hsum eta heta =
      (finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 eta ⟨energy, f, A, B⟩ -
        finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 eta ⟨energy, f, B, A⟩) /
        (2 * (-(eta : ℂ))) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  have hrev : f 1 - f 0 = probability {1} - probability {0} := by linarith
  have htable (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
      finiteLehmannTableResponse hbar 0 eta
        (twoModeFockLehmannTable energy probability X Y) =
        finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 eta ⟨energy, f, X, Y⟩ := by
    rw [twoModeFockLehmannTableResponse_eq _ _ _ _ _ _ _]
    unfold finiteLehmannTableResponse
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, finiteLehmannTableTransitionData_weight_diag,
      LehmannTransitionData.frequencyTerm, lehmannTerm, Complex.simplePoleFinitePart_zero, zero_add, add_zero]
    simp only [finiteLehmannTableTransitionData, orderedLehmannTransitionData,
      orderedLehmannTransitionWeight, hf, hrev]
  unfold twoModeFockHallKuboResponse
  dsimp only
  rw [← twoModeFockLehmannTableResponse_eq_kubo energy probability A B hbar 0 eta hhbar hpos hsum heta,
    ← twoModeFockLehmannTableResponse_eq_kubo energy probability B A hbar 0 eta hhbar hpos hsum heta,
    htable A B, htable B A]

/-- At positive switching rate the real static Hall response is a real rational function.
The regulator is the switching rate in physical time, so its energy scale is `hbar * eta`.
This is an exact full-Fock response identity, before momentum integration. -/
theorem twoModeFockHallKuboResponse_re
    (energy : Fin 2 → ℝ) (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar : ℝ) (hhbar : 0 < hbar)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1)
    (eta : ℝ) (heta : 0 < eta) :
    (twoModeFockHallKuboResponse energy probability A B hbar hhbar hpos hsum eta heta).re =
      hbar * (probability {0} - probability {1}) *
        (A 0 1 * B 1 0 - B 0 1 * A 1 0).im /
          ((energy 0 - energy 1) ^ 2 + (hbar * eta) ^ 2) := by
  letI : NeZero hbar := ⟨hhbar.ne'⟩
  let gap := energy 0 - energy 1
  have hetaC : (eta : ℂ) ≠ 0 := by exact_mod_cast heta.ne'
  have hwidth : hbar * eta ≠ 0 := mul_ne_zero hhbar.ne' heta.ne'
  have hreg (d : ℝ) : (d : ℂ) + Complex.I * ((hbar : ℂ) * (eta : ℂ)) ≠ 0 := by
    intro h
    exact hwidth (by simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im h)
  have hpole (d : ℝ) : (d : ℂ) + Complex.I * ((hbar * eta : ℝ) : ℂ) ≠ 0 := by
    simpa only [Complex.ofReal_mul] using hreg d
  have hD : ((gap ^ 2 + (hbar * eta) ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos_of_nonneg_of_pos (sq_nonneg gap) (sq_pos_of_ne_zero hwidth)).ne'
  have hcomplex : twoModeFockHallKuboResponse energy probability A B hbar hhbar hpos hsum eta heta =
      -(Complex.I * (hbar : ℂ)) * ((probability {0} - probability {1} : ℝ) : ℂ) *
        (A 0 1 * B 1 0 - B 0 1 * A 1 0) /
          ((gap ^ 2 + (hbar * eta) ^ 2 : ℝ) : ℂ) := by
    unfold twoModeFockHallKuboResponse
    dsimp only
    rw [← twoModeFockLehmannTableResponse_eq_kubo energy probability A B hbar 0 eta hhbar hpos hsum heta,
      ← twoModeFockLehmannTableResponse_eq_kubo energy probability B A hbar 0 eta hhbar hpos hsum heta]
    rw [twoModeFockLehmannTableResponse_eq _ _ _ _ _ _ _,
      twoModeFockLehmannTableResponse_eq _ _ _ _ _ _ _]
    simp only [orderedLehmannTransitionData_frequencyTerm_eq_energy _ _ _ _ _ _ _ _ _ hhbar.ne',
      Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_mul]
    have hswap : energy 1 - energy 0 = -gap := neg_sub _ _ |>.symm
    simp only [show energy 0 - energy 1 = gap from rfl, hswap]
    have hp := hpole gap
    have hm := hpole (-gap)
    simp only [Complex.simplePoleFinitePart_eq_div _ _ hp, Complex.simplePoleFinitePart_eq_div _ _ hm]
    push_cast at hp hm hD ⊢
    simp only [← mul_assoc, mul_pow] at hp hm hD
    field_simp [hp, hm, hetaC, hD]
    ring_nf
    norm_num
    ring
  rw [hcomplex, Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, zero_mul, sub_zero, one_mul, zero_add]
  dsimp only [gap]
  ring

/-- The clean density follows from the actual full-Fock Kubo theory for every normalized
diagonal state. The hypotheses concern the chosen state and the one-particle gap only. -/
theorem tendsto_twoModeFockHallKuboResponse_re
    (energy : Fin 2 → ℝ) (probability : Occupation (Fin 2) → ℝ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) (hbar : ℝ) (hhbar : 0 < hbar)
    (hpos : ∀ n, 0 ≤ probability n) (hsum : HasSum probability 1)
    (hgap : energy 0 - energy 1 ≠ 0) :
    Filter.Tendsto (fun eta : Set.Ioi (0 : ℝ) =>
      (twoModeFockHallKuboResponse energy probability A B hbar hhbar hpos hsum eta.1 eta.2).re)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (twoModeFockHallCleanResponse energy probability A B hbar hgap)) := by
  let F := fun eta : ℝ => hbar * (probability {0} - probability {1}) *
    (A 0 1 * B 1 0 - B 0 1 * A 1 0).im /
      ((energy 0 - energy 1) ^ 2 + (hbar * eta) ^ 2)
  have hden : ContinuousAt (fun eta : ℝ =>
      (energy 0 - energy 1) ^ 2 + (hbar * eta) ^ 2) 0 :=
    (continuous_const.add ((continuous_const.mul continuous_id).pow 2)).continuousAt
  have hden0 : (energy 0 - energy 1) ^ 2 + (hbar * (0 : ℝ)) ^ 2 ≠ 0 := by
    simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using pow_ne_zero 2 hgap
  have hcont : ContinuousAt F 0 :=
    continuousAt_const.div hden hden0
  have hlimit : Filter.Tendsto F (nhdsWithin 0 (Set.Ioi 0))
      (nhds (twoModeFockHallCleanResponse energy probability A B hbar hgap)) := by
    simpa [F, twoModeFockHallCleanResponse] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hi : Filter.Tendsto (Subtype.val : Set.Ioi (0 : ℝ) → ℝ)
      (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhdsWithin 0 (Set.Ioi 0)) :=
    Filter.tendsto_comap
  refine (hlimit.comp hi).congr' (Filter.Eventually.of_forall fun eta => ?_)
  exact (twoModeFockHallKuboResponse_re energy probability A B hbar hhbar hpos hsum eta.1 eta.2).symm

end
end SecondQuantization.Fermionic.Transport
