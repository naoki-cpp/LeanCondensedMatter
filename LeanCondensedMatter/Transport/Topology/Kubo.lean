import LeanCondensedMatter.Transport.Topology
import LeanCondensedMatter.Transport.FiniteConductivityTable

set_option linter.style.header false

/-!
# Clean Bloch currents in the finite Lehmann response
-/

namespace QuantumTheory.Transport.Topology.GappedBlochSystem

variable {K H ι : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H] {Lstar : Submodule ℤ K} (S : GappedBlochSystem (H := H) Lstar)
  [Fintype ι]

open LinearResponse Filter _root_.Topology

/-- One wave-vector fiber of the clean zero-temperature Lehmann table.
Both current vertices use the signed charge times the group velocity.
The cell measure is applied after taking the pointwise dc limit. -/
noncomputable def blochCurrentTable (k u v : K) (b : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) (e hbar : ℝ) (hhbar : 0 < hbar) : FiniteLehmannTable ι :=
  have _h := hhbar.ne'
  { energy := E
    probability := fun i => if E i < S.fermiLevel then 1 else 0
    matrixA := fun i j => ((e / hbar : ℝ) : ℂ) *
      inner ℂ (b i) (S.hamiltonianDerivative k u (b j))
    matrixB := fun i j => ((e / hbar : ℝ) : ℂ) *
      inner ℂ (b i) (S.hamiltonianDerivative k v (b j)) }

/-- Reindexing the negative occupation term pairs the two current
orderings. Same-side and equal-energy blocks cancel before division. -/
theorem finiteLehmannDCSpectralCoefficient_blochCurrentTable
    (k u v : K) (b : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) (e hbar : ℝ) (hhbar : 0 < hbar) :
    finiteLehmannDCSpectralCoefficient ⟨1, one_pos⟩ hbar
        (S.blochCurrentTable k u v b E e hbar hhbar) =
      (e ^ 2 / hbar) * (S.interbandHallWeightInBasis k u v b E).re := by
  let X (i j : ι) := inner ℂ (b i) (S.hamiltonianDerivative k u (b j))
  let Y (i j : ι) := inner ℂ (b i) (S.hamiltonianDerivative k v (b j))
  let weight (z : ℂ) (d : ℝ) (_hd : d ≠ 0) := z.im / d ^ 2
  have weight_sub (z w : ℂ) (d : ℝ) (hd : d ≠ 0) :
      ((z - w) / (d : ℂ) ^ 2).im = weight z d hd - weight w d hd := by
    have _hr : d ^ 2 ≠ 0 := pow_ne_zero _ hd
    have _hc : (d : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd)
    simp only [weight, ← Complex.ofReal_pow, div_eq_mul_inv, ← Complex.ofReal_inv,
      Complex.mul_im, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  let G (A B : ι → ι → ℂ) (i j : ι) : ℝ :=
    if hi : E i < S.fermiLevel then
      if hj : E j < S.fermiLevel then 0 else
        have _hd : E i - E j ≠ 0 :=
          sub_ne_zero.mpr (ne_of_lt (hi.trans_le (le_of_not_gt hj)))
        weight (A i j * B j i) (E i - E j) _hd
    else 0
  let T := S.blochCurrentTable k u v b E e hbar hhbar
  have pair (i j : ι) :
      (if T.energy i = T.energy j then 0 else
        (T.probability i - T.probability j) * (T.matrixA i j * T.matrixB j i).im /
          (T.energy i - T.energy j) ^ 2) =
      (e / hbar) ^ 2 * (G X Y i j - G Y X j i) := by
    by_cases he : E i = E j
    · rw [ite_eq_left (show T.energy i = T.energy j from he)]
      have hz (A B : ι → ι → ℂ) (m n : ι) (hmn : E m = E n) : G A B m n = 0 := by
        unfold G
        split
        · rename_i hm
          rw [dite_eq_left (hmn ▸ hm : E n < S.fermiLevel)]
        · rfl
      rw [hz X Y i j he, hz Y X j i he.symm, sub_self, mul_zero]
    have _hd : (E i - E j) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr he)
    have _hr : (E j - E i) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm he))
    have _ht : (T.energy i - T.energy j) ^ 2 ≠ 0 := _hd
    have _ht' : (T.energy j - T.energy i) ^ 2 ≠ 0 := _hr
    rw [ite_eq_right (show T.energy i ≠ T.energy j from he)]
    by_cases hi : E i < S.fermiLevel <;> by_cases hj : E j < S.fermiLevel <;>
      simp only [G, hi, hj, dite_true, dite_false] <;>
      simp [T, blochCurrentTable, weight, X, Y, hi, hj, Complex.mul_im, Complex.mul_re] <;>
      field_simp [hhbar.ne', _hd, _hr]
    ring
  have _hgap (i j : ι) (hi : E i < S.fermiLevel) (hj : ¬ E j < S.fermiLevel) :
      ((E i : ℂ) - (E j : ℂ)) ^ 2 ≠ 0 := by
    exact pow_ne_zero _ (sub_ne_zero.mpr (Complex.ofReal_injective.ne
      (ne_of_lt (hi.trans_le (le_of_not_gt hj)))))
  have hw : (S.interbandHallWeightInBasis k u v b E).re =
      ∑ i, ∑ j, (G X Y i j - G Y X j i) := by
    simp only [interbandHallWeightInBasis, BerryGeometry.interbandSum, neg_mul,
      Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      zero_sub, neg_neg, Complex.im_sum]
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun i j => G Y X j i), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : E i < S.fermiLevel
    · have _hrow := _hgap i
      simp only [dite_eq_left hi, Complex.im_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : E j < S.fermiLevel
      · simp only [G, dite_eq_left hi, dite_eq_left hj, Complex.zero_im, sub_zero]
      · have _hd : E i - E j ≠ 0 :=
          sub_ne_zero.mpr (ne_of_lt (hi.trans_le (le_of_not_gt hj)))
        have _hc := _hgap i j hi hj
        have _hd2 : (E i - E j) ^ 2 ≠ 0 := pow_ne_zero _ _hd
        simp only [G, dite_eq_left hi, dite_eq_right hj]
        rw [← Complex.ofReal_sub]
        exact weight_sub _ _ _ _hd
    · simp only [G, dite_eq_right hi, Complex.zero_im, sub_zero, Finset.sum_const_zero]
  rw [hw]
  change finiteLehmannDCSpectralCoefficient ⟨1, one_pos⟩ hbar T = _
  unfold finiteLehmannDCSpectralCoefficient
  rw [Fintype.sum_prod_type]
  simp only [pair, ← Finset.mul_sum, div_one]
  field_simp [hhbar.ne']

/-- Pointwise clean dc limit of the statically subtracted Lehmann
response. The rate tends to zero from above before cell integration. -/
theorem tendsto_blochCurrentTable_dc
    (k u v : K) (b : OrthonormalBasis ι ℂ H)
    (E : ι → ℝ) (he : ∀ i, S.blochHamiltonian.hamiltonian k (b i) = (E i : ℂ) • b i)
    (e hbar : ℝ) (hhbar : 0 < hbar) :
    let T := S.blochCurrentTable k u v b E e hbar hhbar
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (finiteConductivityTableValue ⟨1, one_pos⟩ hbar (hscale := ⟨hhbar.ne'⟩) 0 η.1
        (Or.inr (ne_of_gt η.2)) ⟨T, -T.regularStatic⟩).re)
      (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds ((e ^ 2 / hbar) * S.interbandHallWeight k u v)) := by
  intro T
  apply (tendsto_finiteConductivityTableValue_re_zero_rate_iff
    ⟨1, one_pos⟩ hbar ⟨T, -T.regularStatic⟩ hhbar _).mpr
  have hz : T.residueAt 0 = 0 := by
    apply FiniteLehmannTable.residueAt_zero_of_equalEnergy
    intro i j hij
    change E i = E j at hij
    simp only [T, blochCurrentTable, hij]
  refine ⟨by simp [hz], by simp, ?_⟩
  change _ = finiteLehmannDCSpectralCoefficient ⟨1, one_pos⟩ hbar T
  unfold T
  rw [S.finiteLehmannDCSpectralCoefficient_blochCurrentTable,
    S.interbandHallWeightInBasis_eq_neg_berryCurvature k u v b E he,
    S.interbandHallWeight_eq_neg_berryCurvature, Complex.neg_re, Complex.ofReal_re]

end QuantumTheory.Transport.Topology.GappedBlochSystem
