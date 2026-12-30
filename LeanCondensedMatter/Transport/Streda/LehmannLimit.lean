import LeanCondensedMatter.Transport.Streda.TraceSpectral
import LeanCondensedMatter.Transport.Streda.InterbandIntegral
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.FiniteConductivityTable
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite interband Bastin and Lehmann clean limits

The non-equal-energy contribution of the Bastin kernel and the regular,
contact-subtracted finite Lehmann conductivity share a spectral coefficient.
The positive switching rate and the positive resolvent broadening are separate
limit parameters. Isolated target poles account for the full finite-window
interband contribution; the equal-energy sector is excluded explicitly.
-/

namespace QuantumTheory.Transport

open LinearResponse Filter Topology

noncomputable section

/-- The complete finite-window sum of non-equal-energy Bastin pairs converges
to the same real DC spectral coefficient as the isolated target poles.
The cutoff contains disjoint neighborhoods of every pair of distinct energies.
Equal-energy terms are excluded, not evaluated by a zero-width substitution. -/
theorem tendsto_finiteInterbandBastinSum_eq_lehmannDCSpectralCoefficient
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar lower upper radius : ℝ)
    (table : FiniteLehmannTable ι) (occupation : ℝ → ℝ)
    (hweight : ∀ i, table.probability i = occupation (table.energy i))
    (hcont : Continuous occupation) (hradius : 0 < radius)
    (hgap : ∀ m n, table.energy m ≠ table.energy n →
      2 * radius < |table.energy m - table.energy n|)
    (hlower : ∀ i, lower ≤ table.energy i - radius)
    (hupper : ∀ i, table.energy i + radius ≤ upper) :
    Tendsto (fun Γ : ℝ => bastinStredaTraceConductivityPrefactor hbar / volume.volume *
      ∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then 0 else
        (∫ E in lower..upper, (occupation E : ℂ) *
          scalarBastinBandPairContribution (table.energy mn.2) (table.energy mn.1)
            E Γ (table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1)
            (table.matrixA mn.2 mn.1 * table.matrixB mn.1 mn.2)).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (finiteLehmannDCSpectralCoefficient volume hbar table)) := by
  unfold finiteLehmannDCSpectralCoefficient
  classical
  let d (mn : ι × ι) := table.energy mn.1 - table.energy mn.2
  let F (mn : ι × ι) := table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
  let p (mn : ι × ι) := table.probability mn.1
  let s := Equiv.prodComm ι ι
  let w (mn : ι × ι) := if table.energy mn.1 = table.energy mn.2 then (0 : ℝ) else (d mn ^ 2)⁻¹
  let L (mn : ι × ι) := 2 * Real.pi * ((F mn - F (s mn)).im * w mn) * p mn
  have hlim : Tendsto (fun Γ : ℝ => ∑ mn : ι × ι,
      if table.energy mn.1 = table.energy mn.2 then 0 else
        (∫ E in lower..upper, (occupation E : ℂ) *
          scalarBastinBandPairContribution (table.energy mn.2) (table.energy mn.1)
            E Γ (F mn) (F (s mn))).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ mn, L mn)) := by
    apply tendsto_finsetSum
    intro mn _
    have hpos : ∀ᶠ Γ : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < Γ := self_mem_nhdsWithin
    have _hi (Γ : ℝ) (hΓ : 0 < Γ) :=
      intervalIntegrable_realWeighted_scalarBastinBandPairContribution
        (table.energy mn.2) (table.energy mn.1) Γ lower upper (F mn) (F (s mn)) occupation hcont hΓ
    by_cases he : table.energy mn.1 = table.energy mn.2
    · refine (tendsto_const_nhds (x := L mn)).congr' ?_
      refine hpos.mono fun Γ _ => ?_
      have hw : w mn = 0 := ite_eq_left he
      simp [he, L, hw]
    · have hf := tendsto_integral_weighted_scalarBastinBandPairContribution_interband
        (table.energy mn.2) (table.energy mn.1) lower upper radius (F mn) (F (s mn))
        (fun E => (occupation E : ℂ)) hradius (hgap _ _ (Ne.symm he))
        (by rw [← min_sub_sub_right]; exact le_min (hlower _) (hlower _))
        (by rw [← max_add_add_right]; exact max_le (hupper _) (hupper _))
        (Complex.continuous_ofReal.comp hcont)
      have hlim := Complex.continuous_re.continuousAt.tendsto.comp hf
      rw [interbandPoleLimit_re _ _ _ _ (sub_ne_zero.mpr he)] at hlim
      have ht : L mn = 2 * Real.pi * ((F mn - F (s mn)).im /
          (table.energy mn.1 - table.energy mn.2) ^ 2) * occupation (table.energy mn.1) := by
        simp only [L, w, ite_eq_right he, d, p, hweight, div_eq_mul_inv]
      rw [ht]
      refine hlim.congr' ?_
      refine hpos.mono fun Γ _ => ?_
      simp only [Function.comp_apply, ite_eq_right he]
  have hd (mn : ι × ι) : d (s mn) ^ 2 = d mn ^ 2 := by
    dsimp [s, d]
    ring
  have hw (mn : ι × ι) : w (s mn) = w mn := by
    unfold w
    rw [hd]
    change (if table.energy mn.2 = table.energy mn.1 then _ else _) = _
    by_cases he : table.energy mn.1 = table.energy mn.2
    · rw [ite_eq_left he.symm, ite_eq_left he]
    · rw [ite_eq_right (Ne.symm he), ite_eq_right he]
  have hswap : (∑ mn : ι × ι, p mn * (F (s mn)).im * w mn) =
      ∑ mn : ι × ι, p (s mn) * (F mn).im * w mn := by
    calc
      _ = ∑ mn : ι × ι, p (s (s mn)) * (F (s mn)).im * w (s mn) := by
        exact Finset.sum_congr rfl fun mn _ => by rw [hw]; rfl
      _ = _ := Equiv.sum_comp s (fun mn => p (s mn) * (F mn).im * w mn)
  have hsum : (∑ mn, L mn) = 2 * Real.pi * ∑ mn : ι × ι,
      (p mn - p (s mn)) * (F mn).im * w mn := by
    calc
      _ = 2 * Real.pi * ∑ mn : ι × ι,
          (p mn * (F mn).im * w mn - p mn * (F (s mn)).im * w mn) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mn _ => ?_
        simp only [L, Complex.sub_im]
        ring
      _ = _ := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hswap]
  have hn := hlim.const_mul (bastinStredaTraceConductivityPrefactor hbar / volume.volume)
  rw [hsum] at hn
  have hnorm : bastinStredaTraceConductivityPrefactor hbar / volume.volume *
      (2 * Real.pi * ∑ mn : ι × ι, (p mn - p (s mn)) * (F mn).im * w mn) =
      hbar / volume.volume * ∑ mn : ι × ι,
        (p mn - p (s mn)) * (F mn).im * w mn := by
    unfold bastinStredaTraceConductivityPrefactor
    field_simp [Real.pi_ne_zero, volume.volume_pos.ne']
  rw [hnorm] at hn
  have _hd (mn : ι × ι) (h : table.energy mn.1 ≠ table.energy mn.2) : d mn ≠ 0 :=
    sub_ne_zero.mpr h
  have hcoeff : (∑ mn : ι × ι, (p mn - p (s mn)) * (F mn).im * w mn) =
      ∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then 0 else
        (p mn - p (s mn)) * (F mn).im / d mn ^ 2 := by
    apply Finset.sum_congr rfl
    intro mn _
    by_cases he : table.energy mn.1 = table.energy mn.2 <;> simp [w, he, div_eq_mul_inv]
  rw [hcoeff] at hn
  exact hn

private def bastinPairIntegral {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Fintype ι] (b : OrthonormalBasis ι ℂ H) (ε : ι → ℝ) (A B : H →L[ℂ] H)
    (f : ℝ → ℝ) (Γ lower upper : ℝ) (hf : Continuous f) (hΓ : 0 < Γ) (p : ι × ι) : ℝ :=
  have _hi := intervalIntegrable_realWeighted_scalarBastinBandPairContribution
    (ε p.2) (ε p.1) Γ lower upper
    (inner ℂ (b p.1) (A (b p.2)) * inner ℂ (b p.2) (B (b p.1)))
    (inner ℂ (b p.2) (A (b p.1)) * inner ℂ (b p.1) (B (b p.2))) f hf hΓ
  (∫ E in lower..upper, (f E : ℂ) * scalarBastinBandPairContribution (ε p.2) (ε p.1) E Γ
    (inner ℂ (b p.1) (A (b p.2)) * inner ℂ (b p.2) (B (b p.1)))
    (inner ℂ (b p.2) (A (b p.1)) * inner ℂ (b p.1) (B (b p.2)))).re

private theorem tracedBastin_re_eq_sum_pairs {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Fintype ι] (b : OrthonormalBasis ι ℂ H)
    (K A B : H →L[ℂ] H) (ε : ι → ℝ) (f : ℝ → ℝ)
    (hK : IsSelfAdjoint K) (he : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hf : Continuous f) (Γ lower upper : ℝ) (hΓ : 0 < Γ) :
    (regularizedTracedBastinEnergyIntegral K A B Γ lower upper (fun E => (f E : ℂ))
      hK hΓ ((Complex.continuous_ofReal.comp hf).intervalIntegrable _ _)).re =
      ∑ p, bastinPairIntegral b ε A B f Γ lower upper hf hΓ p := by
  have hfi : IntervalIntegrable (fun E => (f E : ℂ)) MeasureTheory.volume lower upper :=
    (Complex.continuous_ofReal.comp hf).intervalIntegrable _ _
  rw [regularizedTracedBastinEnergyIntegral_eq_spectral b ε A B hK he _ _ _ _ hΓ hfi]
  let F (i j : ι) := inner ℂ (b i) (A (b j)) * inner ℂ (b j) (B (b i))
  let g (p : ι × ι) (E : ℝ) := (f E : ℂ) *
    scalarBastinBandPairContribution (ε p.2) (ε p.1) E Γ (F p.1 p.2) (F p.2 p.1)
  have hg (p : ι × ι) : Continuous (g p) := by
    exact (Complex.continuous_ofReal.comp hf).mul
      (continuous_scalarBastinBandPairContribution_energy _ _ _ _ _ hΓ.ne')
  have htrace : regularizedBastinSpectralEnergyIntegral b ε A B Γ lower upper
      (fun E => (f E : ℂ)) hΓ.ne' hfi =
      ∑ p : ι × ι, ∫ E in lower..upper, g p E := by
    rw [← intervalIntegral.integral_finsetSum (fun p _ => (hg p).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro E _
    simp only [regularizedBastinSpectralTraceSum, g, F, Finset.mul_sum]
  rw [htrace, Complex.re_sum]
  rfl

/-- On the actual finite-dimensional Hamiltonian, a measured vertex with zero matrix
blocks within each eigenspace makes the *entire* ordinary-trace Bastin integral
interband. Sufficiency is important: equal Fermi occupations alone do not remove
equal-energy terms from the Bastin integrand. No static response contact enters this
one-particle trace. Compare the ordered vertices in Bonbien–Manchon, Eq. (5). -/
theorem tendsto_regularizedTracedBastinEnergyIntegral_of_interband
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Fintype ι]
    {α : Type*} (L : Filter α) (Γ : α → ℝ) (hpos : ∀ x, 0 < Γ x)
    (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (hbar lower upper radius : ℝ) (b : OrthonormalBasis ι ℂ H)
    (K A B : H →L[ℂ] H) (ε : ι → ℝ) (f : ℝ → ℝ)
    (hK : IsSelfAdjoint K) (he : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hblock : ∀ i j, ε i = ε j → inner ℂ (b i) (A (b j)) = 0)
    (hf : Continuous f) (hr : 0 < radius)
    (hgap : ∀ i j, ε i ≠ ε j → 2 * radius < |ε i - ε j|)
    (hl : ∀ i, lower ≤ ε i - radius) (hu : ∀ i, ε i + radius ≤ upper) :
    Tendsto (fun x => bastinStredaTraceConductivityPrefactor hbar / vol.volume *
      (regularizedTracedBastinEnergyIntegral K A B (Γ x) lower upper (fun E => (f E : ℂ))
        hK (hpos x) ((Complex.continuous_ofReal.comp hf).intervalIntegrable _ _)).re)
      L
      (nhds (finiteLehmannDCSpectralCoefficient vol hbar
        ⟨ε, fun i => f (ε i), fun i j => inner ℂ (b i) (A (b j)),
          fun i j => inner ℂ (b i) (B (b j))⟩)) := by
  classical
  let T : FiniteLehmannTable ι := ⟨ε, fun i => f (ε i),
    fun i j => inner ℂ (b i) (A (b j)), fun i j => inner ℂ (b i) (B (b j))⟩
  apply ((tendsto_finiteInterbandBastinSum_eq_lehmannDCSpectralCoefficient
    vol hbar lower upper radius T f (fun _ => rfl) hf hr hgap hl hu).comp hΓ).congr'
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [tracedBastin_re_eq_sum_pairs b K A B ε f hK he hf (Γ x) lower upper (hpos x)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : ε p.1 = ε p.2
  · simp [T, h, bastinPairIntegral, hblock _ _ h, hblock _ _ h.symm, scalarBastinBandPairContribution]
  · simp only [T, h, ite_false, bastinPairIntegral]

/-- For the *difference* of the two ordinary traces, the entire equal-energy sector
cancels under interchange of its two eigenbasis indices, at every positive width.
There is no zero-current or nondegeneracy assumption. The unhalved difference
is twice the antisymmetric projection in Bonbien–Manchon, Eq. (15). -/
theorem tendsto_regularizedTracedBastinEnergyIntegral_sub_swap
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [Fintype ι]
    {α : Type*} (L : Filter α) (Γ : α → ℝ) (hpos : ∀ x, 0 < Γ x)
    (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (hbar lower upper radius : ℝ) (b : OrthonormalBasis ι ℂ H)
    (K A B : H →L[ℂ] H) (ε : ι → ℝ) (f : ℝ → ℝ)
    (hK : IsSelfAdjoint K) (he : ∀ i, K (b i) = (ε i : ℂ) • b i)
    (hf : Continuous f) (hr : 0 < radius)
    (hgap : ∀ i j, ε i ≠ ε j → 2 * radius < |ε i - ε j|)
    (hl : ∀ i, lower ≤ ε i - radius) (hu : ∀ i, ε i + radius ≤ upper) :
    let T (X Y : H →L[ℂ] H) : FiniteLehmannTable ι := ⟨ε, fun i => f (ε i),
      fun i j => inner ℂ (b i) (X (b j)), fun i j => inner ℂ (b i) (Y (b j))⟩
    Tendsto (fun x => bastinStredaTraceConductivityPrefactor hbar / vol.volume *
      ((regularizedTracedBastinEnergyIntegral K A B (Γ x) lower upper (fun E => (f E : ℂ))
        hK (hpos x) ((Complex.continuous_ofReal.comp hf).intervalIntegrable _ _)).re -
       (regularizedTracedBastinEnergyIntegral K B A (Γ x) lower upper (fun E => (f E : ℂ))
        hK (hpos x) ((Complex.continuous_ofReal.comp hf).intervalIntegrable _ _)).re))
      L (nhds (finiteLehmannDCSpectralCoefficient vol hbar (T A B) -
        finiteLehmannDCSpectralCoefficient vol hbar (T B A))) := by
  classical
  intro T
  have hlim (X Y : H →L[ℂ] H) :=
    tendsto_finiteInterbandBastinSum_eq_lehmannDCSpectralCoefficient vol hbar lower upper radius
      (T X Y) f (fun _ => rfl) hf hr hgap hl hu
  apply (((hlim A B).sub (hlim B A)).comp hΓ).congr'
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply]
  rw [← mul_sub, tracedBastin_re_eq_sum_pairs b K A B ε f hK he hf (Γ x) lower upper (hpos x),
    tracedBastin_re_eq_sum_pairs b K B A ε f hK he hf (Γ x) lower upper (hpos x)]
  congr 1
  let P (X Y : H →L[ℂ] H) := bastinPairIntegral b ε X Y f (Γ x) lower upper hf (hpos x)
  let D (X Y : H →L[ℂ] H) (p : ι × ι) := if ε p.1 = ε p.2 then P X Y p else 0
  have hcut (X Y : H →L[ℂ] H) : (∑ p : ι × ι, if ε p.1 = ε p.2 then 0 else P X Y p) =
      (∑ p, P X Y p) - ∑ p, D X Y p := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by by_cases h : ε p.1 = ε p.2 <;> simp [D, h]
  have hswap : (∑ p, D A B p) = ∑ p, D B A p := by
    calc
      _ = ∑ p : ι × ι, D B A ((Equiv.prodComm ι ι) p) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        obtain ⟨i, j⟩ := p
        change D A B (i, j) = D B A (j, i)
        by_cases h : ε i = ε j
        · simp [D, P, bastinPairIntegral, h, mul_comm]
        · simp [D, h, Ne.symm h]
      _ = _ := Equiv.sum_comp (Equiv.prodComm ι ι) (D B A)
  change (∑ p : ι × ι, if ε p.1 = ε p.2 then 0 else P A B p) -
    (∑ p : ι × ι, if ε p.1 = ε p.2 then 0 else P B A p) = _
  rw [hcut, hcut, hswap]
  dsimp only [P]
  ring

/-- Exact-difference finite Peierls currents from commuting coordinates have zero
regular DC spectral coefficient. Any real charge/Planck scaling can be included in
the coordinates. This calculation takes the finite-system limit first. -/
theorem finiteLehmannDCSpectralCoefficient_commuting_positions {ι : Type*} [Fintype ι]
    (vol : PositiveVolume) (hbar : ℝ) (ε : ι → ℝ) (f : ℝ → ℝ) (X Y : Matrix ι ι ℂ)
    (hcomm : X * Y = Y * X) :
    finiteLehmannDCSpectralCoefficient vol hbar
      ⟨ε, fun i => f (ε i), fun i j => Complex.I * ((ε i - ε j : ℝ) : ℂ) * X i j,
       fun i j => Complex.I * ((ε i - ε j : ℝ) : ℂ) * Y i j⟩ = 0 := by
  unfold finiteLehmannDCSpectralCoefficient
  suffices h : (∑ p : ι × ι, if ε p.1 = ε p.2 then 0 else (f (ε p.1) - f (ε p.2)) *
      ((Complex.I * ((ε p.1 - ε p.2 : ℝ) : ℂ) * X p.1 p.2) *
       (Complex.I * ((ε p.2 - ε p.1 : ℝ) : ℂ) * Y p.2 p.1)).im / (ε p.1 - ε p.2) ^ 2) = 0 by
    rw [h, mul_zero]
  have hpair (i j : ι) : (if ε i = ε j then 0 else (f (ε i) - f (ε j)) *
      ((Complex.I * ((ε i - ε j : ℝ) : ℂ) * X i j) *
       (Complex.I * ((ε j - ε i : ℝ) : ℂ) * Y j i)).im / (ε i - ε j) ^ 2) =
      (f (ε i) - f (ε j)) * (X i j * Y j i).im := by
    by_cases h : ε i = ε j
    · rw [ite_eq_left h]
      simp [h]
    · simp only [ite_eq_right h, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [sub_ne_zero.mpr h]
      ring
  simp_rw [hpair]
  simpa only [neg_sub_neg, ← Complex.ofReal_sub, mul_assoc, hcomm, sub_self, mul_zero,
    Finset.sum_const_zero, Complex.zero_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] using congrArg Complex.im
      (Matrix.sum_weight_sub_mul_eq_sum_diagonal_reverseCommutator (fun i => -(f (ε i) : ℂ)) X Y)


end
end QuantumTheory.Transport
