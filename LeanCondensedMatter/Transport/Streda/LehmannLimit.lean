import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.Transport.Streda.InterbandIntegral
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.FiniteConductivityTable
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
  let L (mn : ι × ι) := 2 * Real.pi * ((F mn - F (s mn)).im / d mn ^ 2) * p mn
  have hlim : Tendsto (fun Γ : ℝ => ∑ mn : ι × ι,
      if table.energy mn.1 = table.energy mn.2 then 0 else
        (∫ E in lower..upper, (occupation E : ℂ) *
          scalarBastinBandPairContribution (table.energy mn.2) (table.energy mn.1)
            E Γ (F mn) (F (s mn))).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ mn, L mn)) := by
    apply tendsto_finsetSum
    intro mn _
    by_cases he : table.energy mn.1 = table.energy mn.2
    · simp [he, L, d]
    · simp only [ite_eq_right he]
      have hf := tendsto_integral_weighted_scalarBastinBandPairContribution_interband
        (table.energy mn.2) (table.energy mn.1) lower upper radius (F mn) (F (s mn))
        (fun E => (occupation E : ℂ)) hradius (hgap _ _ (Ne.symm he))
        (by rw [← min_sub_sub_right]; exact le_min (hlower _) (hlower _))
        (by rw [← max_add_add_right]; exact max_le (hupper _) (hupper _))
        (Complex.continuous_ofReal.comp hcont)
      simpa only [Function.comp_def, interbandPoleLimit_re, L, d, p, hweight] using
        Complex.continuous_re.continuousAt.tendsto.comp hf
  have hd (mn : ι × ι) : d (s mn) ^ 2 = d mn ^ 2 := by
    dsimp [s, d]
    ring
  have hswap : (∑ mn : ι × ι, p mn * (F (s mn)).im / d mn ^ 2) =
      ∑ mn : ι × ι, p (s mn) * (F mn).im / d mn ^ 2 := by
    calc
      _ = ∑ mn : ι × ι, p (s (s mn)) * (F (s mn)).im / d (s mn) ^ 2 := by
        exact Finset.sum_congr rfl fun mn _ => by rw [hd]; rfl
      _ = _ := Equiv.sum_comp s (fun mn => p (s mn) * (F mn).im / d mn ^ 2)
  have hsum : (∑ mn, L mn) = 2 * Real.pi * ∑ mn : ι × ι,
      (p mn - p (s mn)) * (F mn).im / d mn ^ 2 := by
    calc
      _ = 2 * Real.pi * ∑ mn : ι × ι,
          (p mn * (F mn).im / d mn ^ 2 - p mn * (F (s mn)).im / d mn ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun mn _ => ?_
        simp only [L, Complex.sub_im]
        ring
      _ = _ := by
        simp_rw [sub_mul, sub_div, Finset.sum_sub_distrib, hswap]
  have hn := hlim.const_mul (bastinStredaTraceConductivityPrefactor hbar / volume.volume)
  rw [hsum] at hn
  have hnorm : bastinStredaTraceConductivityPrefactor hbar / volume.volume *
      (2 * Real.pi * ∑ mn : ι × ι, (p mn - p (s mn)) * (F mn).im / d mn ^ 2) =
      hbar / volume.volume * ∑ mn : ι × ι,
        (p mn - p (s mn)) * (F mn).im / d mn ^ 2 := by
    unfold bastinStredaTraceConductivityPrefactor
    field_simp [Real.pi_ne_zero, volume.volume_pos.ne']
  rw [hnorm] at hn
  exact hn

end
end QuantumTheory.Transport
