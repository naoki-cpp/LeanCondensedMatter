import LeanCondensedMatter.Transport.Streda.InterbandPole
import LeanCondensedMatter.Transport.Streda.ConductivityNormalization
import LeanCondensedMatter.Transport.FiniteConductivityTable
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite interband Bastin and Lehmann clean limits

The isolated target-pole contribution of the Bastin kernel and the regular,
contact-subtracted finite Lehmann conductivity share a spectral coefficient.
The positive switching rate and the positive resolvent broadening are separate
limit parameters. The target windows do not include the source poles;
equal-energy pairs and the full Bastin energy integral are not identified here.
-/

namespace QuantumTheory.Transport

open LinearResponse Filter Topology

noncomputable section

/-- The sum of isolated target-pole Bastin integrals tends to the real regular
Lehmann DC spectral coefficient when the occupations are sampled from a continuous
energy weight. Each nonzero gap has a window that excludes the source pole.
This is a sum of local contributions, not the full Bastin energy integral.
The common coefficient is also the limit of the real finite conductivity
under the hypotheses of `tendsto_finiteConductivityTableValue_re_zero_rate`.
The ordered pole formula is the scalar kernel of Bonbien–Manchon,
arXiv:2005.04678, Eq. (5).
The normalization is the Bastin trace prefactor divided by the physical volume
(Bastin et al., DOI:10.1016/S0022-3697(71)80147-6). -/
theorem tendsto_isolatedInterbandBastinSum_eq_lehmannDCSpectralCoefficient
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar radius : ℝ)
    (table : FiniteLehmannTable ι) (occupation : ℝ → ℝ)
    (hweight : ∀ i, table.probability i = occupation (table.energy i))
    (hcont : Continuous occupation) (hradius : 0 < radius)
    (hgap : ∀ m n, table.energy m ≠ table.energy n →
      radius < |table.energy m - table.energy n|) :
    Tendsto (fun Γ : ℝ => bastinStredaTraceConductivityPrefactor hbar / volume.volume *
      ∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then 0 else
        (∫ x in -radius..radius, (occupation (table.energy mn.1 + x) : ℂ) *
          scalarBastinBandPairContribution (table.energy mn.2) (table.energy mn.1)
            (table.energy mn.1 + x) Γ
            (table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1)
            (table.matrixA mn.2 mn.1 * table.matrixB mn.1 mn.2)).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (finiteLehmannDCSpectralCoefficient volume hbar table)) := by
  unfold finiteLehmannDCSpectralCoefficient
  classical
  let d (mn : ι × ι) := table.energy mn.1 - table.energy mn.2
  let F (mn : ι × ι) := table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
  let p (mn : ι × ι) := table.probability mn.1
  let s (mn : ι × ι) : ι × ι := (mn.2, mn.1)
  let L (mn : ι × ι) := 2 * Real.pi * ((F mn - F (s mn)).im / d mn ^ 2) * p mn
  have hlim : Tendsto (fun Γ : ℝ => ∑ mn : ι × ι,
      if table.energy mn.1 = table.energy mn.2 then 0 else
        (∫ x in -radius..radius, (occupation (table.energy mn.1 + x) : ℂ) *
          scalarBastinBandPairContribution (table.energy mn.2) (table.energy mn.1)
            (table.energy mn.1 + x) Γ (F mn) (F (s mn))).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ mn, L mn)) := by
    apply tendsto_finsetSum
    intro mn _
    by_cases he : table.energy mn.1 = table.energy mn.2
    · simp [he, L, d]
    · simp only [ite_eq_right he]
      simpa only [L, d, p, hweight] using
        tendsto_integral_weighted_scalarBastinBandPairContribution_targetCentered_re
          (table.energy mn.2) (table.energy mn.1) radius (F mn) (F (s mn))
          occupation hradius (hgap _ _ he) hcont.continuousOn
  have hswap : (∑ mn : ι × ι, p mn * (F (s mn)).im / d mn ^ 2) =
      ∑ mn : ι × ι, p (s mn) * (F mn).im / d mn ^ 2 := by
    calc
      _ = ∑ mn : ι × ι, p (s (s mn)) * (F (s mn)).im / d (s mn) ^ 2 := by
        apply Finset.sum_congr rfl
        intro mn _
        dsimp [s, d]
        rw [show table.energy mn.2 - table.energy mn.1 =
          -(table.energy mn.1 - table.energy mn.2) by ring, neg_sq]
      _ = _ := Equiv.sum_comp (Equiv.prodComm ι ι)
        (fun mn => p (s mn) * (F mn).im / d mn ^ 2)
  have hsum : (∑ mn, L mn) = 2 * Real.pi * ∑ mn : ι × ι,
      (p mn - p (s mn)) * (F mn).im / d mn ^ 2 := by
    simp only [L, Complex.sub_im, Finset.mul_sum]
    calc
      _ = (2 * Real.pi) * ((∑ mn : ι × ι, p mn * (F mn).im / d mn ^ 2) -
          ∑ mn : ι × ι, p mn * (F (s mn)).im / d mn ^ 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro mn _
        ring
      _ = _ := by
        rw [hswap, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro mn _
        ring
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
