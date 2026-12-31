import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Integral bounds and convergence from L² tails
-/

namespace MeasureTheory

open Filter
open scoped Topology

/-- A measurable function bounded by a constant times a product of L² norms
is integrable, with its norm integral bounded by the product of the L² masses. -/
theorem integrable_and_integral_norm_le_mul_sqrt_mass
    {R E V : Type*} [MeasurableSpace R] [NormedAddCommGroup E]
    [NormedAddCommGroup V] {μ : Measure R}
    {K : R → V} {G A : R → E} {C : ℝ} (hC : 0 ≤ C)
    (hm : AEStronglyMeasurable K μ) (hG : MemLp G 2 μ) (hA : MemLp A 2 μ)
    (hb : ∀ᵐ r ∂μ, ‖K r‖ ≤ C * (‖G r‖ * ‖A r‖)) :
    Integrable K μ ∧ (∫ r, ‖K r‖ ∂μ) ≤
      C * (Real.sqrt (∫ r, ‖G r‖ ^ 2 ∂μ) * Real.sqrt (∫ r, ‖A r‖ ^ 2 ∂μ)) := by
  have hi : Integrable (fun r => ‖G r‖ * ‖A r‖) μ := hG.norm.integrable_mul hA.norm
  have hiC := hi.const_mul C
  have hI := hiC.mono' hm hb
  have _hk := hI.norm
  have _hg := hG.integrable_norm_pow (p := 2) (by decide)
  have _ha := hA.integrable_norm_pow (p := 2) (by decide)
  refine ⟨hI, (integral_mono_ae hI.norm hiC hb).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  have hG' : MemLp G (ENNReal.ofReal 2) μ := by simpa using hG
  have hA' : MemLp A (ENNReal.ofReal 2) μ := by simpa using hA
  simpa [Real.sqrt_eq_rpow] using integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hG' hA'

private theorem sqrt_mass_restrict_le {R : Type*} [MeasurableSpace R] {μ : Measure R}
    {E : Type*} [NormedAddCommGroup E] {F : R → E} (hF : MemLp F 2 μ) (s : Set R) :
    Real.sqrt (∫ r in s, ‖F r‖ ^ 2 ∂μ) ≤ Real.sqrt (∫ r, ‖F r‖ ^ 2 ∂μ) := by
  have _hi := (hF.restrict s).integrable_norm_pow (p := 2) (by decide)
  apply Real.sqrt_le_sqrt
  exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _)
    (hF.integrable_norm_pow (p := 2) (by decide))

/-- Vanishing integrals on measurable windows extend to the full space if the tails
are bounded by arbitrarily small multiples of a product with bounded L² masses.
One such window already gives eventual integrability on the full space. -/
theorem tendsto_integral_of_window_tail_le_mul_norm
    {R T E V : Type*} [MeasurableSpace R] [NormedAddCommGroup E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [_complete : CompleteSpace V]
    (μ : Measure R) (L : Filter T) (K : T → R → V) (G A : T → R → E)
    (D : ℕ → Set R) (hD : ∀ n, MeasurableSet (D n))
    (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ᶠ u in L, AEStronglyMeasurable (K u) μ ∧ MemLp (G u) 2 μ ∧
      MemLp (A u) 2 μ ∧
      Real.sqrt (∫ r, ‖G u r‖ ^ 2 ∂μ) * Real.sqrt (∫ r, ‖A u r‖ ^ 2 ∂μ) ≤ B)
    (hlocal : ∀ n, (∀ᶠ u in L, IntegrableOn (K u) (D n) μ) ∧
      Filter.Tendsto (fun u => ∫ r in D n, K u r ∂μ) L (𝓝 0))
    (htail : ∀ δ > 0, ∃ n, ∀ᶠ u in L, ∀ᵐ r ∂(μ.restrict (D n)ᶜ),
      ‖K u r‖ ≤ δ * (‖G u r‖ * ‖A u r‖)) :
    (∀ᶠ u in L, Integrable (K u) μ) ∧
      Filter.Tendsto (fun u => ∫ r, K u r ∂μ) L (𝓝 0) := by
  have hfull : ∀ᶠ u in L, Integrable (K u) μ := by
    obtain ⟨n, hn⟩ := htail 1 one_pos
    filter_upwards [hG, (hlocal n).1, hn] with u hu hi hj
    have hm := hu.1
    have hR := hu.2.1
    have hS := hu.2.2.1
    have hc := (integrable_and_integral_norm_le_mul_sqrt_mass
      zero_le_one hm.restrict (hR.restrict _) (hS.restrict _) hj).1
    simpa only [Set.union_compl_self, integrableOn_univ] using hi.union hc
  refine ⟨hfull, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n, hn⟩ := htail δ hδ
  have hI := (hlocal n).1
  have hlim := (hlocal n).2
  refine (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).mp ?_
  filter_upwards [hG, hI, hfull, hn] with u hu hi hi' hj
  intro hsmall
  have hm := hu.1
  have hR := hu.2.1
  have hS := hu.2.2.1
  have _hG := hR.integrable_norm_pow (p := 2) (by decide)
  have _hA := hS.integrable_norm_pow (p := 2) (by decide)
  have hmass := hu.2.2.2
  let μ' := μ.restrict (D n)ᶜ
  have hR' : MemLp (G u) 2 μ' := hR.restrict _
  have hS' : MemLp (A u) 2 μ' := hS.restrict _
  have _hGr := hR'.integrable_norm_pow (p := 2) (by decide)
  have _hAr := hS'.integrable_norm_pow (p := 2) (by decide)
  have tail := integrable_and_integral_norm_le_mul_sqrt_mass hδ.le hm.restrict hR' hS' hj
  have hc := tail.1
  have _hn := hc.norm
  have hcBound := tail.2
  have hbound : ‖∫ r in (D n)ᶜ, K u r ∂μ‖ ≤ δ * B :=
    (norm_integral_le_integral_norm _).trans (hcBound.trans
      (mul_le_mul_of_nonneg_left
        ((mul_le_mul (sqrt_mass_restrict_le hR _) (sqrt_mass_restrict_le hS _)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hmass) hδ.le))
  rw [dist_zero_right, ← integral_add_compl (hD n) hi']
  apply (norm_add_le _ _).trans_lt
  rw [dist_zero_right] at hsmall
  have heq : δ * (B + 1) = ε / 2 := div_mul_cancel₀ _ (by linarith : B + 1 ≠ 0)
  have hlt : δ * B < ε / 2 := by
    rw [← heq]
    exact mul_lt_mul_of_pos_left (lt_add_one _) hδ
  exact (add_lt_add hsmall (hbound.trans_lt hlt)).trans_eq (add_halves ε)

end MeasureTheory
