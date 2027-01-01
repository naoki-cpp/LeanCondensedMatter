import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite scalar Lehmann evaluation tables

This module is the calculation boundary between the operator-level Kubo/Lehmann theorems and
small finite benchmark models.  A finite response calculation only needs the scalar spectral data

```text
Eₙ, wₙ, Aₘₙ = ⟨m|A|n⟩, Bₘₙ = ⟨m|B|n⟩.
```

`FiniteLehmannTable` stores exactly these quantities.  `finiteLehmannTableTransitionData` is the
explicit scalar adapter to the canonical `LehmannTransitionData` seam in `Lehmann/Transition.lean`; evaluation
then uses the record's fixed-rate frequency term.

The operator-to-table adapter is owned separately by `Lehmann/Eigenbasis/Table.lean`.

This layer intentionally carries no SecondQuantization or conductivity-specific data.  Contact
terms and finite-volume electric-field normalization belong to the downstream transport wrapper.
-/

namespace QuantumTheory
namespace LinearResponse

open Filter Topology

noncomputable section

/-- Scalar data sufficient to evaluate a finite eigenbasis Lehmann response.

`matrixA m n` and `matrixB m n` represent `⟨m|A|n⟩` and `⟨m|B|n⟩`, respectively. -/
structure FiniteLehmannTable (ι : Type*) where
  /-- Energy eigenvalue `Eₙ` associated with each finite spectral index. -/
  energy : ι → ℝ
  /-- Diagonal spectral weight: a many-body state probability, or a mean mode
  occupation after reduction to one-particle data. No normalization is imposed here. -/
  probability : ι → ℝ
  /-- Matrix element table `Aₘₙ = ⟨m|A|n⟩` for the measured observable. -/
  matrixA : ι → ι → ℂ
  /-- Matrix element table `Bₘₙ = ⟨m|B|n⟩` for the source-coupling observable. -/
  matrixB : ι → ι → ℂ

/-- Adapt one scalar-table ordered pair to the canonical Lehmann transition data. -/
noncomputable def finiteLehmannTableTransitionData
    {ι : Type*} (hbar : ℝ) [NeZero hbar] (table : FiniteLehmannTable ι)
    (mn : ι × ι) : LehmannTransitionData hbar :=
  orderedLehmannTransitionData hbar
    (table.energy mn.1) (table.energy mn.2)
    (table.probability mn.1) (table.probability mn.2)
    (table.matrixA mn.1 mn.2) (table.matrixB mn.2 mn.1)

@[simp]
theorem finiteLehmannTableTransitionData_energyGap
    {ι : Type*} (hbar : ℝ) [NeZero hbar] (table : FiniteLehmannTable ι) (mn : ι × ι) :
    (finiteLehmannTableTransitionData hbar table mn).energyGap =
      orderedLehmannEnergyGap (table.energy mn.1) (table.energy mn.2) := rfl

/-- Diagonal transitions vanish already at the scalar-table level. -/
@[simp]
theorem finiteLehmannTableTransitionData_weight_diag
    {ι : Type*} (hbar : ℝ) [NeZero hbar] (table : FiniteLehmannTable ι) (i : ι) :
    (finiteLehmannTableTransitionData hbar table (i, i)).weight = 0 := by
  simp [finiteLehmannTableTransitionData]

/-- Fixed-rate finite Lehmann response evaluated from scalar spectral data. -/
noncomputable def finiteLehmannTableResponse
    {ι : Type*} [Fintype ι]
    (hbar omega eta : ℝ) [hscale : NeZero hbar] (table : FiniteLehmannTable ι) : ℂ :=
  ∑ mn : ι × ι,
    (finiteLehmannTableTransitionData hbar table mn).frequencyTerm omega eta

/-- Ordered Lehmann numerator in energy units. Relative to Rostami et al.,
arXiv:2102.04425, Eqs. (5), (7), (39)–(41), the source `−F B` reverses the sign. -/
def FiniteLehmannTable.transitionNumerator {ι : Type*} (table : FiniteLehmannTable ι)
    (m n : ι) : ℂ :=
  ((table.probability n - table.probability m : ℝ) : ℂ) * table.matrixA m n * table.matrixB n m

/-- Constant Laurent coefficient of the finite response at each energy.
At a pole this excludes the resonant sector and does not assert a limit exists. -/
noncomputable def finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (z : ℂ) : ℂ :=
  ∑ mn : ι × ι, Complex.simplePoleFinitePart (table.transitionNumerator mn.1 mn.2)
    (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z)

open Bornology in
/-- After subtracting the leading spectral weight, the next coefficient
is the signed first moment. The limit allows every complex direction. -/
theorem tendsto_finiteLehmannTable_firstMoment {ι : Type*} [Fintype ι]
    (t : FiniteLehmannTable ι) :
    Tendsto (fun z : ℂ => z * ((∑ mn : ι × ι, t.transitionNumerator mn.1 mn.2) -
      z * finiteLehmannTableComplexEnergyResponse t z)) (cobounded ℂ)
      (𝓝 (∑ mn : ι × ι, ((t.energy mn.1 - t.energy mn.2 : ℝ) : ℂ) *
        t.transitionNumerator mn.1 mn.2)) := by
  simp only [finiteLehmannTableComplexEnergyResponse, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine tendsto_finsetSum _ fun mn _ => ?_
  let a := t.transitionNumerator mn.1 mn.2
  let d : ℂ := ↑(t.energy mn.1 - t.energy mn.2)
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually
    (eventually_gt_atTop (‖-(d ^ 2 * a)‖ / δ + ‖d‖))] with z hz
  have h : ‖-(d ^ 2 * a)‖ / δ < ‖d + z‖ := by
    apply (lt_sub_iff_add_lt.mpr hz).trans_le
    simpa only [sub_neg_eq_add, norm_neg, add_comm] using norm_sub_norm_le z (-d)
  have hd := (div_nonneg (norm_nonneg _) hδ.le).trans_lt h
  change dist (z * (a - z * Complex.simplePoleFinitePart a (d + z))) (d * a) < δ
  have hn := norm_pos_iff.mp hd
  rw [dist_eq_norm, Complex.simplePoleFinitePart_eq_div _ _ hn,
    show z * (a - z * (a / (d + z))) - d * a = -(d ^ 2 * a) / (d + z) by
      field_simp
      ring, norm_div, div_lt_iff₀ hd, mul_comm δ]
  exact (div_lt_iff₀ hδ).mp h

/-- Opposite momentum shifts turn the spectral moment into a band second
difference for arbitrary weights, including unnormalized occupations. -/
theorem FiniteLehmannTable.firstMoment_densityShift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : FiniteLehmannTable ι) (σ : Equiv.Perm ι)
    (hA : ∀ i j, t.matrixA i j = if i = σ j then 1 else 0)
    (hB : ∀ j, t.matrixB j (σ j) = 1) :
    (∑ mn : ι × ι, ((t.energy mn.1 - t.energy mn.2 : ℝ) : ℂ) *
      t.transitionNumerator mn.1 mn.2) =
      ((∑ j, t.probability j *
        (t.energy (σ j) + t.energy (σ.symm j) - 2 * t.energy j) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  let E := t.energy
  let p := t.probability
  trans ((∑ j, (E (σ j) - E j) * (p j - p (σ j)) : ℝ) : ℂ)
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (σ j)]
    · simp [FiniteLehmannTable.transitionNumerator, hA, hB, E, p]
    · intro i _ hi
      simp [FiniteLehmannTable.transitionNumerator, hA, hi]
    · simp
  apply congrArg Complex.ofReal
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [← Equiv.sum_comp σ.symm (fun j => (E (σ j) - E j) * p (σ j))]
  simp only [Equiv.apply_symm_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp [E, p]
  ring

/-- The ordinary fraction expansion holds off the transition spectrum. -/
theorem finiteLehmannTableComplexEnergyResponse_eq_sum
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (z : ℂ)
    (hz : ∀ i j, ((table.energy i - table.energy j : ℝ) : ℂ) + z ≠ 0) :
    finiteLehmannTableComplexEnergyResponse table z =
      ∑ mn : ι × ι, table.transitionNumerator mn.1 mn.2 /
        (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z) := by
  unfold finiteLehmannTableComplexEnergyResponse
  exact Finset.sum_congr rfl fun mn _ => Complex.simplePoleFinitePart_eq_div _ _ (hz mn.1 mn.2)

private theorem im_le_norm_gap_add (d : ℝ) {z : ℂ} (hz : 0 < z.im) :
    z.im ≤ ‖(d : ℂ) + z‖ := by
  simpa only [Complex.add_im, Complex.ofReal_im, zero_add, abs_of_pos hz] using
    Complex.abs_im_le_norm ((d : ℂ) + z)

/-- The dispersive finite response tends to zero at large positive imaginary energy:
the finite spectral weight gives an explicit bound even with degenerate gaps. -/
theorem norm_finiteLehmannTableComplexEnergyResponse_le
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) {z : ℂ} (hz : 0 < z.im) :
    ‖finiteLehmannTableComplexEnergyResponse table z‖ ≤
      (∑ mn : ι × ι, ‖table.transitionNumerator mn.1 mn.2‖) / z.im := by
  rw [finiteLehmannTableComplexEnergyResponse_eq_sum table z
    (fun _ _ => norm_pos_iff.mp (hz.trans_le (im_le_norm_gap_add _ hz))), Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun mn _ => ?_)
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hz (im_le_norm_gap_add _ hz)

/-- After multiplying by complex energy, the leading coefficient is the signed total
transition weight. The remainder is bounded by the first absolute gap moment divided
by the imaginary energy. This is not a zero-regulator or thermodynamic estimate. -/
theorem norm_mul_finiteLehmannTableComplexEnergyResponse_sub_sum_le
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) {z : ℂ} (hz : 0 < z.im) :
    ‖z * finiteLehmannTableComplexEnergyResponse table z -
      (∑ mn : ι × ι, table.transitionNumerator mn.1 mn.2)‖ ≤
      (∑ mn : ι × ι, ‖table.transitionNumerator mn.1 mn.2‖ *
        |table.energy mn.1 - table.energy mn.2|) / z.im := by
  rw [finiteLehmannTableComplexEnergyResponse_eq_sum table z
    (fun _ _ => norm_pos_iff.mp (hz.trans_le (im_le_norm_gap_add _ hz))), Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun mn _ => ?_)
  let a := table.transitionNumerator mn.1 mn.2
  let d := table.energy mn.1 - table.energy mn.2
  have h : (d : ℂ) + z ≠ 0 := norm_pos_iff.mp (hz.trans_le (im_le_norm_gap_add d hz))
  change ‖z * (a / ((d : ℂ) + z)) - a‖ ≤ ‖a‖ * |d| / z.im
  have he : z * (a / ((d : ℂ) + z)) - a = -(a * (d : ℂ)) / ((d : ℂ) + z) := by
    field_simp
    ring
  rw [he, norm_div, norm_neg, norm_mul, Complex.norm_real]
  exact div_le_div_of_nonneg_left (mul_nonneg (norm_nonneg _) (abs_nonneg _)) hz
    (im_le_norm_gap_add d hz)

/-- The fixed-rate evaluation is the complex-energy response at
`z = ℏω + iℏη`. No positive-rate assumption is needed for this algebraic identity. -/
theorem finiteLehmannTableResponse_eq_complexEnergyResponse
    {ι : Type*} [Fintype ι] (hbar ω η : ℝ) (table : FiniteLehmannTable ι)
    (hhbar : hbar ≠ 0) :
    finiteLehmannTableResponse hbar ω η (hscale := ⟨hhbar⟩) table =
      finiteLehmannTableComplexEnergyResponse table
        ((hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) := by
  letI : NeZero hbar := ⟨hhbar⟩
  unfold finiteLehmannTableResponse finiteLehmannTableComplexEnergyResponse
  apply Finset.sum_congr rfl
  intro mn _
  rw [finiteLehmannTableTransitionData,
    orderedLehmannTransitionData_frequencyTerm_eq_energy _ _ _ _ _ _ _ _ _,
    add_assoc, FiniteLehmannTable.transitionNumerator]

/-- Residue obtained by summing all transitions with a pole at the same complex energy.
For nonreal energy the sum is empty because energy gaps are real. -/
def FiniteLehmannTable.residueAt {ι : Type*} [Fintype ι]
    (table : FiniteLehmannTable ι) (z : ℂ) : ℂ :=
  ∑ mn : ι × ι with ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z = 0,
    table.transitionNumerator mn.1 mn.2

/-- The zero-gap Lehmann residue vanishes when the spectral weight is constant
on each eigenspace. This does not determine a static contact term. -/
theorem FiniteLehmannTable.residueAt_zero_of_equalEnergy
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι)
    (h : ∀ i j, table.energy i = table.energy j → table.probability i = table.probability j) :
    table.residueAt 0 = 0 := by
  unfold FiniteLehmannTable.residueAt
  refine Finset.sum_eq_zero fun (i, j) hij => ?_
  have he : table.energy i = table.energy j := by
    simpa [sub_eq_zero] using (Finset.mem_filter.mp hij).2
  simp [FiniteLehmannTable.transitionNumerator, h i j he]

/-- Separate the common principal part, taking its constant coefficient at the pole. -/
theorem finiteLehmannTableComplexEnergyResponse_decompose
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (pole z : ℂ) :
    finiteLehmannTableComplexEnergyResponse table z =
      (∑ mn : ι × ι with ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + pole ≠ 0,
        Complex.simplePoleFinitePart (table.transitionNumerator mn.1 mn.2)
          (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z)) +
        Complex.simplePoleFinitePart (table.residueAt pole) (z - pole) := by
  unfold finiteLehmannTableComplexEnergyResponse FiniteLehmannTable.residueAt
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun mn : ι × ι => ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + pole ≠ 0)]
  have hsum (s : Finset (ι × ι)) :
      Complex.simplePoleFinitePart (∑ mn ∈ s, table.transitionNumerator mn.1 mn.2) (z - pole) =
        ∑ mn ∈ s, Complex.simplePoleFinitePart (table.transitionNumerator mn.1 mn.2) (z - pole) := by
    by_cases h : z - pole = 0
    · simp [h]
    · simp only [Complex.simplePoleFinitePart_eq_div _ _ h, Finset.sum_div]
  rw [hsum]
  simp only [ne_eq, not_not]
  congr 1
  apply Finset.sum_congr rfl
  intro mn hm
  have hd := (Finset.mem_filter.mp hm).2
  rw [eq_neg_of_add_eq_zero_left hd, sub_eq_add_neg, add_comm z]

private theorem finiteLehmannTableComplexEnergyResponse_eq_regular_part_of_residueAt_eq_zero
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) {pole : ℂ}
    (h : table.residueAt pole = 0) :
    finiteLehmannTableComplexEnergyResponse table = fun z =>
      ∑ mn : ι × ι with ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + pole ≠ 0,
        Complex.simplePoleFinitePart (table.transitionNumerator mn.1 mn.2)
          (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z) := by
  funext z
  rw [finiteLehmannTableComplexEnergyResponse_decompose table pole z, h, Complex.simplePoleFinitePart_zero, add_zero]

/-- The finite Lehmann response is analytic at a point exactly when the transitions
resonant there have zero total residue. Individual numerators need not vanish. -/
theorem analyticAt_finiteLehmannTableComplexEnergyResponse_iff_residueAt_eq_zero
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (pole : ℂ) :
    AnalyticAt ℂ (finiteLehmannTableComplexEnergyResponse table) pole ↔
      table.residueAt pole = 0 := by
  let R : ℂ → ℂ := fun z => ∑ mn : ι × ι with
      ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + pole ≠ 0,
      Complex.simplePoleFinitePart (table.transitionNumerator mn.1 mn.2)
        (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z)
  have hR : AnalyticAt ℂ R pole := by
    apply Finset.analyticAt_fun_sum
    intro mn hm
    have hn := (Finset.mem_filter.mp hm).2
    have ha : AnalyticAt ℂ (fun z : ℂ =>
        ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z) pole :=
      analyticAt_const.fun_add analyticAt_id
    refine ((analyticAt_const (v := table.transitionNumerator mn.1 mn.2)).div ha hn).congr ?_
    filter_upwards [ha.continuousAt.eventually_ne hn] with z hz
    exact (Complex.simplePoleFinitePart_eq_div _ _ hz).symm
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hcont : ContinuousAt (fun z => (z - pole) *
        (finiteLehmannTableComplexEnergyResponse table z - R z)) pole :=
      (continuousAt_id.sub continuousAt_const).mul
        (h.continuousAt.sub hR.continuousAt)
    have hzero := hcont.continuousWithinAt (s := {pole}ᶜ).tendsto
    have heq : (fun z => (z - pole) * (finiteLehmannTableComplexEnergyResponse table z - R z)) =ᶠ[𝓝[≠] pole]
        fun _ => table.residueAt pole := by
      filter_upwards [self_mem_nhdsWithin (a := pole) (s := {pole}ᶜ)] with z hz
      rw [finiteLehmannTableComplexEnergyResponse_decompose table pole z]
      have hn : z - pole ≠ 0 := sub_ne_zero.mpr hz
      change (z - pole) * (R z + Complex.simplePoleFinitePart (table.residueAt pole) (z - pole) - R z) = _
      rw [add_sub_cancel_left, Complex.simplePoleFinitePart_eq_div _ _ hn, mul_div_cancel₀ _ hn]
    exact tendsto_nhds_unique tendsto_const_nhds
      (by simpa only [sub_self, zero_mul] using hzero.congr' heq)
  · rw [finiteLehmannTableComplexEnergyResponse_eq_regular_part_of_residueAt_eq_zero table h]
    exact hR

/-- All finite Lehmann response tables are holomorphic on the open upper half-plane. -/
theorem analyticOnNhd_finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) :
    AnalyticOnNhd ℂ (finiteLehmannTableComplexEnergyResponse table) {z : ℂ | 0 < z.im} := by
  intro z hz
  rw [analyticAt_finiteLehmannTableComplexEnergyResponse_iff_residueAt_eq_zero,
    FiniteLehmannTable.residueAt]
  apply Finset.sum_eq_zero
  exact fun mn hm =>
    ((ne_of_gt hz) (by simpa using congrArg Complex.im (Finset.mem_filter.mp hm).2)).elim

/-- Nonresonant transitions determine the derivative once the common residue vanishes. -/
theorem hasDerivAt_finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (z : ℂ)
    (hregular : table.residueAt z = 0) :
    HasDerivAt (finiteLehmannTableComplexEnergyResponse table)
      (∑ mn : ι × ι with ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z ≠ 0,
        -table.transitionNumerator mn.1 mn.2 /
          ((((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z) ^ 2)) z := by
  rw [finiteLehmannTableComplexEnergyResponse_eq_regular_part_of_residueAt_eq_zero table hregular]
  apply HasDerivAt.fun_sum
  intro mn hm
  have hn := (Finset.mem_filter.mp hm).2
  have ha := (hasDerivAt_id' z).const_add ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)
  have hf := (hasDerivAt_const z (table.transitionNumerator mn.1 mn.2)).div ha hn
  simp only [zero_mul, mul_one, zero_sub] at hf
  apply hf.congr_of_eventuallyEq
  filter_upwards [ha.continuousAt.eventually_ne hn] with w hw
  exact Complex.simplePoleFinitePart_eq_div _ _ hw

/-- Constant Laurent coefficient at zero, excluding the entire zero-gap sector. -/
def FiniteLehmannTable.regularStatic {ι : Type*} [Fintype ι]
    (table : FiniteLehmannTable ι) : ℂ :=
  ∑ mn : ι × ι, Complex.simplePoleFinitePart (table.transitionNumerator mn.1 mn.2)
    ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)

/-- The static finite part excludes the full zero-gap block, even for nonzero residue. -/
theorem finiteLehmannTableResponse_eq_regularStatic {ι : Type*} [Fintype ι]
    (hbar : ℝ) (table : FiniteLehmannTable ι) (hhbar : hbar ≠ 0) :
    finiteLehmannTableResponse hbar 0 0 (hscale := ⟨hhbar⟩) table = table.regularStatic := by
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ hhbar]
  simp only [FiniteLehmannTable.regularStatic, finiteLehmannTableComplexEnergyResponse,
    Complex.ofReal_zero, mul_zero, add_zero]

/-- Exact static subtraction for any finite measured/source Lehmann table.
For a source with time profile `exp ((η - iω)t)`, the factor `iω - η`
is minus the source's time-derivative rate. Its coefficient comes only
from transitions with a nonzero energy gap.
The regular part excludes the zero-energy pole. Its residue
vanishes for Gibbs weights (Watzenböck et al., arXiv:2112.02903, Eqs. (9)–(11)),
but need not vanish for an arbitrary diagonal ensemble. No DC limit is taken.
-/
theorem finiteLehmannTableResponse_sub_static
    {ι : Type*} [Fintype ι]
    (hbar ω η : ℝ) (table : FiniteLehmannTable ι)
    (hhbar : 0 < hbar) (hη : 0 < η) :
    finiteLehmannTableResponse hbar ω η (hscale := ⟨hhbar.ne'⟩) table -
      table.regularStatic =
      (-(η : ℂ) + Complex.I * (ω : ℂ)) *
        (∑ mn : ι × ι, if hg : table.energy mn.1 = table.energy mn.2 then 0 else
          have _hd := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hg)
          Complex.I * (hbar : ℂ) * table.transitionNumerator mn.1 mn.2 /
            ((((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)) *
              (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) +
                (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) +
        table.residueAt 0 / ((hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) := by
  rw [finiteLehmannTableResponse_eq_complexEnergyResponse _ _ _ _ hhbar.ne']
  rw [finiteLehmannTableComplexEnergyResponse_eq_sum _ _ (by
    intro i j he
    apply mul_ne_zero hhbar.ne' hη.ne'
    simpa using congrArg Complex.im he)]
  unfold FiniteLehmannTable.regularStatic
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, FiniteLehmannTable.residueAt]
  simp only [add_zero, Complex.ofReal_eq_zero, sub_eq_zero]
  rw [Finset.sum_filter, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro mn _
  by_cases h : table.energy mn.1 = table.energy mn.2
  · simp only [dite_eq_left h, ite_eq_left h, mul_zero, zero_add]
    simp only [h, sub_self, Complex.ofReal_zero, zero_add, Complex.simplePoleFinitePart_at_zero, sub_zero]
  · have hd' := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr h)
    simp only [dite_eq_right h, ite_eq_right h, zero_div, add_zero, Complex.simplePoleFinitePart_eq_div _ _ hd']
    let d : ℂ := ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)
    let z : ℂ := (hbar : ℂ) * ω + Complex.I * ((hbar : ℂ) * η)
    have hd : d ≠ 0 := by simpa [d, sub_eq_zero] using h
    have hz : d + z ≠ 0 := by
      intro heq
      apply mul_ne_zero hhbar.ne' hη.ne'
      simpa [d, z] using congrArg Complex.im heq
    have hfactor : -z = (-(η : ℂ) + Complex.I * (ω : ℂ)) * (Complex.I * (hbar : ℂ)) := by
      dsimp only [z]
      rw [add_mul, mul_mul_mul_comm Complex.I (ω : ℂ) Complex.I (hbar : ℂ),
        Complex.I_mul_I]
      ring
    simp only [add_assoc]
    rw [div_sub_div _ _ hz hd, mul_comm (d + z) d, mul_comm (d + z),
      ← mul_sub, sub_add_cancel_left, hfactor, ← mul_div_assoc]
    apply congrArg (fun a : ℂ => a / (d * (d + z)))
    ac_rfl

end
end LinearResponse
end QuantumTheory
