import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite scalar conductivity evaluation tables

This module is the conductivity-specific adapter downstream of the generic finite Lehmann response
boundary. It owns the representation-independent scalar calculation boundary for finite electrical
conductivity. Once an operator-level response theorem has supplied finite Lehmann data and the
scalar expectation of any explicit observable/contact variation, evaluation requires only

```text
Eₙ, pₙ, Aₘₙ, Bₘₙ, ⟨C⟩,
```

plus the positive physical volume, driving frequency, switching rate, and `ℏ`.

`FiniteConductivityTable` therefore extends the generic finite Lehmann calculation boundary with one
scalar contact value. `finiteConductivityTableValue` evaluates that data using the canonical
finite-volume electric-field normalization from `Transport.Core.ConductivityNormalization`.

Unlike the generic finite Lehmann evaluator, this adapter intentionally depends on the electrical-
conductivity contact term and positive-volume vector-potential-to-electric-field normalization.
It remains independent of particle statistics, Fock-space realization, lattice geometry, Peierls
currents, and any concrete model. The operator-to-scalar adapter for a supplied eigenbasis and
response channel is owned by `Transport.FiniteConductivityTable.Eigenbasis`.
-/

namespace QuantumTheory
namespace Transport

open LinearResponse Filter Topology

noncomputable section

/-- Scalar data sufficient to evaluate a finite electrical conductivity once an operator-level
response theorem has supplied the measured/source Lehmann data and explicit contact variation. -/
structure FiniteConductivityTable (ι : Type*) where
  /-- Finite spectral measured/source Lehmann data. -/
  lehmann : FiniteLehmannTable ι
  /-- Scalar expectation of the explicit observable/contact variation. -/
  contact : ℂ

/-- Evaluate finite electrical conductivity from a scalar Lehmann table and contact value.

For `J = -∂H/∂A`, the contact is `⟨-∂²H/∂A²⟩` (Benfatto et al.,
arXiv:cond-mat/0407443, Eqs. (2.8)–(2.11)). The table does not impose this coupling. -/
noncomputable def finiteConductivityTableValue
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume)
    (hbar omega eta : ℝ) (table : FiniteConductivityTable ι) : ℂ :=
  (finiteLehmannTableResponse hbar omega eta table.lehmann + table.contact) *
    finiteVolumeConductivityNormalization volume omega eta

/-- Separate the regular Kubo–Greenwood-type sum, the zero-gap pole and the
static residual. The first term has an unshifted gap and a shifted gap.
The pole uses the sum of *all* equal-energy numerators, not an intraband
occupation derivative (compare Calderín et al., arXiv:1707.08437, Eq. (2)
and §2.2.1). Cancellation of the contact against the static response is an
independent coupling condition. No thermodynamic or DC limit is taken. -/
theorem finiteConductivityTableValue_eq_subtractedLehmann
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume) (hbar ω η : ℝ) (table : FiniteConductivityTable ι)
    (hhbar : 0 < hbar) (hη : 0 < η) :
    finiteConductivityTableValue volume hbar ω η table =
      (∑ mn : ι × ι,
        Complex.I * (hbar : ℂ) *
          ((table.lehmann.probability mn.2 - table.lehmann.probability mn.1 : ℝ) : ℂ) *
          table.lehmann.matrixA mn.1 mn.2 * table.lehmann.matrixB mn.2 mn.1 /
          ((((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ)) *
            (((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ) +
              (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) /
        (volume.volume : ℂ) +
      (table.lehmann.residueAt 0 /
          ((hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) +
        (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact)) *
        finiteVolumeConductivityNormalization volume ω η := by
  have hq := (mul_ne_zero_iff.mp
    (finiteVolumeConductivityDenominator_ne_zero volume ω η (Or.inr hη.ne'))).2
  have hsub := finiteLehmannTableResponse_sub_static hbar ω η table.lehmann hhbar hη
  rw [finiteConductivityTableValue, sub_eq_iff_eq_add.mp hsub,
    ← adiabaticElectricFieldFactor, add_assoc, add_assoc, add_mul,
    finiteVolumeConductivityNormalization,
    ← div_eq_mul_inv, mul_comm (adiabaticElectricFieldFactor ω η), mul_div_mul_right _ _ hq]
  simp only [FiniteLehmannTable.transitionNumerator, mul_assoc]

/-- Real regular interband DC spectral coefficient, with the physical volume
and current-vertex normalization. Equal-energy pairs contribute zero by
totalized division; this definition alone does not assert a conductivity limit. -/
def finiteLehmannDCSpectralCoefficient
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar : ℝ)
    (table : FiniteLehmannTable ι) : ℝ :=
  hbar / volume.volume * ∑ mn : ι × ι,
    (table.probability mn.1 - table.probability mn.2) *
      (table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1).im /
        (table.energy mn.1 - table.energy mn.2) ^ 2

private theorem tendsto_regularLehmannPair_zero_rate (d hbar : ℝ) (N : ℂ) :
    Tendsto (fun η : ℝ => N / ((d : ℂ) * ((d : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (N / (d : ℂ) ^ 2)) := by
  by_cases hz : d = 0
  · simp [hz]
  · have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hz
    have hcontinuous : ContinuousAt
        (fun η : ℝ => (d : ℂ) * ((d : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))) 0 := by
      fun_prop
    have hden : (d : ℂ) * ((d : ℂ) + Complex.I * ((hbar : ℂ) * ((0 : ℝ) : ℂ))) ≠ 0 := by
      simpa using mul_ne_zero hd hd
    have hcN : ContinuousAt (fun _ : ℝ => N) 0 := continuousAt_const
    have hc := hcN.div hcontinuous hden
    change ContinuousAt (fun η : ℝ => N /
      ((d : ℂ) * ((d : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) 0 at hc
    simpa only [Complex.ofReal_zero, mul_zero, add_zero, pow_two] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))

/-- At zero driving frequency the real finite conductivity has a clean
zero-switching-rate limit if the zero-gap residue and the total static
contact residual vanish. This is a finite spectrum result, not a
thermodynamic or weak-disorder limit. -/
theorem tendsto_finiteConductivityTableValue_re_zero_rate
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar : ℝ)
    (table : FiniteConductivityTable ι) (hhbar : 0 < hbar)
    (hresidue : table.lehmann.residueAt 0 = 0)
    (hcontact : finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact = 0) :
    Tendsto (fun η : ℝ => (finiteConductivityTableValue volume hbar 0 η table).re)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (finiteLehmannDCSpectralCoefficient volume hbar table.lehmann)) := by
  unfold finiteLehmannDCSpectralCoefficient
  let T := table.lehmann
  let d (mn : ι × ι) := T.energy mn.1 - T.energy mn.2
  let N (mn : ι × ι) := Complex.I * (hbar : ℂ) *
    ((T.probability mn.2 - T.probability mn.1 : ℝ) : ℂ) *
    T.matrixA mn.1 mn.2 * T.matrixB mn.2 mn.1
  have hlim : Tendsto (fun η : ℝ => ∑ mn : ι × ι,
      N mn / ((d mn : ℂ) * ((d mn : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ mn, N mn / (d mn : ℂ) ^ 2)) := by
    apply tendsto_finsetSum
    intro mn _
    exact tendsto_regularLehmannPair_zero_rate (d mn) hbar (N mn)
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp
    (hlim.div_const (volume.volume : ℂ))
  have heq :
      ((∑ mn : ι × ι, N mn / (d mn : ℂ) ^ 2) / (volume.volume : ℂ)).re =
        hbar / volume.volume * ∑ mn : ι × ι,
          (T.probability mn.1 - T.probability mn.2) *
            (T.matrixA mn.1 mn.2 * T.matrixB mn.2 mn.1).im / d mn ^ 2 := by
    rw [Complex.div_ofReal_re]
    change Complex.reCLM (∑ mn : ι × ι, N mn / (d mn : ℂ) ^ 2) / volume.volume = _
    rw [map_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mn _
    rw [← Complex.ofReal_pow]
    change (N mn / ((d mn ^ 2 : ℝ) : ℂ)).re / volume.volume = _
    rw [Complex.div_ofReal_re]
    simp only [N, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [heq] at hreal
  apply hreal.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)] with η hη
  rw [finiteConductivityTableValue_eq_subtractedLehmann volume hbar 0 η table hhbar hη,
    hresidue, hcontact]
  simp only [zero_div, add_zero, zero_mul, Complex.ofReal_zero, mul_zero]
  rfl

end
end Transport
end QuantumTheory
