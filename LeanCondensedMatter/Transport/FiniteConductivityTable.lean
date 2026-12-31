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

For `J = -∂H/∂A`, the contact is `⟨-∂²H/∂A²⟩`; see
[Benfatto et al., Eqs. (2.8)–(2.11)](https://arxiv.org/pdf/cond-mat/0407443#page=4).
The table does not impose this coupling. -/
noncomputable def finiteConductivityTableValue
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume)
    (hbar omega eta : ℝ) [hscale : NeZero hbar]
    (hrate : omega ≠ 0 ∨ eta ≠ 0) (table : FiniteConductivityTable ι) : ℂ :=
  finiteVolumeConductivityFromVectorPotential volume omega eta hrate
    (finiteLehmannTableResponse hbar omega eta table.lehmann + table.contact)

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
    finiteConductivityTableValue volume hbar (hscale := ⟨hhbar.ne'⟩) ω η (Or.inr hη.ne') table =
      (∑ mn : ι × ι,
        if hg : table.lehmann.energy mn.1 = table.lehmann.energy mn.2 then 0 else
        have _hd := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hg)
        Complex.I * (hbar : ℂ) * table.lehmann.transitionNumerator mn.1 mn.2 /
          ((((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ)) *
            (((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ) +
              (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) /
        (volume.volume : ℂ) +
      (table.lehmann.residueAt 0 /
          ((hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) +
        (table.lehmann.regularStatic + table.contact)) *
        finiteVolumeConductivityNormalization volume ω η (Or.inr hη.ne') := by
  rw [finiteConductivityTableValue, finiteVolumeConductivityFromVectorPotential,
    sub_eq_iff_eq_add.mp (finiteLehmannTableResponse_sub_static hbar ω η table.lehmann hhbar hη),
    ← adiabaticElectricFieldFactor, add_assoc, add_assoc, add_mul,
    finiteVolumeConductivityNormalization_cancel_factor volume ω η (Or.inr hη.ne')]

/-- Real regular interband DC spectral coefficient, with the physical volume
and current-vertex normalization. Equal-energy pairs are excluded explicitly.
This definition alone does not assert a conductivity limit. -/
def finiteLehmannDCSpectralCoefficient
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar : ℝ)
    (table : FiniteLehmannTable ι) : ℝ :=
  hbar / volume.volume * ∑ mn : ι × ι, if table.energy mn.1 = table.energy mn.2 then 0 else
    (table.probability mn.1 - table.probability mn.2) *
      (table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1).im /
        (table.energy mn.1 - table.energy mn.2) ^ 2

private theorem tendsto_regularLehmannPair_zero_rate (d hbar : ℝ) (N : ℂ) (hz : d ≠ 0) :
    Tendsto (fun η : ℝ => N / ((d : ℂ) * ((d : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (N / (d : ℂ) ^ 2)) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hz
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

private noncomputable def finiteConductivityTableRegularDC
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar η : ℝ)
    (T : FiniteLehmannTable ι) : ℝ :=
  ((∑ mn : ι × ι, if T.energy mn.1 = T.energy mn.2 then 0 else
    Complex.I * (hbar : ℂ) * T.transitionNumerator mn.1 mn.2 /
      ((((T.energy mn.1 - T.energy mn.2 : ℝ) : ℂ)) *
        (((T.energy mn.1 - T.energy mn.2 : ℝ) : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) /
    (volume.volume : ℂ)).re

private theorem tendsto_finiteConductivityTableRegularDC
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar : ℝ)
    (T : FiniteLehmannTable ι) :
    Tendsto (fun η : ℝ => finiteConductivityTableRegularDC volume hbar η T)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (finiteLehmannDCSpectralCoefficient volume hbar T)) := by
  unfold finiteLehmannDCSpectralCoefficient
  let d (mn : ι × ι) := T.energy mn.1 - T.energy mn.2
  have _hd (mn : ι × ι) (h : T.energy mn.1 ≠ T.energy mn.2) : d mn ≠ 0 :=
    sub_ne_zero.mpr h
  have _hden (mn : ι × ι) (η : ℝ) (h : T.energy mn.1 ≠ T.energy mn.2) :
      (d mn : ℂ) * ((d mn : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) ≠ 0 := by
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (_hd mn h)) ?_
    intro he
    exact _hd mn h (by simpa using congrArg Complex.re he)
  let N (mn : ι × ι) := Complex.I * (hbar : ℂ) * T.transitionNumerator mn.1 mn.2
  have hlim : Tendsto (fun η : ℝ => ∑ mn : ι × ι, if T.energy mn.1 = T.energy mn.2 then 0 else
      N mn / ((d mn : ℂ) * ((d mn : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∑ mn : ι × ι, if T.energy mn.1 = T.energy mn.2 then 0 else N mn / (d mn : ℂ) ^ 2)) := by
    apply tendsto_finsetSum
    intro mn _
    by_cases he : T.energy mn.1 = T.energy mn.2
    · rw [ite_eq_left he]
      refine tendsto_const_nhds.congr' ?_
      exact Filter.Eventually.of_forall fun _ => (ite_eq_left he).symm
    · rw [ite_eq_right he]
      have _hn := _hden mn
      refine (tendsto_regularLehmannPair_zero_rate (d mn) hbar (N mn) (sub_ne_zero.mpr he)).congr' ?_
      exact Filter.Eventually.of_forall fun _ => (ite_eq_right he).symm
  have hreal := Complex.continuous_re.continuousAt.tendsto.comp
    (hlim.div_const (volume.volume : ℂ))
  have heq :
      ((∑ mn : ι × ι, if T.energy mn.1 = T.energy mn.2 then 0 else N mn / (d mn : ℂ) ^ 2) / (volume.volume : ℂ)).re =
        hbar / volume.volume * ∑ mn : ι × ι, if T.energy mn.1 = T.energy mn.2 then 0 else
          (T.probability mn.1 - T.probability mn.2) *
            (T.matrixA mn.1 mn.2 * T.matrixB mn.2 mn.1).im / d mn ^ 2 := by
    rw [Complex.div_ofReal_re]
    change Complex.reCLM (∑ mn : ι × ι, if T.energy mn.1 = T.energy mn.2 then 0 else N mn / (d mn : ℂ) ^ 2) / volume.volume = _
    rw [map_sum, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mn _
    by_cases he : T.energy mn.1 = T.energy mn.2
    · simp [he]
    simp only [ite_eq_right he]
    rw [← Complex.ofReal_pow]
    change (N mn / ((d mn ^ 2 : ℝ) : ℂ)).re / volume.volume = _
    rw [Complex.div_ofReal_re]
    simp only [N, FiniteLehmannTable.transitionNumerator, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simp only [div_eq_mul_inv]
    generalize (d mn ^ 2)⁻¹ = w
    ring
  rw [heq] at hreal
  simpa only [finiteConductivityTableRegularDC, N, d, Function.comp_def] using hreal

private theorem finiteConductivityTableValue_re_zero_frequency
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar η : ℝ)
    (table : FiniteConductivityTable ι) (hhbar : 0 < hbar) (hη : 0 < η) :
    (finiteConductivityTableValue volume hbar (hscale := ⟨hhbar.ne'⟩) 0 η (Or.inr hη.ne') table).re =
      finiteConductivityTableRegularDC volume hbar η table.lehmann -
        ((table.lehmann.residueAt 0).im / (volume.volume * hbar)) / η ^ 2 -
        (table.lehmann.regularStatic + table.contact).re / volume.volume / η := by
  rw [finiteConductivityTableValue_eq_subtractedLehmann volume hbar 0 η table hhbar hη]
  let R := table.lehmann.residueAt 0
  let C := table.lehmann.regularStatic + table.contact
  have hs :
      (R / (Complex.I * ((hbar : ℂ) * (η : ℂ))) + C) *
          ((volume.volume : ℂ) * (-(η : ℂ)))⁻¹ =
        (Complex.I * R) / ((volume.volume * hbar * η ^ 2 : ℝ) : ℂ) -
          C / ((volume.volume * η : ℝ) : ℂ) := by
    simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I, inv_neg, add_mul,
      Complex.ofReal_mul, pow_two, mul_neg, neg_mul]
    ring
  simp only [Complex.ofReal_zero, mul_zero, zero_add, add_zero, Complex.add_re,
    finiteVolumeConductivityNormalization, adiabaticElectricFieldFactor]
  change finiteConductivityTableRegularDC volume hbar η table.lehmann + _ = _
  rw [hs, Complex.sub_re, Complex.div_ofReal_re, Complex.div_ofReal_re]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
    div_mul_eq_div_div, neg_div, R, C, Complex.add_re]
  ring

/-- At fixed zero driving frequency a finite real DC limit exists exactly when the
visible parts of the zero-gap and contact poles vanish. The divergent real terms are
`−Im(R)/(Vℏη²)` and `−Re(χ_reg(0)+C)/(Vη)`. Nonzero components invisible to this
projection need not cancel; no claim is made about the complex conductivity or another
frequency/rate order. Compare the normalization and separation of the regular and singular
parts in Benfatto et al., Eqs. (2.11)–(2.12). -/
theorem tendsto_finiteConductivityTableValue_re_zero_rate_iff
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar : ℝ)
    (table : FiniteConductivityTable ι) (hhbar : 0 < hbar) (result : ℝ) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (finiteConductivityTableValue volume hbar (hscale := ⟨hhbar.ne'⟩) 0 η.1
        (Or.inr (ne_of_gt η.2)) table).re)
      (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) (nhds result) ↔
      (table.lehmann.residueAt 0).im = 0 ∧
        (table.lehmann.regularStatic + table.contact).re = 0 ∧
        result = finiteLehmannDCSpectralCoefficient volume hbar table.lehmann := by
  let l := comap (Subtype.val : Set.Ioi (0 : ℝ) → ℝ) (nhdsWithin 0 (Set.Ioi 0))
  haveI : NeBot l := (nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))).comap_of_range_mem
    (by rw [Subtype.range_coe]; exact self_mem_nhdsWithin)
  let f := fun η : Set.Ioi (0 : ℝ) =>
    (finiteConductivityTableValue volume hbar (hscale := ⟨hhbar.ne'⟩) 0 η.1
      (Or.inr (ne_of_gt η.2)) table).re
  let g := fun η : Set.Ioi (0 : ℝ) => finiteConductivityTableRegularDC volume hbar η.1 table.lehmann
  let a := (table.lehmann.residueAt 0).im / (volume.volume * hbar)
  let b := (table.lehmann.regularStatic + table.contact).re / volume.volume
  have hη : Tendsto Subtype.val l (nhdsWithin 0 (Set.Ioi 0)) := tendsto_comap
  have hr : Tendsto g l (nhds (finiteLehmannDCSpectralCoefficient volume hbar table.lehmann)) :=
    (tendsto_finiteConductivityTableRegularDC volume hbar table.lehmann).comp hη
  have hη0 := hη.mono_right nhdsWithin_le_nhds
  have hformula (η : Set.Ioi (0 : ℝ)) : f η = g η - a / η.1 ^ 2 - b / η.1 :=
    finiteConductivityTableValue_re_zero_frequency _ _ _ _ hhbar η.2
  have hsuff (ha : a = 0) (hb : b = 0) :
      Tendsto f l (nhds (finiteLehmannDCSpectralCoefficient volume hbar table.lehmann)) :=
    hr.congr' (Eventually.of_forall fun η => by
      rw [hformula η, ha, hb, zero_div, zero_div, sub_zero, sub_zero])
  change Tendsto f l (nhds result) ↔ _
  constructor
  · intro hf
    have hsquared : Tendsto (fun η => a + b * η.1) l (nhds 0) := by
      have h := (hη0.pow 2).mul (hr.sub hf)
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] at h
      apply h.congr'
      filter_upwards with η
      have hpos : 0 < η.1 := η.2
      have heq := hformula η
      change η.1 ^ 2 * (g η - f η) = a + b * η.1
      rw [heq]
      field_simp [hpos.ne']
      ring
    have ha : a = 0 := by
      have h := tendsto_const_nhds (x := a) (f := l) |>.add (hη0.const_mul b)
      rw [mul_zero, add_zero] at h
      exact tendsto_nhds_unique h hsquared
    have hlinear : Tendsto (fun _ : Set.Ioi (0 : ℝ) => b) l (nhds 0) := by
      have h := hη0.mul (hr.sub hf)
      rw [zero_mul] at h
      apply h.congr'
      filter_upwards with η
      have hpos : 0 < η.1 := η.2
      have heq := hformula η
      change η.1 * (g η - f η) = b
      rw [heq, ha, zero_div, sub_zero]
      field_simp [hpos.ne']
      ring
    have hb : b = 0 := tendsto_nhds_unique tendsto_const_nhds hlinear
    refine ⟨?_, ?_, tendsto_nhds_unique hf (hsuff ha hb)⟩
    · exact (div_eq_zero_iff.mp ha).resolve_right (mul_ne_zero volume.volume_pos.ne' hhbar.ne')
    · exact (div_eq_zero_iff.mp hb).resolve_right volume.volume_pos.ne'
  · rintro ⟨hR, hC, rfl⟩
    exact hsuff (by simp [a, hR]) (by simp [b, hC])

/-- A vanishing complex zero-gap residue and static contact residual suffice in particular
for the real DC limit at zero drive frequency. No thermodynamic or weak-disorder limit is taken. -/
theorem tendsto_finiteConductivityTableValue_re_zero_rate
    {ι : Type*} [Fintype ι] (volume : PositiveVolume) (hbar : ℝ)
    (table : FiniteConductivityTable ι) (hhbar : 0 < hbar)
    (hresidue : table.lehmann.residueAt 0 = 0)
    (hcontact : finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 0 table.lehmann + table.contact = 0) :
    Tendsto (fun η : Set.Ioi (0 : ℝ) =>
      (finiteConductivityTableValue volume hbar (hscale := ⟨hhbar.ne'⟩) 0 η.1
        (Or.inr (ne_of_gt η.2)) table).re)
      (comap Subtype.val (nhdsWithin 0 (Set.Ioi 0)))
      (nhds (finiteLehmannDCSpectralCoefficient volume hbar table.lehmann)) :=
  (tendsto_finiteConductivityTableValue_re_zero_rate_iff volume hbar table hhbar _).2
    ⟨by rw [hresidue, Complex.zero_im], by
      rw [finiteLehmannTableResponse_eq_regularStatic hbar table.lehmann hhbar.ne'] at hcontact
      rw [hcontact, Complex.zero_re], rfl⟩

end
end Transport
end QuantumTheory
