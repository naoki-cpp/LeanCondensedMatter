import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.FiniteTable
import LeanCondensedMatter.Transport.Core.ConductivityNormalization
import Mathlib.Tactic.FieldSimp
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

open LinearResponse

noncomputable section

/-- Scalar data sufficient to evaluate a finite electrical conductivity once an operator-level
response theorem has supplied the measured/source Lehmann data and explicit contact variation. -/
structure FiniteConductivityTable (ι : Type*) where
  /-- Finite spectral measured/source Lehmann data. -/
  lehmann : FiniteLehmannTable ι
  /-- Scalar expectation of the explicit observable/contact variation. -/
  contact : ℂ

/-- Evaluate finite electrical conductivity from a scalar Lehmann table and contact value.

The conversion from vector-potential response to current-density/electric-field response uses the
canonical positive-volume normalization. -/
noncomputable def finiteConductivityTableValue
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume)
    (hbar omega eta : ℝ) (table : FiniteConductivityTable ι) : ℂ :=
  (finiteLehmannTableResponse hbar omega eta table.lehmann + table.contact) *
    finiteVolumeConductivityNormalization volume omega eta

/-- The exact scalar subtraction at nonzero switching rate. The zero-rate value here is
the algebraic static Lehmann term, not a zero-rate Bochner integral. Equal occupation on
degenerate energies makes the zero-gap transition vanish. -/
private theorem ordered_frequencyTerm_sub_static
    (hbar ω η Em En pm pn : ℝ) (a b : ℂ)
    (hhbar : 0 < hbar) (hη : 0 < η) (hdeg : Em = En → pm = pn) :
    (orderedLehmannTransitionData hbar Em En pm pn a b).frequencyTerm ω η -
      (orderedLehmannTransitionData hbar Em En pm pn a b).frequencyTerm 0 0 =
      adiabaticElectricFieldFactor ω η *
        (Complex.I * (hbar : ℂ) * ((pn - pm : ℝ) : ℂ) * a * b /
          (((Em - En : ℝ) : ℂ) * (((Em - En : ℝ) : ℂ) +
            (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) := by
  rw [orderedLehmannTransitionData_frequencyTerm_eq_energy _ _ _ _ _ _ _ _ _
    hhbar.ne', orderedLehmannTransitionData_frequencyTerm_eq_energy _ _ _ _ _ _ _ _ _
    hhbar.ne']
  simp only [Complex.ofReal_zero, mul_zero, add_zero]
  by_cases h : Em = En
  · simp [hdeg h]
  · have hgap : (((Em - En : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast sub_ne_zero.mpr h
    have hz : (((Em - En : ℝ) : ℂ) + (hbar : ℂ) * (ω : ℂ) +
        Complex.I * ((hbar : ℂ) * (η : ℂ))) ≠ 0 := by
      intro hz
      have him : hbar * η = 0 := by
        simpa using congrArg Complex.im hz
      exact (mul_ne_zero hhbar.ne' hη.ne') him
    let d : ℂ := ((Em - En : ℝ) : ℂ)
    let z : ℂ := d + (hbar : ℂ) * (ω : ℂ) +
      Complex.I * ((hbar : ℂ) * (η : ℂ))
    let N : ℂ := ((pn - pm : ℝ) : ℂ) * a * b
    have hd : d ≠ 0 := hgap
    have hz' : z ≠ 0 := hz
    have hfactor : d - z =
        adiabaticElectricFieldFactor ω η * (Complex.I * (hbar : ℂ)) := by
      dsimp only [z, adiabaticElectricFieldFactor]
      calc
        _ = -(hbar : ℂ) * (ω : ℂ) -
            Complex.I * ((hbar : ℂ) * (η : ℂ)) := by ring
        _ = _ := by
          rw [show (-(η : ℂ) + Complex.I * (ω : ℂ)) *
              (Complex.I * (hbar : ℂ)) =
              -(η : ℂ) * Complex.I * (hbar : ℂ) +
                Complex.I ^ 2 * (ω : ℂ) * (hbar : ℂ) by ring,
            Complex.I_sq]
          ring
    change N / z - N / d = adiabaticElectricFieldFactor ω η *
      (Complex.I * (hbar : ℂ) * ((pn - pm : ℝ) : ℂ) * a * b / (d * z))
    rw [div_sub_div N N hz' hd, mul_comm z d]
    rw [show N * d - z * N = N * (d - z) by ring, hfactor]
    dsimp only [N]
    ring

/-- Exact finite Kubo–Greenwood subtraction formula, with the possible uncancelled
static response displayed separately. The first sum has one unshifted energy
difference and one causal shifted difference, not two independently broadened
single-particle Green functions. The only zero-gap condition is that occupations
agree within each degenerate eigenspace.

If the static paramagnetic response and contact cancel, the last term vanishes.
Such cancellation must be established from the physical source/observable coupling;
it is not an assumption of this identity. No thermodynamic or DC limit is taken. -/
theorem finiteConductivityTableValue_eq_subtractedLehmann
    {ι : Type*} [Fintype ι]
    (volume : PositiveVolume) (hbar ω η : ℝ) (table : FiniteConductivityTable ι)
    (hhbar : 0 < hbar) (hη : 0 < η)
    (hdeg : ∀ m n, table.lehmann.energy m = table.lehmann.energy n →
      table.lehmann.probability m = table.lehmann.probability n) :
    finiteConductivityTableValue volume hbar ω η table =
      (∑ mn : ι × ι,
        Complex.I * (hbar : ℂ) *
          ((table.lehmann.probability mn.2 - table.lehmann.probability mn.1 : ℝ) : ℂ) *
          table.lehmann.matrixA mn.1 mn.2 * table.lehmann.matrixB mn.2 mn.1 /
          ((((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ)) *
            (((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ) +
              (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))) /
        (volume.volume : ℂ) +
      (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact) *
        finiteVolumeConductivityNormalization volume ω η := by
  let q := adiabaticElectricFieldFactor ω η
  let K (mn : ι × ι) : ℂ :=
    Complex.I * (hbar : ℂ) *
      ((table.lehmann.probability mn.2 - table.lehmann.probability mn.1 : ℝ) : ℂ) *
      table.lehmann.matrixA mn.1 mn.2 * table.lehmann.matrixB mn.2 mn.1 /
      ((((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ)) *
        (((table.lehmann.energy mn.1 - table.lehmann.energy mn.2 : ℝ) : ℂ) +
          (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))))
  have hsub : finiteLehmannTableResponse hbar ω η table.lehmann -
      finiteLehmannTableResponse hbar 0 0 table.lehmann = q * ∑ mn, K mn := by
    unfold finiteLehmannTableResponse
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro mn _
    exact ordered_frequencyTerm_sub_static hbar ω η _ _ _ _ _ _ hhbar hη
      (hdeg mn.1 mn.2)
  have hV : (volume.volume : ℂ) ≠ 0 := by exact_mod_cast volume.volume_pos.ne'
  have hq : q ≠ 0 := by
    intro hz
    exact finiteVolumeConductivityDenominator_ne_zero volume ω η (Or.inr hη.ne')
      (by change (volume.volume : ℂ) * q = 0; rw [hz, mul_zero])
  change (finiteLehmannTableResponse hbar ω η table.lehmann + table.contact) *
    finiteVolumeConductivityNormalization volume ω η =
    (∑ mn, K mn) / (volume.volume : ℂ) +
      (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact) *
        finiteVolumeConductivityNormalization volume ω η
  have heq : finiteLehmannTableResponse hbar ω η table.lehmann =
      q * (∑ mn, K mn) + finiteLehmannTableResponse hbar 0 0 table.lehmann := by
    rw [← hsub]
    ring
  rw [heq]
  change (q * (∑ mn, K mn) + finiteLehmannTableResponse hbar 0 0 table.lehmann +
    table.contact) * ((volume.volume : ℂ) * q)⁻¹ =
      (∑ mn, K mn) / (volume.volume : ℂ) +
        (finiteLehmannTableResponse hbar 0 0 table.lehmann + table.contact) *
          ((volume.volume : ℂ) * q)⁻¹
  field_simp [hV, hq]
  ring

end
end Transport
end QuantumTheory
