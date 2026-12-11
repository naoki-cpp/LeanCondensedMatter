import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Finite scalar Lehmann evaluation tables

This module is the calculation boundary between the operator-level Kubo/Lehmann theorems and
small finite benchmark models.  A finite response calculation only needs the scalar spectral data

```text
Eₙ, pₙ, Aₘₙ = ⟨m|A|n⟩, Bₘₙ = ⟨m|B|n⟩.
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

noncomputable section

/-- Scalar data sufficient to evaluate a finite eigenbasis Lehmann response.

`matrixA m n` and `matrixB m n` represent `⟨m|A|n⟩` and `⟨m|B|n⟩`, respectively. -/
structure FiniteLehmannTable (ι : Type*) where
  /-- Energy eigenvalue `Eₙ` associated with each finite spectral index. -/
  energy : ι → ℝ
  /-- Diagonal state probability `pₙ` associated with each finite spectral index. -/
  probability : ι → ℝ
  /-- Matrix element table `Aₘₙ = ⟨m|A|n⟩` for the measured observable. -/
  matrixA : ι → ι → ℂ
  /-- Matrix element table `Bₘₙ = ⟨m|B|n⟩` for the source-coupling observable. -/
  matrixB : ι → ι → ℂ

/-- Adapt one scalar-table ordered pair to the canonical Lehmann transition data. -/
noncomputable def finiteLehmannTableTransitionData
    {ι : Type*} (hbar : ℝ) (table : FiniteLehmannTable ι)
    (mn : ι × ι) : LehmannTransitionData hbar :=
  orderedLehmannTransitionData hbar
    (table.energy mn.1) (table.energy mn.2)
    (table.probability mn.1) (table.probability mn.2)
    (table.matrixA mn.1 mn.2) (table.matrixB mn.2 mn.1)

@[simp]
theorem finiteLehmannTableTransitionData_energyGap
    {ι : Type*} (hbar : ℝ) (table : FiniteLehmannTable ι) (mn : ι × ι) :
    (finiteLehmannTableTransitionData hbar table mn).energyGap =
      orderedLehmannEnergyGap (table.energy mn.1) (table.energy mn.2) := rfl

/-- Diagonal transitions vanish already at the scalar-table level. -/
@[simp]
theorem finiteLehmannTableTransitionData_weight_diag
    {ι : Type*} (hbar : ℝ) (table : FiniteLehmannTable ι) (i : ι) :
    (finiteLehmannTableTransitionData hbar table (i, i)).weight = 0 := by
  simp [finiteLehmannTableTransitionData]

/-- Fixed-rate finite Lehmann response evaluated from scalar spectral data. -/
noncomputable def finiteLehmannTableResponse
    {ι : Type*} [Fintype ι]
    (hbar omega eta : ℝ) (table : FiniteLehmannTable ι) : ℂ :=
  ∑ mn : ι × ι,
    (finiteLehmannTableTransitionData hbar table mn).frequencyTerm omega eta


/-- The exact scalar subtraction at nonzero switching rate. The zero-rate value here is
the algebraic static Lehmann term, not a zero-rate Bochner integral. Equal occupation on
degenerate energies makes the zero-gap transition vanish. -/
private theorem ordered_frequencyTerm_sub_static
    (hbar ω η Em En pm pn : ℝ) (a b : ℂ)
    (hhbar : 0 < hbar) (hη : 0 < η) (hdeg : Em = En → pm = pn) :
    (orderedLehmannTransitionData hbar Em En pm pn a b).frequencyTerm ω η -
      (orderedLehmannTransitionData hbar Em En pm pn a b).frequencyTerm 0 0 =
      (-(η : ℂ) + Complex.I * (ω : ℂ)) *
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
        (-(η : ℂ) + Complex.I * (ω : ℂ)) * (Complex.I * (hbar : ℂ)) := by
      dsimp only [z]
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
    change N / z - N / d = (-(η : ℂ) + Complex.I * (ω : ℂ)) *
      (Complex.I * (hbar : ℂ) * ((pn - pm : ℝ) : ℂ) * a * b / (d * z))
    rw [div_sub_div N N hz' hd, mul_comm z d]
    rw [show N * d - z * N = N * (d - z) by ring, hfactor]
    dsimp only [N]
    ring

/-- Exact static subtraction for any finite measured/source Lehmann table.
For a source with time profile `exp ((η - iω)t)`, the factor `iω - η`
is minus the source's time-derivative rate. Thus the negative of the
displayed spectral sum is the regulated response coefficient to the
source velocity after subtracting the algebraic static response.
Equal occupation on degenerate energies removes zero-gap transitions.
This is a finite spectral identity, not a zero-regulator or DC limit.
-/
theorem finiteLehmannTableResponse_sub_static
    {ι : Type*} [Fintype ι]
    (hbar ω η : ℝ) (table : FiniteLehmannTable ι)
    (hhbar : 0 < hbar) (hη : 0 < η)
    (hdeg : ∀ m n, table.energy m = table.energy n →
      table.probability m = table.probability n) :
    finiteLehmannTableResponse hbar ω η table -
      finiteLehmannTableResponse hbar 0 0 table =
      (-(η : ℂ) + Complex.I * (ω : ℂ)) *
        ∑ mn : ι × ι,
          Complex.I * (hbar : ℂ) *
            ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
            table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 /
            ((((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)) *
              (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) +
                (hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ)))) := by
  unfold finiteLehmannTableResponse
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro mn _
  exact ordered_frequencyTerm_sub_static hbar ω η _ _ _ _ _ _ hhbar hη
    (hdeg mn.1 mn.2)

end
end LinearResponse
end QuantumTheory
