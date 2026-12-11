import LeanCondensedMatter.QuantumTheory.LinearResponse.Lehmann.Transition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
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


/-- The finite Lehmann response as a function of complex energy, independent of the
choice of units for time. Division is totalized; a value at an actual pole is
not interpreted as a boundary limit. -/
noncomputable def finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (z : ℂ) : ℂ :=
  ∑ mn : ι × ι,
    ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
      table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1 /
      (((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z)

/-- The existing fixed-rate evaluation is the complex-energy response at
`z = ℏω + iℏη`. No positive-rate assumption is needed for this algebraic identity. -/
theorem finiteLehmannTableResponse_eq_complexEnergyResponse
    {ι : Type*} [Fintype ι] (hbar ω η : ℝ) (table : FiniteLehmannTable ι)
    (hhbar : hbar ≠ 0) :
    finiteLehmannTableResponse hbar ω η table =
      finiteLehmannTableComplexEnergyResponse table
        ((hbar : ℂ) * (ω : ℂ) + Complex.I * ((hbar : ℂ) * (η : ℂ))) := by
  unfold finiteLehmannTableResponse finiteLehmannTableComplexEnergyResponse
  apply Finset.sum_congr rfl
  intro mn _
  rw [finiteLehmannTableTransitionData,
    orderedLehmannTransitionData_frequencyTerm_eq_energy _ _ _ _ _ _ _ _ _ hhbar,
    add_assoc]

/-- The finite response is analytic wherever each transition either has
equal occupations (hence vanishes identically) or a nonzero denominator.
In particular, the static point can be included if all degenerate energies
have equal occupations. -/
theorem analyticAt_finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (z : ℂ)
    (hregular : ∀ m n, table.probability m = table.probability n ∨
      ((table.energy m - table.energy n : ℝ) : ℂ) + z ≠ 0) :
    AnalyticAt ℂ (finiteLehmannTableComplexEnergyResponse table) z := by
  unfold finiteLehmannTableComplexEnergyResponse
  apply Finset.analyticAt_fun_sum Finset.univ
  intro mn _
  rcases hregular mn.1 mn.2 with hp | hd
  · simp only [hp, sub_self, Complex.ofReal_zero, zero_mul, zero_div]
    exact analyticAt_const
  · have hnum : AnalyticAt ℂ (fun _ : ℂ =>
        ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
          table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) z := analyticAt_const
    have hden : AnalyticAt ℂ (fun x : ℂ =>
        ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + x) z :=
      analyticAt_const.fun_add analyticAt_id
    exact hnum.fun_div hden hd

/-- All finite Lehmann response tables are holomorphic on the open upper
half-plane; no Gibbs or nondegeneracy hypothesis is required. -/
theorem analyticOnNhd_finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) :
    AnalyticOnNhd ℂ (finiteLehmannTableComplexEnergyResponse table)
      {z : ℂ | 0 < z.im} := by
  intro z hz
  apply analyticAt_finiteLehmannTableComplexEnergyResponse
  intro m n
  right
  intro heq
  have him : z.im = 0 := by simpa using congrArg Complex.im heq
  exact (ne_of_gt hz) him

/-- Complex derivative of the finite Lehmann response at a regular point.
A transition with equal occupations is the constant zero function, even
when its denominator vanishes. The hypothesis is the same as for analyticity. -/
theorem hasDerivAt_finiteLehmannTableComplexEnergyResponse
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι) (z : ℂ)
    (hregular : ∀ m n, table.probability m = table.probability n ∨
      ((table.energy m - table.energy n : ℝ) : ℂ) + z ≠ 0) :
    HasDerivAt (finiteLehmannTableComplexEnergyResponse table)
      (∑ mn : ι × ι,
        -(((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
          table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) /
          ((((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ) + z) ^ 2)) z := by
  unfold finiteLehmannTableComplexEnergyResponse
  apply HasDerivAt.fun_sum
  intro mn _
  rcases hregular mn.1 mn.2 with hp | hd
  · simp only [hp, sub_self, Complex.ofReal_zero, zero_mul, neg_zero, zero_div]
    exact hasDerivAt_const z 0
  · let N : ℂ := ((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
      table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1
    let d : ℂ := ((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)
    have hden : HasDerivAt (fun x : ℂ => d + x) 1 z := by
      simpa only [id, zero_add] using
        (hasDerivAt_const z d).add (hasDerivAt_id z)
    change HasDerivAt (fun x : ℂ => N / (d + x)) (-N / (d + z) ^ 2) z
    simpa only [zero_mul, mul_one, zero_sub] using
      (hasDerivAt_const z N).fun_div hden hd

/-- Static derivative in a finite diagonal ensemble with equal occupations
at degenerate energies. With time dependence `exp ((η - iω)t)`, the
adiabatic coefficient of the source velocity is `iℏ` times this derivative.
No continuum, infinite-system dissipation, or Fermi-surface approximation
is used. -/
theorem deriv_finiteLehmannTableComplexEnergyResponse_zero
    {ι : Type*} [Fintype ι] (table : FiniteLehmannTable ι)
    (hdeg : ∀ m n, table.energy m = table.energy n →
      table.probability m = table.probability n) :
    deriv (finiteLehmannTableComplexEnergyResponse table) 0 =
      ∑ mn : ι × ι,
        -(((table.probability mn.2 - table.probability mn.1 : ℝ) : ℂ) *
          table.matrixA mn.1 mn.2 * table.matrixB mn.2 mn.1) /
          ((((table.energy mn.1 - table.energy mn.2 : ℝ) : ℂ)) ^ 2) := by
  have hregular : ∀ m n, table.probability m = table.probability n ∨
      ((table.energy m - table.energy n : ℝ) : ℂ) + (0 : ℂ) ≠ 0 := by
    intro m n
    by_cases h : table.energy m = table.energy n
    · exact Or.inl (hdeg m n h)
    · right
      rw [add_zero]
      exact_mod_cast sub_ne_zero.mpr h
  simpa only [add_zero] using
    (hasDerivAt_finiteLehmannTableComplexEnergyResponse table 0 hregular).deriv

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
