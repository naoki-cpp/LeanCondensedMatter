import LeanCondensedMatter.Models.MassiveDirac.Conductivity.Longitudinal.BornRelaxationTime

set_option linter.style.header false

/-!
# Weak-disorder scaling of the Born-RTA longitudinal conductivity

The microscopic transport lifetime and the Drude `1/W` law are established in
`Conductivity.Longitudinal.BornRelaxationTime`. Here the scaled closed form is
evaluated along the positive-disorder filter.
-/

namespace QuantumTheory.Models.MassiveDirac

noncomputable section

open Filter

/-- Pure scaling of the totalized expression; metallicity is needed for its physical
interpretation, not for cancellation along the positive-disorder filter. -/
theorem tendsto_disorderStrength_mul_bornRtaLongitudinalConductivityClosedForm
    (e hbar v m fermiEnergy : ℝ) :
    Tendsto
      (fun disorderStrength : ℝ =>
        disorderStrength *
          bornRtaLongitudinalConductivityClosedForm
            e hbar v m fermiEnergy disorderStrength)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds
        (e ^ 2 * hbar * v ^ 2 * (fermiEnergy ^ 2 - m ^ 2) /
          (Real.pi * (fermiEnergy ^ 2 + 3 * m ^ 2)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact (mul_div_cancel₀ _ (show 0 < w from hw).ne').symm

end

end QuantumTheory.Models.MassiveDirac
