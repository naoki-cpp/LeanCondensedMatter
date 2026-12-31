import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.Field

set_option linter.style.header false

/-!
# Activated anomalous Hall scaling in a hopping conductor

Use real dc conductivities divided by fixed positive reference conductivities.
For a phonon-assisted network of localized sites, let `t = β ξ_c` be the activation
scale of the critical bonds. The longitudinal prefactor includes the network
geometry. The anomalous Hall prefactor may carry either sign; `c` describes
exponential enhancement of the triad contribution relative to the longitudinal
conductivity squared. See [Liu, Liu and Sinova, Eqs. (40)–(41)](https://arxiv.org/pdf/1104.1473#page=10).
We assume this effective form, not any numerical estimate for the configuration
average. There is no continuum-band or microscopic hopping-rate derivation here.
-/

namespace QuantumTheory.Models.Hopping

open Filter Real Topology

noncomputable section

/-- Effective conductivities along a control path (for instance temperature).
The coefficients model one activated contribution, not bounds on all networks. -/
structure ActivationLaw (X : Type*) where
  /-- Dimensionless critical activation scale. -/
  barrier : X → ℝ
  /-- Longitudinal prefactor, positive in the insulating regime. -/
  prefactor : X → ℝ
  /-- Signed triad prefactor for the anomalous Hall response. -/
  hallPrefactor : X → ℝ
  /-- Enhancement coefficient in the exponential triad weight. -/
  enhancement : ℝ

namespace ActivationLaw

variable {X : Type*} (A : ActivationLaw X) {x : X} {l : Filter X}

/-- Conductivity of the critical network in fixed units. -/
def longitudinal (x : X) : ℝ := A.prefactor x * exp (-A.barrier x)

/-- Signed anomalous Hall conductivity from the effective triad weight. -/
def anomalousHall (x : X) : ℝ :=
  A.hallPrefactor x * A.longitudinal x ^ 2 * exp (A.barrier x * A.enhancement)

/-- The power-law amplitude still depends on the control parameter. -/
theorem anomalousHall_eq_rpow (hp : 0 < A.prefactor x) :
    A.anomalousHall x = A.hallPrefactor x * A.prefactor x ^ A.enhancement *
      A.longitudinal x ^ (2 - A.enhancement) := by
  have hx : 0 < A.longitudinal x := mul_pos hp (exp_pos _)
  have h : A.longitudinal x ^ A.enhancement * exp (A.barrier x * A.enhancement) =
      A.prefactor x ^ A.enhancement := by
    rw [longitudinal, Real.mul_rpow hp.le (exp_pos _).le, ← Real.exp_mul, mul_assoc,
      ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]
  rw [anomalousHall, Real.rpow_sub hx, Real.rpow_two, ← h]
  have hne := (Real.rpow_pos_of_pos hx A.enhancement).ne'
  rw [mul_comm (A.longitudinal x ^ A.enhancement), ← mul_assoc (A.hallPrefactor x)
      (exp _), mul_assoc _ (A.longitudinal x ^ A.enhancement), mul_div_cancel₀ _ hne,
    mul_right_comm]

/-- Two-sided bounds with fixed multipliers require exactly the same bounds
on the combined amplitude; a logarithmic exponent alone is not enough. -/
theorem power_bounds_iff (hp : 0 < A.prefactor x) (a b : ℝ) :
    (a * A.longitudinal x ^ (2 - A.enhancement) ≤ |A.anomalousHall x| ∧
      |A.anomalousHall x| ≤ b * A.longitudinal x ^ (2 - A.enhancement)) ↔
      |A.hallPrefactor x| * A.prefactor x ^ A.enhancement ∈ Set.Icc a b := by
  have hx : 0 < A.longitudinal x := mul_pos hp (exp_pos _)
  have hpos := Real.rpow_pos_of_pos hx (2 - A.enhancement)
  rw [A.anomalousHall_eq_rpow hp, abs_mul, abs_mul, abs_of_pos hpos,
    abs_of_pos (Real.rpow_pos_of_pos hp _), mul_le_mul_iff_left₀ hpos,
    mul_le_mul_iff_left₀ hpos, Set.mem_Icc]

variable (ht : Tendsto A.barrier l atTop)
  (hp : ∀ᶠ x in l, 0 < A.prefactor x)
  (hP : Tendsto (fun x => log (A.prefactor x) / A.barrier x) l (𝓝 0))

private theorem eventually_longitudinal_pos (h : ∀ᶠ x in l, 0 < A.prefactor x) :
    ∀ᶠ x in l, 0 < A.longitudinal x :=
  h.mono fun _ hx => mul_pos hx (exp_pos _)

include ht hp hP

private theorem tendsto_log_longitudinal_div_barrier :
    have _hl := A.eventually_longitudinal_pos hp
    Tendsto (fun x => log (A.longitudinal x) / A.barrier x) l (𝓝 (-1)) := by
  intro hl
  have _ht : ∀ᶠ x in l, A.barrier x ≠ 0 := (ht.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have h := hP.sub_const 1
  rw [zero_sub] at h
  refine h.congr' ?_
  refine ((hp.and hl).and _ht).mono ?_
  intro x hdata
  have hx := hdata.1.1
  have _hlx := hdata.1.2
  have ht' := hdata.2
  change log (A.prefactor x) / A.barrier x - 1 = log (A.longitudinal x) / A.barrier x
  rw [longitudinal, log_mul hx.ne' (exp_pos _).ne', log_exp, ← sub_eq_add_neg,
    sub_div, div_self ht']

/-- A subexponential longitudinal prefactor preserves approach to zero from above. -/
theorem tendsto_longitudinal : Tendsto A.longitudinal l (𝓝[>] 0) := by
  have _hl := A.eventually_longitudinal_pos hp
  have _ht : ∀ᶠ x in l, A.barrier x ≠ 0 := (ht.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have h := (hP.sub_const 1).neg_mul_atTop (by norm_num) ht
  refine (Real.tendsto_exp_atBot_nhdsGT.comp h).congr' ?_
  refine (hp.and _ht).mono ?_
  intro x hdata
  have hx := hdata.1
  have ht' := hdata.2
  change exp ((log (A.prefactor x) / A.barrier x - 1) * A.barrier x) = A.longitudinal x
  rw [sub_mul, div_mul_cancel₀ _ ht', one_mul, sub_eq_add_neg, exp_add,
    exp_log hx]
  rfl

private theorem eventually_longitudinal_ne_one :
    ∀ᶠ x in l, A.longitudinal x ≠ 1 :=
  ((tendsto_nhdsWithin_iff.mp (A.tendsto_longitudinal ht hp hP)).1.eventually
    (Iio_mem_nhds zero_lt_one)).mono fun _ hx => (show _ < (1 : ℝ) from hx).ne

/-- The limiting log ratio is `2 − c` for subexponential prefactors. The Hall
signal must eventually be nonzero but need not keep a fixed sign. -/
theorem tendsto_log_anomalousHall_div_log_longitudinal
    (hh : ∀ᶠ x in l, A.hallPrefactor x ≠ 0)
    (hH : Tendsto (fun x => log |A.hallPrefactor x| / A.barrier x) l (𝓝 0)) :
    have _hl := A.eventually_longitudinal_pos hp
    have _ha : ∀ᶠ x in l, A.anomalousHall x ≠ 0 := (_hl.and hh).mono fun _ hx =>
      mul_ne_zero (mul_ne_zero hx.2 (pow_ne_zero 2 hx.1.ne')) (exp_pos _).ne'
    have _hn := A.eventually_longitudinal_ne_one ht hp hP
    Tendsto (fun x => log |A.anomalousHall x| / log (A.longitudinal x))
      l (𝓝 (2 - A.enhancement)) := by
  intro hl ha hn
  have _ht : ∀ᶠ x in l, A.barrier x ≠ 0 := (ht.eventually (eventually_gt_atTop 0)).mono fun _ h => h.ne'
  have hx := A.tendsto_log_longitudinal_div_barrier ht hp hP
  have h := ((hH.add (hP.const_mul A.enhancement)).add
    (hx.const_mul (2 - A.enhancement))).div hx (by norm_num)
  rw [show (0 + A.enhancement * 0 + (2 - A.enhancement) * (-1)) / (-1) =
      2 - A.enhancement by simp [div_neg]] at h
  refine h.congr' ?_
  change ∀ᶠ x in l, (log |A.hallPrefactor x| / A.barrier x +
      A.enhancement * (log (A.prefactor x) / A.barrier x) +
      (2 - A.enhancement) * (log (A.longitudinal x) / A.barrier x)) /
      (log (A.longitudinal x) / A.barrier x) =
    log |A.anomalousHall x| / log (A.longitudinal x)
  refine (((hp.and hh).and (ht.eventually (eventually_gt_atTop 0))).and hn).mono ?_
  intro x hdata
  have px := hdata.1.1.1
  have hx' := hdata.1.1.2
  have tx := hdata.1.2
  have lx : 0 < A.longitudinal x := mul_pos px (exp_pos _)
  have _hn' := Real.log_ne_zero_of_pos_of_ne_one lx hdata.2
  have _hHA : 0 < |A.anomalousHall x| :=
    abs_pos.mpr (mul_ne_zero (mul_ne_zero hx' (pow_ne_zero 2 lx.ne')) (exp_pos _).ne')
  have pm := Real.rpow_pos_of_pos px A.enhancement
  have lm := Real.rpow_pos_of_pos lx (2 - A.enhancement)
  rw [A.anomalousHall_eq_rpow px, abs_mul, abs_mul, abs_of_pos pm, abs_of_pos lm,
    log_mul (mul_ne_zero (abs_ne_zero.mpr hx') pm.ne') lm.ne',
    log_mul (abs_ne_zero.mpr hx') pm.ne', Real.log_rpow px, Real.log_rpow lx,
    ← mul_div_assoc, ← add_div, ← mul_div_assoc, ← add_div, div_div_div_cancel_right₀ tx.ne']

end ActivationLaw
end
end QuantumTheory.Models.Hopping
