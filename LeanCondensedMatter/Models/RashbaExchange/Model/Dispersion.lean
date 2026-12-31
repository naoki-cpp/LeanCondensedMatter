import LeanCondensedMatter.Models.RashbaExchange.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Exact Rashba-exchange Fermi contours and band edges

In the isotropic continuum of physical momenta the Fermi contour of a specified
branch obeys a quadratic in the squared radius, with a sign constraint. For
positive effective mass both band minima are attained. These are clean
spectral statements: the global minimum on the plane need not lie inside a
separately chosen finite transport cutoff.
-/

namespace QuantumTheory.Models.RashbaExchange

open QuantumTheory.TwoBand

noncomputable section

variable (p : HamiltonianParameters)

/-- The Fermi contour is a quadratic equation in p² with a band sign condition.
Squaring the band equation without the sign condition would include roots from the
opposite band. The scalar energy and band splitting must use the same momentum. -/
theorem bandEnergy_eq_iff (b : TwoBand) (px py μ : ℝ) :
    bandEnergy p b px py = μ ↔
      (μ - kineticEnergy p px py) ^ 2 =
        spinOrbitEnergySq p px py ∧
      0 ≤ bandSign b * (μ - kineticEnergy p px py) := by
  have hE : 0 ≤ spinOrbitEnergy p px py := Real.sqrt_nonneg _
  rw [bandEnergy, ← spinOrbitEnergy_sq, sq_eq_sq_iff_eq_or_eq_neg]
  cases b <;> simp only [bandSign_lower, bandSign_upper, neg_one_mul, one_mul]
  all_goals
    constructor
    · rintro rfl; simp [hE]
    · rintro ⟨h | h, hs⟩ <;> linarith

private theorem kineticEnergy_nonneg (hm : 0 < p.effectiveMass) (px py : ℝ) :
    0 ≤ kineticEnergy p px py := by
  unfold kineticEnergy
  positivity

/-- At the origin the magnitude of the Pauli field is the absolute exchange coefficient. -/
theorem spinOrbitEnergy_zero_zero :
    spinOrbitEnergy p 0 0 = |p.exchangeSplitting| := by
  simp [spinOrbitEnergy, spinOrbitEnergySq, Real.sqrt_sq_eq_abs]

private theorem spinOrbitEnergy_sq_eq (hm : 0 < p.effectiveMass) (px py : ℝ) :
    spinOrbitEnergy p px py ^ 2 =
      2 * (p.effectiveMass * p.rashbaVelocity ^ 2) * kineticEnergy p px py +
        |p.exchangeSplitting| ^ 2 := by
  rw [spinOrbitEnergy_sq, spinOrbitEnergySq, kineticEnergy, sq_abs]
  field_simp [hm.ne']

/-- For positive effective mass the upper band attains its minimum at zero momentum. -/
theorem isLeast_upperBandEnergy (hm : 0 < p.effectiveMass) :
    IsLeast (Set.range fun xy : ℝ × ℝ => bandEnergy p .upper xy.1 xy.2)
      |p.exchangeSplitting| := by
  refine ⟨⟨(0, 0), ?_⟩, ?_⟩
  · simp [bandEnergy, kineticEnergy, spinOrbitEnergy_zero_zero]
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    have h : |p.exchangeSplitting| ≤ spinOrbitEnergy p x y :=
      Real.le_sqrt_of_sq_le (by
        rw [sq_abs, spinOrbitEnergySq]
        exact le_add_of_nonneg_left (by positivity))
    simpa only [bandEnergy, bandSign_upper, one_mul] using
      h.trans (le_add_of_nonneg_left (kineticEnergy_nonneg p hm x y))

private theorem abs_lt_sqrt_sq_add {x y : ℝ} (hy : 0 < y) :
    |x| < Real.sqrt (x ^ 2 + y) := by
  have h : 0 < x ^ 2 + y := add_pos_of_nonneg_of_pos (sq_nonneg _) hy
  rw [← sq_lt_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt h.le]
  exact lt_add_of_pos_right _ hy

/-- The outer root gives the unique Fermi radius in the open exchange gap. -/
def outerFermiRadius (μ : ℝ) (hm : 0 < p.effectiveMass)
    (hμ : |μ| < |p.exchangeSplitting|) : ℝ :=
  let L := p.effectiveMass * p.rashbaVelocity ^ 2
  have hgap := sub_pos.mpr (sq_lt_sq.mpr hμ)
  have _hd := add_nonneg (sq_nonneg (μ + L)) hgap.le
  let d := Real.sqrt ((μ + L) ^ 2 + (p.exchangeSplitting ^ 2 - μ ^ 2))
  have hroot : |μ + L| < d := abs_lt_sqrt_sq_add hgap
  have _hr : 0 ≤ 2 * p.effectiveMass * (μ + L + d) :=
    (mul_pos (mul_pos two_pos hm) (by linarith [(abs_lt.mp hroot).1])).le
  Real.sqrt (2 * p.effectiveMass * (μ + L + d))

/-- In the open exchange gap at zero momentum the only Fermi contour is
a simple circle on the lower band. The strict Fermi sea is its interior.
Here `d` is half the separation of the two roots in kinetic energy and
`m (L + d) v = r d` gives the radial group velocity without a quotient. -/
theorem single_fermi_circle (hm : 0 < p.effectiveMass) {μ : ℝ}
    (hμ : |μ| < |p.exchangeSplitting|) :
    let L := p.effectiveMass * p.rashbaVelocity ^ 2
    let d := Real.sqrt ((μ + L) ^ 2 + (p.exchangeSplitting ^ 2 - μ ^ 2))
    let r := outerFermiRadius p μ hm hμ
    0 < d ∧ 0 < r ∧ spinOrbitEnergy p r 0 = L + d ∧
    (∀ b x y, bandEnergy p b x y = μ ↔ b = .lower ∧ x ^ 2 + y ^ 2 = r ^ 2) ∧
    (∀ b x y, bandEnergy p b x y < μ ↔ b = .lower ∧ x ^ 2 + y ^ 2 < r ^ 2) ∧
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (fun x => bandEnergy p .lower x 0) v r ∧
      p.effectiveMass * (L + d) * v = r * d := by
  intro L d r
  have hgap := sub_pos.mpr (sq_lt_sq.mpr hμ)
  have _hd := add_nonneg (sq_nonneg (μ + L)) hgap.le
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd2 : d ^ 2 = (μ + L) ^ 2 + (p.exchangeSplitting ^ 2 - μ ^ 2) :=
    Real.sq_sqrt (by positivity)
  have hroot : |μ + L| < d := abs_lt_sqrt_sq_add hgap
  obtain ⟨hneg, hpos⟩ := abs_lt.mp hroot
  have ht : 0 < μ + L + d := by linarith
  have hm₂ := mul_pos two_pos hm
  have hrad := mul_pos hm₂ ht
  have hr : 0 < r := Real.sqrt_pos.mpr hrad
  have hr2 : r ^ 2 = 2 * p.effectiveMass * (μ + L + d) := Real.sq_sqrt hrad.le
  have hL : 0 ≤ L := mul_nonneg hm.le (sq_nonneg _)
  have he : 0 < L + d := by positivity
  have hm' := hm₂.ne'
  have hupper (x y : ℝ) : μ < bandEnergy p .upper x y :=
    ((le_abs_self μ).trans_lt hμ).trans_le
      ((isLeast_upperBandEnergy p hm).2 ⟨(x, y), rfl⟩)
  have factor (x y : ℝ) :
      (bandEnergy p .lower x y - μ) * (bandEnergy p .upper x y - μ) =
      (kineticEnergy p x y - (μ + L + d)) * (kineticEnergy p x y - (μ + L - d)) := by
    have h := spinOrbitEnergy_sq_eq p hm x y
    rw [sq_abs] at h
    simp only [bandEnergy, bandSign_lower, bandSign_upper, neg_one_mul, one_mul]
    change spinOrbitEnergy p x y ^ 2 = 2 * L * kineticEnergy p x y + _ at h
    linear_combination hd2 - h
  have signs (x y : ℝ) :
      (bandEnergy p .lower x y = μ ↔ x ^ 2 + y ^ 2 = r ^ 2) ∧
      (bandEnergy p .lower x y < μ ↔ x ^ 2 + y ^ 2 < r ^ 2) := by
    have hu := sub_pos.mpr (hupper x y)
    have hn : 0 < kineticEnergy p x y - (μ + L - d) := by
      linarith [kineticEnergy_nonneg p hm x y]
    have neg {a b : ℝ} (hb : 0 < b) : a * b < 0 ↔ a < 0 := by
      simp [mul_neg_iff, hb, hb.not_gt]
    have eq := congrArg (· = (0 : ℝ)) (factor x y)
    have lt := congrArg (· < (0 : ℝ)) (factor x y)
    simp only [mul_eq_zero, hu.ne', hn.ne', or_false] at eq
    simp only [neg hu, neg hn] at lt
    rw [hr2, mul_comm (2 * p.effectiveMass)]
    simpa only [sub_eq_zero, sub_neg, kineticEnergy, div_eq_iff hm', div_lt_iff₀ hm₂]
      using And.intro (iff_of_eq eq) (iff_of_eq lt)
  have hE : spinOrbitEnergy p r 0 = L + d := by
    have h := (signs r 0).1.mpr (by simp)
    have ht' : kineticEnergy p r 0 = μ + L + d := by
      rw [kineticEnergy, div_eq_iff hm', hr2]
      simp [mul_comm]
    rw [bandEnergy, bandSign_lower, ht', neg_one_mul] at h
    linarith
  refine ⟨hd, hr, hE, ?_, ?_, ?_⟩
  · intro b x y
    cases b <;> simp [(signs x y).1, (hupper x y).ne']
  · intro b x y
    cases b <;> simp [(signs x y).2, (hupper x y).not_gt]
  · have hp : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    simp only [spinOrbitEnergy, spinOrbitEnergySq, zero_pow (by decide : 2 ≠ 0), add_zero] at hE
    have hs := Real.sqrt_pos.mp (he.trans_eq hE.symm)
    have hs' := (mul_pos two_pos (Real.sqrt_pos.mpr hs)).ne'
    have hv := (hp.div_const (2 * p.effectiveMass)).sub
      (((hp.const_mul (p.rashbaVelocity ^ 2)).add_const (p.exchangeSplitting ^ 2)).sqrt hs.ne')
    rw [hE] at hv
    have hden : 2 * (L + d) ≠ 0 := by positivity
    let v := 2 * r / (2 * p.effectiveMass) - p.rashbaVelocity ^ 2 * (2 * r) / (2 * (L + d))
    have hv' : p.effectiveMass * (L + d) * v = r * d := by
      dsimp only [v]
      field_simp [hm.ne', he.ne']
      dsimp only [L]
      ring
    refine ⟨v, ?_, ?_, hv'⟩
    · exact (mul_pos_iff_of_pos_left (mul_pos hm he)).mp (hv'.symm ▸ mul_pos hr hd)
    simpa only [bandEnergy, bandSign_lower, neg_one_mul, ← sub_eq_add_neg, kineticEnergy,
      spinOrbitEnergy, spinOrbitEnergySq, zero_pow (by decide : 2 ≠ 0), add_zero, v] using! hv

/-- The lower-band minimum for positive effective mass, in the energy convention
of the unshifted model. A sufficiently strong linear term moves it to a ring. -/
def lowerBandMinimum : ℝ :=
  let L := p.effectiveMass * p.rashbaVelocity ^ 2
  let Δ := |p.exchangeSplitting|
  if L ≤ Δ then -Δ else -(L ^ 2 + Δ ^ 2) / (2 * L)

/-- The minimum is attained: at zero momentum if m α_R² ≤ |Δ|, otherwise at a radius
where the spin-orbit energy equals m α_R². This uses the full continuum plane. -/
theorem isLeast_lowerBandEnergy (hm : 0 < p.effectiveMass) :
    IsLeast (Set.range fun xy : ℝ × ℝ => bandEnergy p .lower xy.1 xy.2)
      (lowerBandMinimum p) := by
  let L := p.effectiveMass * p.rashbaVelocity ^ 2
  let Δ := |p.exchangeSplitting|
  let K := kineticEnergy p
  let E := spinOrbitEnergy p
  have hΔ : 0 ≤ Δ := abs_nonneg _
  have hE (x y : ℝ) : 0 ≤ E x y := Real.sqrt_nonneg _
  have hEsq (x y : ℝ) : E x y ^ 2 = 2 * L * K x y + Δ ^ 2 := spinOrbitEnergy_sq_eq p hm x y
  have hK (x y : ℝ) : 0 ≤ K x y := kineticEnergy_nonneg p hm x y
  change IsLeast (Set.range fun xy : ℝ × ℝ =>
    bandEnergy p .lower xy.1 xy.2)
    (if L ≤ Δ then -Δ else -(L ^ 2 + Δ ^ 2) / (2 * L))
  simp only [bandEnergy, bandSign_lower, neg_one_mul, ← sub_eq_add_neg]
  change IsLeast (Set.range fun xy : ℝ × ℝ => K xy.1 xy.2 - E xy.1 xy.2) _
  by_cases hL : L ≤ Δ
  · rw [ite_eq_left hL]
    refine ⟨⟨(0, 0), ?_⟩, ?_⟩
    · simp [K, E, kineticEnergy, spinOrbitEnergy_zero_zero, Δ]
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      have hle : E x y ≤ K x y + Δ :=
        (sq_le_sq₀ (hE x y) (by linarith [hK x y])).mp (by
          rw [hEsq]
          nlinarith [mul_le_mul_of_nonneg_right hL (hK x y), sq_nonneg (K x y)])
      linarith
  · rw [ite_eq_right hL]
    have hLt : Δ < L := lt_of_not_ge hL
    have hLpos : 0 < L := hΔ.trans_lt hLt
    have hcomp (x y : ℝ) :
        K x y - E x y =
          -(L ^ 2 + Δ ^ 2) / (2 * L) + (E x y - L) ^ 2 / (2 * L) := by
      field_simp [hLpos.ne']
      linear_combination -(hEsq x y)
    have hv : p.rashbaVelocity ^ 2 ≠ 0 := by
      intro hz
      simp [L, hz] at hLpos
    have hrad : 0 ≤ (L ^ 2 - Δ ^ 2) / p.rashbaVelocity ^ 2 :=
      div_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hΔ hLpos.le).mpr hLt.le)) (sq_nonneg _)
    let r := Real.sqrt ((L ^ 2 - Δ ^ 2) / p.rashbaVelocity ^ 2)
    have hr : r ^ 2 = (L ^ 2 - Δ ^ 2) / p.rashbaVelocity ^ 2 :=
      Real.sq_sqrt hrad
    have hrE : E r 0 = L := (sq_eq_sq₀ (hE r 0) hLpos.le).mp (by
      unfold E
      rw [spinOrbitEnergy_sq]
      simp only [spinOrbitEnergySq, zero_pow (by decide : 2 ≠ 0), add_zero, hr,
        mul_div_cancel₀ _ hv]
      rw [← sq_abs p.exchangeSplitting]
      change L ^ 2 - Δ ^ 2 + Δ ^ 2 = L ^ 2
      ring)
    refine ⟨⟨(r, 0), ?_⟩, ?_⟩
    · change K r 0 - E r 0 = _
      rw [hcomp r 0, hrE]
      simp
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      change _ ≤ K x y - E x y
      rw [hcomp]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))

end
end QuantumTheory.Models.RashbaExchange
