import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Model.Spectral
import LeanCondensedMatter.QuantumTheory.TwoBand
import Mathlib.Analysis.Real.Sqrt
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
  rw [bandEnergy, ← spinOrbitEnergy_sq]
  let K := kineticEnergy p px py
  let E := spinOrbitEnergy p px py
  let t := bandSign b
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have ht : t ^ 2 = 1 := bandSign_sq b
  change K + t * E = μ ↔ (μ - K) ^ 2 = E ^ 2 ∧ 0 ≤ t * (μ - K)
  constructor
  · intro h
    have he : μ - K = t * E := by linarith
    rw [he, mul_pow, ht, one_mul, ← mul_assoc, ← sq, ht, one_mul]
    exact ⟨rfl, hE⟩
  · rintro ⟨hSq, hsign⟩
    have he : t * (μ - K) = E := (sq_eq_sq₀ hsign hE).mp (by rw [mul_pow, ht, one_mul, hSq])
    have h := congrArg (t * ·) he
    rw [← mul_assoc, ← sq, ht, one_mul] at h
    linarith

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
  ring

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
    let r := Real.sqrt ((L ^ 2 - Δ ^ 2) / p.rashbaVelocity ^ 2)
    have hr : r ^ 2 = (L ^ 2 - Δ ^ 2) / p.rashbaVelocity ^ 2 :=
      Real.sq_sqrt (div_nonneg (sub_nonneg.mpr ((sq_le_sq₀ hΔ hLpos.le).mpr hLt.le))
        (sq_nonneg _))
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
      simp only [hcomp r 0, hrE, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    · rintro _ ⟨⟨x, y⟩, rfl⟩
      change _ ≤ K x y - E x y
      rw [hcomp]
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by positivity))

end
end QuantumTheory.Models.RashbaExchange
