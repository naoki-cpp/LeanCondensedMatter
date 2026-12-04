import LeanCondensedMatter.Math.RingTheory.Idempotents.Involution
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Two-band spectral branches

The two branches of a spectrum of the form ε₀ ± E, their signs and interchange,
and the energy difference independent of the common scalar shift.
No Hamiltonian or momentum model is assumed.
-/

namespace QuantumTheory

/-- Lower and upper branches of a two-band spectrum. -/
inductive TwoBand where
  | lower
  | upper
  deriving DecidableEq

namespace TwoBand

instance : Fintype TwoBand where
  elems := {.lower, .upper}
  complete := by intro band; cases band <;> simp

/-- Sum over the two branches. -/
theorem sum_band {M : Type*} [AddCommMonoid M] (f : TwoBand → M) :
    ∑ band : TwoBand, f band = f .lower + f .upper := by
  change ∑ band ∈ ({.lower, .upper} : Finset TwoBand), f band = _
  simp

/-- Interchange the two spectral branches. -/
def oppositeBand : TwoBand → TwoBand
  | .lower => .upper
  | .upper => .lower

@[simp] theorem oppositeBand_lower : oppositeBand .lower = .upper := rfl
@[simp] theorem oppositeBand_upper : oppositeBand .upper = .lower := rfl
@[simp] theorem oppositeBand_oppositeBand (band : TwoBand) :
    oppositeBand (oppositeBand band) = band := by
  cases band <;> rfl

/-- Sign of the energy relative to the common scalar shift. -/
noncomputable def bandSign : TwoBand → ℝ
  | .lower => -1
  | .upper => 1

@[simp] theorem bandSign_lower : bandSign .lower = -1 := rfl
@[simp] theorem bandSign_upper : bandSign .upper = 1 := rfl

@[simp] theorem bandSign_oppositeBand (band : TwoBand) :
    bandSign (oppositeBand band) = -bandSign band := by
  cases band <;> simp [oppositeBand, bandSign]

@[simp] theorem bandSign_sq (band : TwoBand) : bandSign band ^ 2 = 1 := by
  cases band <;> simp [bandSign]

/-- Either spectral branch has unit absolute sign. -/
theorem abs_bandSign (band : TwoBand) : |bandSign band| = 1 := by
  cases band <;> simp [bandSign]

/-- Sum over a branch and its opposite, independently of the chosen branch. -/
theorem sum_band_eq_add_oppositeBand {M : Type*} [AddCommMonoid M]
    (f : TwoBand → M) (band : TwoBand) :
    (∑ b, f b) = f band + f (oppositeBand band) := by
  cases band <;> simp only [sum_band, oppositeBand_lower, oppositeBand_upper, add_comm]

/-- Ordered two-band pairs split into diagonal and opposite-branch pairs. -/
theorem sum_band_pair_eq_diagonal_add_opposite {M : Type*} [AddCommMonoid M]
    (f : TwoBand → TwoBand → M) :
    (∑ i, ∑ j, f i j) = (∑ b, f b b) + ∑ b, f b (oppositeBand b) := by
  simp only [sum_band, oppositeBand_lower, oppositeBand_upper]
  ac_rfl

/-- The opposite branch is distinct. -/
theorem ne_oppositeBand (band : TwoBand) : band ≠ oppositeBand band := by
  cases band <;> decide

/-- A scalar-shifted signed energy has distinct branches away from degeneracy. -/
theorem shiftedEnergy_injective (ε E : ℝ) (hE : E ≠ 0) :
    Function.Injective (fun band : TwoBand => ε + bandSign band * E) := by
  intro a b hab
  cases a <;> cases b <;> try rfl
  all_goals exact (hE (by simp [bandSign] at hab; linarith)).elim

/-- The interband energy difference cancels the common scalar shift. -/
theorem shiftedEnergy_sub_oppositeBand (band : TwoBand) (ε E : ℝ) :
    (ε + bandSign band * E) -
        (ε + bandSign (oppositeBand band) * E) = 2 * bandSign band * E := by
  rw [bandSign_oppositeBand]
  ring

/-- Signed quadratic half-sums resolve the identity, including at zero splitting. -/
theorem sum_quadraticProjector_eq_one {A : Type*} [Ring A] [Algebra ℂ A]
    (H : A) (E : ℝ) :
    ∑ band : TwoBand, (1 / 2 : ℂ) • ((1 : A) + ((bandSign band / E : ℝ) : ℂ) • H) = 1 := by
  have h := Algebra.half_sum_add_neg (K := ℂ) (((-1 : ℂ) / (E : ℂ)) • H)
  simpa only [sum_band, bandSign_lower, bandSign_upper, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, neg_div, neg_smul, neg_neg] using h

/-- A quadratic element with nonzero splitting gives a complete orthogonal two-band family. -/
theorem quadraticProjector_completeOrthogonalIdempotents {A : Type*} [Ring A] [Algebra ℂ A]
    (H : A) (E : ℝ) (hE : E ≠ 0) (hquad : H * H = ((E ^ 2 : ℝ) : ℂ) • (1 : A)) :
    CompleteOrthogonalIdempotents
      (fun band : TwoBand => (1 / 2 : ℂ) • ((1 : A) + ((bandSign band / E : ℝ) : ℂ) • H)) := by
  let Q : TwoBand → A := fun band => ((bandSign band : ℂ) / (E : ℂ)) • H
  have hQ (band : TwoBand) : Q band * Q band = 1 :=
    Algebra.signed_normalization_mul_self H (E : ℂ) (bandSign band : ℂ)
      (by exact_mod_cast hE) (by simpa only [Complex.ofReal_pow] using hquad)
      (by exact_mod_cast bandSign_sq band)
  have hopp (i j : TwoBand) (hij : i ≠ j) : Q j = -Q i := by
    have hsign : (bandSign j : ℂ) = -(bandSign i : ℂ) := by
      cases i <;> cases j <;> simp_all [bandSign]
    simp only [Q, hsign, neg_div, neg_smul]
  have hcomplete : ∑ band : TwoBand, (1 / 2 : ℂ) • ((1 : A) + Q band) = 1 := by
    simpa only [Q, Complex.ofReal_div] using sum_quadraticProjector_eq_one H E
  simpa only [Q, Complex.ofReal_div] using
    (Algebra.involution_half_sums_completeOrthogonalIdempotents (K := ℂ) Q hQ hopp hcomplete)

end TwoBand
end QuantumTheory
