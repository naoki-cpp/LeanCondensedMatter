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
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => sum_band_eq_add_oppositeBand (f i) i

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

theorem bandSign_ne_zero (band : TwoBand) : bandSign band ≠ 0 := by
  cases band <;> simp

/-- At a degeneracy the two band weights are taken equal, giving half the
identity on each branch. The projector identities require nonzero splitting. -/
noncomputable def projectorCoefficient (band : TwoBand) (E : ℝ) : ℝ :=
  if E = 0 then 0 else bandSign band / E

theorem projectorCoefficient_eq (band : TwoBand) {E : ℝ} (hE : E ≠ 0) :
    projectorCoefficient band E = bandSign band / E :=
  ite_eq_right hE

/-- Signed quadratic half-sums resolve the identity away from degeneracy. -/
theorem sum_quadraticProjector_eq_one {A : Type*} [Ring A] [Algebra ℂ A]
    (H : A) (E : ℝ) (_hE : E ≠ 0) :
    ∑ band : TwoBand, (1 / 2 : ℂ) • ((1 : A) + ((bandSign band / E : ℝ) : ℂ) • H) = 1 := by
  have h := Algebra.half_sum_add_neg (K := ℂ) (((-1 : ℂ) / (E : ℂ)) • H)
  simpa only [sum_band, bandSign_lower, bandSign_upper, Complex.ofReal_div,
    Complex.ofReal_neg, Complex.ofReal_one, neg_div, neg_smul, neg_neg] using h

/-- The scalar shift changes the two energies but not the signed projectors. For the
two-level Hamiltonian see [Qi–Wu–Zhang, Eqs. (1), (A1)](https://arxiv.org/pdf/cond-mat/0505308#page=7). -/
theorem shifted_mul_quadraticProjector {A : Type*} [Ring A] [Algebra ℂ A]
    (H : A) (ε E : ℝ) (band : TwoBand) (hE : E ≠ 0) (hquad : H * H = ((E ^ 2 : ℝ) : ℂ) • (1 : A)) :
    let P := (1 / 2 : ℂ) • ((1 : A) + ((bandSign band / E : ℝ) : ℂ) • H)
    ((ε : ℂ) • (1 : A) + H) * P = ((ε + bandSign band * E : ℝ) : ℂ) • P := by
  simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div] using
    Algebra.quadratic_shift_mul_signed_half_sum H (E : ℂ) (ε : ℂ) (bandSign band : ℂ)
      (by exact_mod_cast hE) (by simpa only [Complex.ofReal_pow] using hquad)
      (by exact_mod_cast bandSign_sq band)

/-- A quadratic element with nonzero splitting gives a complete orthogonal two-band family. -/
theorem quadraticProjector_completeOrthogonalIdempotents {A : Type*} [Ring A] [Algebra ℂ A]
    (H : A) (E : ℝ) (hE : E ≠ 0) (hquad : H * H = ((E ^ 2 : ℝ) : ℂ) • (1 : A)) :
    CompleteOrthogonalIdempotents
      (fun band : TwoBand => (1 / 2 : ℂ) • ((1 : A) + ((bandSign band / E : ℝ) : ℂ) • H)) := by
  refine Algebra.involution_half_sums_completeOrthogonalIdempotents (K := ℂ)
    (fun band : TwoBand => ((bandSign band / E : ℝ) : ℂ) • H) ?_ ?_
    (sum_quadraticProjector_eq_one H E hE)
  · intro band
    rw [Complex.ofReal_div]
    exact Algebra.signed_normalization_mul_self H (E : ℂ) (bandSign band : ℂ)
      (by exact_mod_cast hE) (by simpa only [Complex.ofReal_pow] using hquad)
      (by exact_mod_cast bandSign_sq band)
  · intro i j hij
    cases i <;> cases j <;> simp_all [neg_div]

end TwoBand
end QuantumTheory
