import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Scalar-potential T-matrix algebra

The impurity potential is a scalar multiple of the identity in an arbitrary (possibly
noncommutative) complex algebra. A supplied Green loop need not commute with other
operators. Invertibility of `1 - v • G` is an explicit assumption; no Born approximation,
geometric-series convergence, thermodynamic limit, or disorder ensemble is implied.
In a complex normed algebra the exact correction also admits a quadratic norm bound.
-/

namespace QuantumTheory.Transport

noncomputable section

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- Scalar-impurity T-matrix `v (1 - v G)⁻¹`, defined for a unit shift. -/
noncomputable def scalarImpurityTMatrix
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) : R :=
  strength • (↑(hinvertible.unit⁻¹) : R)

/-- Exact Lippmann–Schwinger equation `T = vI + vGT`; invertibility alone suffices. -/
theorem scalarImpurityTMatrix_fixedPoint
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    scalarImpurityTMatrix strength greenLoop hinvertible =
      strength • (1 : R) +
        strength • (greenLoop * scalarImpurityTMatrix strength greenLoop hinvertible) := by
  apply sub_eq_iff_eq_add.mp
  rw [← smul_mul_assoc, ← one_sub_mul, scalarImpurityTMatrix, mul_smul_comm,
    hinvertible.mul_val_inv]

/-- T-matrix difference at two Green loops. The ordered identity needs neither
conjugacy nor commuting loops and allows a complex scattering strength. -/
theorem scalarImpurityTMatrix_sub
    (strength : ℂ) (G₁ G₂ : R)
    (h₁ : IsUnit (1 - strength • G₁)) (h₂ : IsUnit (1 - strength • G₂)) :
    scalarImpurityTMatrix strength G₁ h₁ - scalarImpurityTMatrix strength G₂ h₂ =
      scalarImpurityTMatrix strength G₁ h₁ * (G₁ - G₂) * scalarImpurityTMatrix strength G₂ h₂ := by
  unfold scalarImpurityTMatrix
  rw [← Ring.inverse_of_isUnit h₁, ← Ring.inverse_of_isUnit h₂, ← smul_sub,
    Ring.inverse_sub_inverse (iff_of_true h₁ h₂), sub_sub_sub_cancel_left, ← smul_sub]
  simp only [smul_mul_assoc, mul_smul_comm]

/-- Exchange the two scattering amplitudes while holding the intermediate
operator fixed. The difference is cubic in T by the resolvent identity.
In particular the bare scalar Born product has no exchange-odd part. -/
theorem scalarImpurityTMatrix_exchange
    (u : ℂ) (G H V : R) (hG : IsUnit (1 - u • G)) (hH : IsUnit (1 - u • H)) :
    let T := scalarImpurityTMatrix u G hG
    let S := scalarImpurityTMatrix u H hH
    T * V * S - S * V * T =
      (T * (G - H) * S) * V * S - S * V * (T * (G - H) * S) := by
  intro T S
  have h : T - S = T * (G - H) * S := scalarImpurityTMatrix_sub u G H hG hH
  rw [← h, sub_mul, sub_mul, mul_sub, sub_sub_sub_cancel_right]

/-- Taking the adjoint of a real scalar impurity amplitude also supplies the
inverse witness for the adjoint loop. -/
theorem star_scalarImpurityTMatrix [StarRing R] [StarModule ℂ R]
    (u : ℝ) (G : R) (h : IsUnit (1 - (u : ℂ) • G)) :
    ∃ hA : IsUnit (1 - (u : ℂ) • star G),
      star (scalarImpurityTMatrix (u : ℂ) G h) =
        scalarImpurityTMatrix (u : ℂ) (star G) hA := by
  have hA : IsUnit (1 - (u : ℂ) • star G) := by
    simpa only [star_sub, star_one, star_smul, Complex.star_def, Complex.conj_ofReal] using h.star
  refine ⟨hA, ?_⟩
  unfold scalarImpurityTMatrix
  rw [← Ring.inverse_of_isUnit h, ← Ring.inverse_of_isUnit hA, star_smul, ← Ring.inverse_star,
    star_sub, star_one, star_smul, Complex.star_def, Complex.conj_ofReal]

/-- Optical theorem for real impurity strength, before division by `2i`.
Compare Špička, Lipavský and Morawetz, arXiv:cond-mat/9803076, after (59).
Here the advanced loop is the adjoint, not entrywise conjugation; neither
normality of the retarded loop nor an on-shell approximation is required. -/
theorem scalarImpurityTMatrix_sub_star [StarRing R] [StarModule ℂ R]
    (u : ℝ) (G : R) (h : IsUnit (1 - (u : ℂ) • G)) :
    let T := scalarImpurityTMatrix (u : ℂ) G h
    T - star T = T * (G - star G) * star T := by
  obtain ⟨hA, hT⟩ := star_scalarImpurityTMatrix u G h
  dsimp only
  rw [hT, scalarImpurityTMatrix_sub]

/-- A nonzero real impurity preserves and reflects the dissipative sign of its loop.
The signed regulator multiplies `−2 Im T = i (T − T†)`: use positive values for
retarded data and negative for advanced. Zero strength gives zero amplitude. -/
theorem scalarImpurityTMatrix_dissipative_iff [StarRing R] [StarModule ℂ R]
    [PartialOrder R] [StarOrderedRing R] (u : ℝ) (G : R) (h : IsUnit (1 - (u : ℂ) • G))
    (regulator : ℝ) :
    let T := scalarImpurityTMatrix (u : ℂ) G h
    let c := (regulator : ℂ) * Complex.I
    0 ≤ c • (T - star T) ↔ u = 0 ∨ 0 ≤ c • (G - star G) := by
  intro T c
  by_cases hu : u = 0
  · subst u
    simp [T, scalarImpurityTMatrix]
  have hT : IsUnit T := IsUnit.smul (isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu)).unit
    (Units.isUnit h.unit⁻¹)
  rw [or_iff_right hu, scalarImpurityTMatrix_sub_star u G h, ← smul_mul_assoc, ← mul_smul_comm]
  exact hT.star_right_conjugate_nonneg_iff

/-- Density-linear approximation `Σ_T = n_imp T` (Onoda–Sugimoto–Nagaosa,
arXiv:cond-mat/0605580, Eqs. (12)–(13)). The subscript 0 there means zero electric
field, not zero disorder. The loop is supplied, not solved from their Dyson equation (5). -/
noncomputable def scalarImpuritySelfEnergy (density strength : ℝ) (greenLoop : R)
    (hinvertible : IsUnit (1 - (strength : ℂ) • greenLoop)) : R :=
  (density : ℂ) • scalarImpurityTMatrix (strength : ℂ) greenLoop hinvertible

/-- Two exact scattering iterations separate the mean potential, the quadratic
term (Born for a clean loop) and all subsequent rescattering. -/
theorem scalarImpuritySelfEnergy_eq_meanPotential_add_quadratic_add_rescattering
    (density strength : ℝ) (greenLoop : R)
    (hinvertible : IsUnit (1 - (strength : ℂ) • greenLoop)) :
    scalarImpuritySelfEnergy density strength greenLoop hinvertible =
      ((density * strength : ℝ) : ℂ) • (1 : R) +
      ((density * strength ^ 2 : ℝ) : ℂ) • greenLoop +
      ((density * strength ^ 2 : ℝ) : ℂ) •
        (greenLoop ^ 2 * scalarImpurityTMatrix (strength : ℂ) greenLoop hinvertible) := by
  unfold scalarImpuritySelfEnergy
  have h := scalarImpurityTMatrix_fixedPoint (strength : ℂ) greenLoop hinvertible
  conv_lhs => rw [h, h]
  simp only [mul_add, mul_smul_comm, mul_one, smul_add, smul_smul, pow_two, mul_assoc,
    Complex.ofReal_mul, add_assoc]

end

open Asymptotics Filter Topology

/-- In every finite matrix dimension the shift is invertible near zero strength,
including at zero, without a choice of matrix norm. -/
theorem eventually_isUnit_scalarImpurityShiftMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (greenLoop : Matrix ι ι ℂ) :
    ∀ᶠ v : ℝ in 𝓝 0, IsUnit (1 - (v : ℂ) • greenLoop) := by
  have h : Continuous (fun v : ℝ => 1 - (v : ℂ) • greenLoop) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  simpa only [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] using
    h.matrix_det.continuousAt.eventually_ne (x := 0) (y := 0) (by simp)

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]

/-- A scalar impurity with a unit shift has a quadratic bare-potential remainder.
The bound keeps the full inverse-shift norm without a Born approximation. -/
theorem norm_scalarImpurityTMatrix_sub_bare_le
    (strength : ℂ) (greenLoop : R)
    (hinvertible : IsUnit (1 - strength • greenLoop)) :
    ‖scalarImpurityTMatrix strength greenLoop hinvertible - strength • (1 : R)‖ ≤
      ‖strength‖ ^ 2 * ‖greenLoop‖ * ‖(↑(hinvertible.unit⁻¹) : R)‖ := by
  rw [sub_eq_iff_eq_add'.mpr (scalarImpurityTMatrix_fixedPoint strength greenLoop hinvertible),
    norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans_eq ?_
  rw [scalarImpurityTMatrix, norm_smul]
  ring

/-- Weak-scattering expansion of the single-impurity T-matrix (Špička, Lipavský and
Morawetz, Eq. (41)) for a fixed Green loop. Keeping `n` powers of the strength gives a
remainder of order `n + 1`. In particular, `n = 2` retains the quadratic scattering term.
The inverse is ordinary near zero; this estimate is not uniform in the loop. -/
theorem scalarImpurityTMatrix_sub_series_isBigO [HasSummableGeomSeries R]
    (greenLoop : R) (n : ℕ) :
    (fun v : ℝ => (v : ℂ) • Ring.inverse (1 - (v : ℂ) • greenLoop) -
      ∑ k ∈ Finset.range n, (v : ℂ) ^ (k + 1) • greenLoop ^ k)
      =O[𝓝 0] (fun v : ℝ => v ^ (n + 1)) := by
  have hzero :
      Tendsto (fun strength : ℝ => -((strength : ℂ) • greenLoop)) (𝓝 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).smul_const greenLoop).neg
  have hinverse :=
    (NormedRing.inverse_add_norm_diff_nth_order (1 : Rˣ) n).comp_tendsto hzero
  have hloop : (fun v : ℝ => ‖-((v : ℂ) • greenLoop)‖) =O[𝓝 0] (fun v => v) := by
    refine isBigO_of_le' (c := ‖greenLoop‖) _ fun v => ?_
    simp [norm_smul, mul_comm]
  have hcast : (fun v : ℝ => (v : ℂ)) =O[𝓝 0] (fun v => v) :=
    isBigO_of_le _ fun v => by simp
  simpa [Function.comp_def, sub_eq_add_neg, smul_add, smul_neg, smul_eq_mul,
    smul_pow, Finset.smul_sum, smul_smul, pow_succ', -Complex.coe_smul] using
    hcast.smul (hinverse.trans (hloop.pow n))

end QuantumTheory.Transport
