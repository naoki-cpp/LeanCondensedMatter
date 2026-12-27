import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Vertex
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Operator
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Circular reduction by disk symmetry

The spin rotation diag(1,i) implements a quarter turn of momentum.
A half turn excludes both diagonal entries of the source. A quarter
turn also separates the two off-diagonal entries of the RA ladder.
-/

namespace QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField

noncomputable section

open QuantumTheory.Transport InternalSpace
open Complex (I)

local notation "Op" => (DiracHilbert →L[ℂ] DiracHilbert)
local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

private def U : Matrix2 := !![1, 0; 0, I]
private def V : Matrix2 := !![1, 0; 0, -I]

private theorem UV : U * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]

private theorem VU : V * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]

private def turn : Op →L[ℂ] Op :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => toOp U * M * toOp V
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }

private theorem turn_mul (A B : Op) : turn (A * B) = turn A * turn B := by
  change toOp U * (A * B) * toOp V = toOp U * A * toOp V * (toOp U * B * toOp V)
  have h : toOp V * toOp U = 1 := by rw [← map_mul, VU, map_one]
  simp only [← mul_assoc]
  rw [mul_assoc (toOp U * A) (toOp V) (toOp U), h, mul_one]

private theorem turn_op (M : Matrix2) : turn (toOp M) = toOp (U * M * V) := by
  rw [map_mul, map_mul]
  rfl

private theorem turn_entries (M : Matrix2) :
    turn (toOp M) = toOp !![M 0 0, -I * M 0 1; I * M 1 0, M 1 1] := by
  rw [turn_op]
  apply congrArg (fun N : Matrix2 => toOp N)
  ext i j
  simp only [U, V, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring_nf
  simp

private theorem turn_spin :
    turn (toOp 1) = toOp 1 ∧ turn (toOp pauliX) = toOp pauliY ∧
      turn (toOp pauliY) = -toOp pauliX ∧ turn (toOp pauliZ) = toOp pauliZ ∧
      turn raising = (-I) • raising ∧ turn lowering = I • lowering := by
  rw [turn_op, mul_one, UV]
  simp only [raising, lowering, turn_entries, ← map_neg, ← map_smul]
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> apply congrArg (fun N : Matrix2 => toOp N) <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

variable (D : OnodaField) (E : ℝ)

private theorem green_turn (s : SpectralSide) (x y : ℝ) :
    D.response.green s (-y) x E = turn (D.response.green s x y E) := by
  obtain ⟨h1, hx, hy, hz, _⟩ := turn_spin
  have he : D.shift s (-y) x E = U * D.shift s x y E * V := by
    apply (toOp).injective
    change toOp (D.shift s (-y) x E) = toOp (U * D.shift s x y E * V)
    rw [← turn_op]
    have hS : turn (toOp (D.selfEnergy s E)) = toOp (D.selfEnergy s E) := by
      have hZ : turn (toOp sigmaZ) = toOp sigmaZ := hz
      cases s <;> simp only [selfEnergy, map_add, map_smul, h1, hZ]
    have ht : RashbaExchange.kineticEnergy D.slice.toRashba (-y) x =
        RashbaExchange.kineticEnergy D.slice.toRashba x y := by
      rw [RashbaExchange.kineticEnergy, RashbaExchange.kineticEnergy, neg_sq, add_comm]
    simp only [shift, RashbaExchange.hamiltonian, pauliCombination_eq_components, ht,
      RashbaExchange.rashbaPauliCoefficients, map_sub, map_smul, map_add, hS, h1, hx, hy,
      hz, Complex.ofReal_mul, Complex.ofReal_neg]
    module
  change toOp ((D.shift s (-y) x E)⁻¹) = turn (toOp ((D.shift s x y E)⁻¹))
  rw [turn_op, he, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv VU,
    Matrix.inv_eq_right_inv UV, mul_assoc]

private theorem current_half (j : Fin 2) (x y : ℝ) :
    D.response.current j (-x) (-y) = -turn (turn (D.response.current j x y)) := by
  obtain ⟨h1, hx, hy, _⟩ := turn_spin
  by_cases hj : j = 0 <;>
    simp only [response, RashbaExchange.velocityBoundedOperator, RashbaExchange.velocityOperator,
      hj, ite_true, ite_false, map_smul, map_add, map_sub, map_neg, h1, hx, hy,
      neg_div, Complex.ofReal_neg] <;> module

private theorem disk_quarter (P : ℝ) (f : ℝ → ℝ → Op) :
    diskIntegral P f = diskIntegral P (fun x y => f (-y) x) := by
  unfold diskIntegral
  apply intervalIntegral.integral_congr
  intro p _
  let g := fun θ : ℝ => f (p * Real.cos θ) (p * Real.sin θ)
  have hg : Function.Periodic g (2 * Real.pi) := by
    intro θ
    simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have h : (∫ θ in (0 : ℝ)..(2 * Real.pi), g θ) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), g (θ + Real.pi / 2) := by
    rw [intervalIntegral.integral_comp_add_right, add_comm (2 * Real.pi)]
    simpa only [zero_add] using hg.intervalIntegral_add_eq 0 (Real.pi / 2)
  simpa only [g, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg] using
    congrArg (fun z : Op => (p : ℂ) • z) h

private theorem moment_map (L : Op →L[ℂ] Op) {f : ℝ → ℝ → Op}
    (hf : DiskIntegrable D.cutoff f) :
    L (D.moment f) = D.moment (fun x y => L (f x y)) := by
  unfold moment diskIntegral
  rw [map_smul, map_smul, ← L.intervalIntegral_comp_comm hf.2]
  congr 2
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [map_smul, L.intervalIntegral_comp_comm (hf.1 p hp)]

private theorem offdiag (X : Op) (h : turn (turn X) = -X) :
    ∃ b c : ℂ, X = b • raising + c • lowering := by
  have surj : Function.Surjective (fun A : Matrix2 => toOp A) := (toOp).surjective
  obtain ⟨M, rfl⟩ := surj X
  rw [turn_entries, turn_entries, ← map_neg] at h
  have h0 := congrArg (fun A : Matrix2 => A 0 0) ((toOp).injective h)
  have h1 := congrArg (fun A : Matrix2 => A 1 1) ((toOp).injective h)
  change M 0 0 = -(M 0 0) at h0
  change M 1 1 = -(M 1 1) at h1
  refine ⟨M 0 1, M 1 0, ?_⟩
  rw [raising, lowering, ← map_smul, ← map_smul, ← map_add]
  apply congrArg (fun A : Matrix2 => toOp A)
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h0 / 2
  · linear_combination h1 / 2

private theorem source_form (j : Fin 2) (hf : DiskIntegrable D.cutoff (D.surface j E 0)) :
    ∃ b c : ℂ, D.moment (D.surface j E 0) = b • raising + c • lowering := by
  apply offdiag
  change (turn.comp turn) (D.moment (D.surface j E 0)) = _
  rw [D.moment_map _ hf]
  have he : (fun x y => (turn.comp turn) (D.surface j E 0 x y)) =
      fun x y => -(D.surface j E 0 (-x) (-y)) := by
    funext x y
    have hg (s : SpectralSide) : D.response.green s (-x) (-y) E =
        turn (turn (D.response.green s x y E)) := by
      rw [D.green_turn, D.green_turn]
    simp only [ContinuousLinearMap.comp_apply, surface, surfaceGreen, hg, D.current_half,
      turn_mul, map_add, map_neg, map_smul, smul_neg, neg_mul, mul_neg,
      zero_sub, neg_neg, ← neg_add]
    rw [neg_add, neg_neg]
  rw [he]
  unfold moment
  conv_rhs =>
    rw [disk_quarter, disk_quarter]
  simp only [diskIntegral, intervalIntegral.integral_neg, smul_neg]

private theorem pair_form {X : Op} {z : ℂ} (hz : z ^ 2 = -1) (ht : turn X = z • X)
    (hf : DiskIntegrable D.cutoff (D.pair E X)) :
    ∃ b c : ℂ, D.moment (D.pair E X) = b • raising + c • lowering ∧
      -I * b = z * b ∧ I * c = z * c := by
  have he : turn (D.moment (D.pair E X)) = z • D.moment (D.pair E X) := by
    rw [D.moment_map turn hf]
    conv_rhs =>
      unfold moment
      rw [disk_quarter]
    have h : (fun x y => turn (D.pair E X x y)) =
        fun x y => z • D.pair E X (-y) x := by
      funext x y
      simp only [pair, D.green_turn, turn_mul, ht, mul_smul_comm, smul_mul_assoc]
    rw [h]
    unfold moment diskIntegral
    simp only [intervalIntegral.integral_smul, smul_comm _ z]
  obtain ⟨b, c, h⟩ := offdiag (D.moment (D.pair E X)) (by
    rw [he, map_smul, he, smul_smul, ← sq, hz, neg_one_smul])
  refine ⟨b, c, h, ?_⟩
  obtain ⟨_, _, _, _, hr, hl⟩ := turn_spin
  rw [h, map_add, map_smul, map_smul, hr, hl, smul_add] at he
  simp only [raising, lowering, ← map_smul, ← map_add] at he
  have h0 := congrArg (fun A : Matrix2 => A 0 1) ((toOp).injective he)
  have h1 := congrArg (fun A : Matrix2 => A 1 0) ((toOp).injective he)
  simpa [mul_comm] using And.intro h0 h1

/-- The required circular reduction follows from disk symmetry alone.
No assumption on the shape of the integrated source or kernel is needed. -/
theorem exists_circularMoments
    (hf : ∀ j, DiskIntegrable D.cutoff (D.surface j E 0))
    (hg : DiskIntegrable D.cutoff (D.pair E raising))
    (hh : DiskIntegrable D.cutoff (D.pair E lowering)) :
    ∃ (b c : Fin 2 → ℂ) (k l : ℂ), ∀ j, D.CircularMoments j E (b j) (c j) k l := by
  obtain ⟨_, _, _, _, hr, hl⟩ := turn_spin
  choose b c h using fun j => D.source_form E j (hf j)
  obtain ⟨k, a, hk, _, ha⟩ := D.pair_form E (by rw [neg_sq, Complex.I_sq]) hr hg
  obtain ⟨d, l, hl', hd, _⟩ := D.pair_form E Complex.I_sq hl hh
  have ha' : a = 0 := by
    rw [neg_mul] at ha
    apply (mul_eq_zero.mp (show I * a = 0 by linear_combination ha / 2)).resolve_left
    exact Complex.I_ne_zero
  have hd' : d = 0 := by
    rw [neg_mul] at hd
    apply (mul_eq_zero.mp (show I * d = 0 by linear_combination -hd / 2)).resolve_left
    exact Complex.I_ne_zero
  exact ⟨b, c, k, l, fun j => ⟨hf j, hg, hh, h j, by simpa [ha'] using hk,
    by simpa [hd'] using hl'⟩⟩

end
end QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField
