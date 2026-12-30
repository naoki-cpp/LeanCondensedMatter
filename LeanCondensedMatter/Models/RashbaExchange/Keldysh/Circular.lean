import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Vertex
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Operator
import LeanCondensedMatter.Models.RashbaExchange.TMatrix
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.Transport.Keldysh.Disk
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Circular reduction by disk symmetry

The spin rotation diag(1,i) implements a quarter turn of momentum.
A half turn excludes both diagonal entries of the source. A quarter
turn separates the two off-diagonal entries of the RA ladder and fixes
the phase of each current. Taking adjoints relates the two channels.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse

noncomputable section

open MeasureTheory

open QuantumTheory.Transport.Keldysh
open QuantumTheory.Transport InternalSpace ContinuousLinearMap
open Complex (I)

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

private def U : PauliMatrix := !![1, 0; 0, I]
private def V : PauliMatrix := !![1, 0; 0, -I]

private theorem UV : U * V = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]

private theorem VU : V * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_two]

private def turn : PauliOperator →L[ℂ] PauliOperator :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => toOp U * M * toOp V
      map_add' := by intros; simp only [mul_add, add_mul]
      map_smul' := by intros; simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }

private theorem turn_mul (A B : PauliOperator) : turn (A * B) = turn A * turn B := by
  change toOp U * (A * B) * toOp V = toOp U * A * toOp V * (toOp U * B * toOp V)
  have h : toOp V * toOp U = 1 := by rw [← map_mul, VU, map_one]
  simp only [← mul_assoc]
  rw [mul_assoc (toOp U * A) (toOp V) (toOp U), h, mul_one]

private theorem turn_op (M : PauliMatrix) : turn (toOp M) = toOp (U * M * V) := by
  rw [map_mul, map_mul]
  rfl

private theorem turn_entries (M : PauliMatrix) :
    turn (toOp M) = toOp !![M 0 0, -I * M 0 1; I * M 1 0, M 1 1] := by
  rw [turn_op]
  apply congrArg (fun N : PauliMatrix => toOp N)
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
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_⟩ <;> apply congrArg (fun N : PauliMatrix => toOp N) <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ]

variable (D : FieldResponse) (E : ℝ)

private theorem green_turn (s : SpectralSide) (x y : ℝ) :
    D.response.green s (-y, x) E = turn (D.response.green s (x, y) E) := by
  obtain ⟨h1, hx, hy, hz, _⟩ := turn_spin
  have he : D.shift s (-y) x E = U * D.shift s x y E * V := by
    apply (toOp).injective
    change toOp (D.shift s (-y) x E) = toOp (U * D.shift s x y E * V)
    rw [← turn_op]
    have hS : turn (toOp (D.selfEnergy s E)) = toOp (D.selfEnergy s E) := by
      have hZ : turn (toOp pauliZ) = toOp pauliZ := hz
      cases s <;> simp only [selfEnergy, map_add, map_smul, h1, hZ]
    have ht : kineticEnergy D.params (-y) x = kineticEnergy D.params x y := by
      have hm := D.params.effectiveMass_ne_zero
      rw [kineticEnergy, kineticEnergy, neg_sq, add_comm]
    simp only [shift, hamiltonian, pauliCombination_eq_components, ht,
      rashbaPauliCoefficients, map_sub, map_smul, map_add, hS, h1, hx, hy,
      hz, Complex.ofReal_mul, Complex.ofReal_neg]
    module
  have hu : IsUnit U := ⟨⟨U, V, UV, VU⟩, rfl⟩
  have hv : IsUnit V := ⟨⟨V, U, VU, UV⟩, rfl⟩
  by_cases h : IsUnit (D.shift s x y E)
  · have ht : IsUnit (D.shift s (-y) x E) := by rw [he]; exact (hu.mul h).mul hv
    apply left_inv_eq_right_inv (D.green_inverse ht).2
    rw [map_one] at h1
    rw [he, ← turn_op, ← turn_mul, (D.green_inverse h).1, h1]
  · have ht : ¬IsUnit (D.shift s (-y) x E) := by
      intro hrot
      apply h
      have hback := (hv.mul hrot).mul hu
      rw [he, ← mul_assoc, ← mul_assoc, VU, one_mul, mul_assoc, VU, mul_one] at hback
      exact hback
    have hz (a b : ℝ) (hn : ¬IsUnit (D.shift s a b E)) :
        D.response.green s (a, b) E = 0 := by
      classical
      change (if IsUnit (D.shift s a b E) then toOp ((D.shift s a b E)⁻¹) else 0) = 0
      exact ite_eq_right hn
    rw [hz _ _ ht, hz _ _ h, map_zero]

private theorem current_turn (x y : ℝ) :
    D.response.current 1 (-y, x) = turn (D.response.current 0 (x, y)) := by
  have hm := D.params.effectiveMass_ne_zero
  obtain ⟨h1, _, hy, _⟩ := turn_spin
  simp only [response, velocityBoundedOperator, velocityOperator,
    one_ne_zero, ite_false, ite_true, map_smul, map_add, map_sub, h1, hy, smul_neg, sub_neg_eq_add]

private theorem current_half (j : Fin 2) (x y : ℝ) :
    D.response.current j (-x, -y) = -turn (turn (D.response.current j (x, y))) := by
  have hm := D.params.effectiveMass_ne_zero
  obtain ⟨h1, hx, hy, _⟩ := turn_spin
  by_cases hj : j = 0 <;>
    simp only [response, velocityBoundedOperator, velocityOperator,
      hj, ite_true, ite_false, map_smul, map_add, map_sub, map_neg, h1, hx, hy,
      neg_div, Complex.ofReal_neg] <;> module

private theorem disk_quarter {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {P : ℝ} {f : ℝ → ℝ → W} (hf : DiskIntegrable P f) :
    ∃ hr : DiskIntegrable P (fun x y => f (-y) x),
      diskIntegral P f hf = diskIntegral P (fun x y => f (-y) x) hr := by
  have h₂ : (2 : ℝ) ≠ 0 := two_ne_zero
  let g (p θ : ℝ) := f (p * Real.cos θ) (p * Real.sin θ)
  have hg (p : ℝ) : Function.Periodic (g p) (2 * Real.pi) := by
    intro θ
    simp only [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hi (p : ℝ) (hp : p ∈ Set.uIcc 0 P) (a b : ℝ) :
      IntervalIntegrable (g p) volume a b :=
    (hg p).intervalIntegrable₀ (mul_ne_zero h₂ Real.pi_ne_zero) (hf.angular p hp) a b
  have ht (p : ℝ) (hp : p ∈ Set.uIcc 0 P) :
      IntervalIntegrable (fun θ => g p (θ + Real.pi / 2)) volume 0 (2 * Real.pi) :=
    (IntervalIntegrable.comp_add_right_iff).mpr (hi p hp _ _)
  have hrot (p : ℝ) (hp : p ∈ Set.uIcc 0 P) :
      IntervalIntegrable (fun θ => f (-(p * Real.sin θ)) (p * Real.cos θ))
        volume 0 (2 * Real.pi) := by
    simpa only [g, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg] using ht p hp
  have he (p : ℝ) (hp : p ∈ Set.uIcc 0 P) :
      (p : ℂ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) =
        (p : ℂ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), f (-(p * Real.sin θ)) (p * Real.cos θ)) := by
    have _hi := ht p hp
    have h : (∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), g p (θ + Real.pi / 2) := by
      rw [intervalIntegral.integral_comp_add_right, add_comm (2 * Real.pi)]
      simpa only [zero_add] using (hg p).intervalIntegral_add_eq 0 (Real.pi / 2)
    simpa only [g, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, mul_neg] using
      congrArg (fun z : W => (p : ℂ) • z) h
  have hr : DiskIntegrable P (fun x y => f (-y) x) := by
    exact ⟨hrot, hf.radial.congr fun p hp => he p (Set.Ioc_subset_Icc_self hp)⟩
  exact ⟨hr, intervalIntegral.integral_congr he⟩

private theorem moment_map (L : PauliOperator →L[ℂ] PauliOperator) {f : ℝ → ℝ → PauliOperator}
    (hf : DiskIntegrable D.cutoff f) :
    ∃ hg : DiskIntegrable D.cutoff (fun x y => L (f x y)),
      L (D.moment f hf) = D.moment (fun x y => L (f x y)) hg := by
  have hi {a b : ℝ} {g : ℝ → PauliOperator} (h : IntervalIntegrable g volume a b) :
      IntervalIntegrable (fun x => L (g x)) volume a b :=
    ⟨L.integrable_comp h.1, L.integrable_comp h.2⟩
  have _hangle (p : ℝ) (hp : p ∈ Set.uIcc 0 D.cutoff) :
      IntervalIntegrable (fun θ => L (f (p * Real.cos θ) (p * Real.sin θ)))
        volume 0 (2 * Real.pi) := hi (hf.angular p hp)
  have _hL : IntervalIntegrable (fun p : ℝ => L ((p : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      f (p * Real.cos θ) (p * Real.sin θ))) volume 0 D.cutoff := hi hf.radial
  have _hradial : IntervalIntegrable (fun p : ℝ => (p : ℂ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), L (f (p * Real.cos θ) (p * Real.sin θ)))
      volume 0 D.cutoff := by
    apply (hi hf.radial).congr
    intro p hp
    have _hli := _hangle p (Set.Ioc_subset_Icc_self hp)
    dsimp only
    rw [map_smul, L.intervalIntegral_comp_comm (hf.angular p (Set.Ioc_subset_Icc_self hp))]
  refine ⟨⟨_hangle, _hradial⟩, ?_⟩
  unfold moment diskIntegral
  rw [map_smul, map_smul, ← L.intervalIntegral_comp_comm hf.2]
  congr 2
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [map_smul, L.intervalIntegral_comp_comm (hf.1 p hp)]

private theorem offdiag (X : PauliOperator) (h : turn (turn X) = -X) :
    ∃ b c : ℂ, X = b • raising + c • lowering := by
  have surj : Function.Surjective (fun A : PauliMatrix => toOp A) := (toOp).surjective
  obtain ⟨M, rfl⟩ := surj X
  rw [turn_entries, turn_entries, ← map_neg] at h
  have h0 := congrArg (fun A : PauliMatrix => A 0 0) ((toOp).injective h)
  have h1 := congrArg (fun A : PauliMatrix => A 1 1) ((toOp).injective h)
  change M 0 0 = -(M 0 0) at h0
  change M 1 1 = -(M 1 1) at h1
  refine ⟨M 0 1, M 1 0, ?_⟩
  simp only [raising, lowering, ← map_smul, ← map_add]
  apply congrArg (fun A : PauliMatrix => toOp A)
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  · linear_combination h0 / 2
  · linear_combination h1 / 2

private theorem source_form (j : Fin 2) (hf : DiskIntegrable D.cutoff (D.surface j E 0)) :
    ∃ b c : ℂ, D.moment (D.surface j E 0) hf = b • raising + c • lowering := by
  apply offdiag
  change (turn.comp turn) (D.moment (D.surface j E 0) hf) = _
  obtain ⟨hm, hmap⟩ := D.moment_map (turn.comp turn) hf
  rw [hmap]
  have he : (fun x y => (turn.comp turn) (D.surface j E 0 x y)) =
      fun x y => -(D.surface j E 0 (-x) (-y)) := by
    funext x y
    have hg (s : SpectralSide) : D.response.green s (-x, -y) E =
        turn (turn (D.response.green s (x, y) E)) := by
      rw [D.green_turn, D.green_turn]
    simp only [ContinuousLinearMap.comp_apply, surface, surfaceGreen, hg, D.current_half,
      turn_mul, map_add, map_neg, map_smul, smul_neg, neg_mul, mul_neg,
      zero_sub, neg_neg, ← neg_add]
    rw [neg_add, neg_neg]
  unfold moment
  obtain ⟨hr, h₁⟩ := disk_quarter hf
  obtain ⟨hs, h₂⟩ := disk_quarter hr
  rw [diskIntegral_congr hm hs.neg he, h₁, h₂, diskIntegral_neg hs, smul_neg, smul_neg]

private theorem pair_form {X : PauliOperator} {z : ℂ} (hz : z ^ 2 = -1) (ht : turn X = z • X)
    (hf : DiskIntegrable D.cutoff (D.pair E X)) :
    ∃ b c : ℂ, D.moment (D.pair E X) hf = b • raising + c • lowering ∧
      -I * b = z * b ∧ I * c = z * c := by
  have he : turn (D.moment (D.pair E X) hf) = z • D.moment (D.pair E X) hf := by
    obtain ⟨hm, hmap⟩ := D.moment_map turn hf
    obtain ⟨hr, hrot⟩ := disk_quarter hf
    rw [hmap]
    have h : (fun x y => turn (D.pair E X x y)) =
        fun x y => z • D.pair E X (-y) x := by
      funext x y
      simp only [pair, D.green_turn, turn_mul, ht, mul_smul_comm, smul_mul_assoc]
    unfold moment
    rw [diskIntegral_congr hm (hr.smul z) h, hrot, diskIntegral_smul hr, smul_comm _ z,
      smul_comm _ z]
  obtain ⟨b, c, h⟩ := offdiag (D.moment (D.pair E X) hf) (by
    rw [he, map_smul, he, smul_smul, ← sq, hz, neg_one_smul])
  refine ⟨b, c, h, ?_⟩
  obtain ⟨_, _, _, _, hr, hl⟩ := turn_spin
  rw [h, map_add, map_smul, map_smul, hr, hl, smul_add] at he
  simp only [raising, lowering, ← map_smul, ← map_add] at he
  have h0 := congrArg (fun A : PauliMatrix => A 0 1) ((toOp).injective he)
  have h1 := congrArg (fun A : PauliMatrix => A 1 0) ((toOp).injective he)
  simpa [mul_comm] using And.intro h0 h1

private theorem trace_turn (X : PauliOperator) :
    finiteDimensionalOperatorTrace (turn X) = finiteDimensionalOperatorTrace X := by
  rw [show turn X = toOp U * X * toOp V from rfl, finiteDimensionalOperatorTrace_mul_comm,
    ← mul_assoc, ← map_mul, VU, map_one, one_mul]

private theorem source_turn (hf : DiskIntegrable D.cutoff (D.surface 0 E 0))
    (hg : DiskIntegrable D.cutoff (D.surface 1 E 0)) :
    D.moment (D.surface 1 E 0) hg = turn (D.moment (D.surface 0 E 0) hf) := by
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  obtain ⟨hm, hmap⟩ := D.moment_map turn hf
  obtain ⟨hr, hrot⟩ := disk_quarter hg
  rw [hmap]
  unfold moment
  rw [hrot]
  apply congrArg (_ • ·)
  apply congrArg (_ • ·)
  apply diskIntegral_congr
  simp only [surface, surfaceGreen, D.green_turn, D.current_turn, turn_mul,
    map_add, map_sub, map_zero, map_smul]

/-- The upper circular source acquires the phase −i under a quarter turn. -/
theorem source_quarter {b c : Fin 2 → ℂ} {k l : ℂ}
    (h : ∀ j, D.CircularMoments j E (b j) (c j) k l) :
    b 1 = -I * b 0 := by
  have ht := D.source_turn E (h 0).source_integrable (h 1).source_integrable
  obtain ⟨_, _, _, _, hr, hl⟩ := turn_spin
  rw [(h 1).source, (h 0).source, map_add, map_smul, map_smul, hr, hl] at ht
  simp only [raising, lowering, ← map_smul, ← map_add] at ht
  simpa [mul_comm] using congrArg (fun A : PauliMatrix => A 0 1) ((toOp).injective ht)

/-- The measured current has the opposite phase because the trace pairs
the upper insertion with the lower entry of the current. -/
theorem responseIntegral_quarter
    (hi : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair E raising))) :
    D.responseIntegral 1 (D.pair E raising) (hi 1) = I * D.responseIntegral 0 (D.pair E raising) (hi 0) := by
  have ht : (fun x y => D.measured 1 (D.pair E raising) (-y) x) =
      fun x y => I * D.measured 0 (D.pair E raising) x y := by
    funext x y
    have h := trace_turn (D.response.current 0 (x, y) * D.pair E raising x y)
    obtain ⟨_, _, _, _, hr, _⟩ := turn_spin
    simp only [pair, turn_mul, hr, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] at h
    simp only [measured, pair, D.current_turn, D.green_turn]
    rw [← h]
    ring_nf
    simp
  unfold responseIntegral diskConductivity
  obtain ⟨hr, hrot⟩ := disk_quarter (hi 1)
  rw [hrot, diskIntegral_congr hr ((hi 0).smul I) ht, mul_left_comm I]
  exact congrArg (_ * ·) (diskIntegral_smul (hi 0) I)

section Adjoint

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  [StarAddMonoid W] [NormedStarGroup W] [StarModule ℝ W] [CompleteSpace W]

omit [CompleteSpace W] in
private theorem intervalIntegrable_star {u v : ℝ} {g : ℝ → W}
    (hi : IntervalIntegrable g volume u v) :
    IntervalIntegrable (fun t => star (g t)) volume u v := by
  let L : W ≃ₗᵢ[ℝ] W := starₗᵢ ℝ
  exact ⟨L.integrable_comp_iff.mpr hi.1, L.integrable_comp_iff.mpr hi.2⟩

private theorem interval_star {u v : ℝ} {g : ℝ → W} (hi : IntervalIntegrable g volume u v) :
    have _hs := intervalIntegrable_star hi
    star (∫ t in u..v, g t) = ∫ t in u..v, star (g t) := by
  intro hs
  have _hi : IntervalIntegrable (fun t => (starₗᵢ ℝ : W ≃ₗᵢ[ℝ] W).toLinearIsometry (g t))
      volume u v := hs
  exact ((starₗᵢ ℝ : W ≃ₗᵢ[ℝ] W).toLinearIsometry.intervalIntegral_comp_comm g).symm

variable [StarModule ℂ W]

private theorem diskIntegrable_star {P : ℝ} {f : ℝ → ℝ → W} (hf : DiskIntegrable P f) :
    DiskIntegrable P (fun x y => star (f x y)) := by
  have ha (p : ℝ) (hp : p ∈ Set.uIcc 0 P) :
      IntervalIntegrable (fun θ => star (f (p * Real.cos θ) (p * Real.sin θ)))
        volume 0 (2 * Real.pi) := intervalIntegrable_star (hf.angular p hp)
  refine ⟨ha, ?_⟩
  apply (intervalIntegrable_star hf.radial).congr
  intro p hp
  have _ha := ha p (Set.Ioc_subset_Icc_self hp)
  dsimp only
  rw [star_smul, interval_star (hf.angular p (Set.Ioc_subset_Icc_self hp))]
  simp

private theorem disk_star {P : ℝ} {f : ℝ → ℝ → W} (hf : DiskIntegrable P f) :
    star (diskIntegral P f hf) = diskIntegral P (fun x y => star (f x y)) (diskIntegrable_star hf) := by
  have _hs : IntervalIntegrable (fun t : ℝ => star ((t : ℂ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (t * Real.cos θ) (t * Real.sin θ))) volume 0 P :=
    intervalIntegrable_star hf.radial
  have _hi := (diskIntegrable_star hf).radial
  have _ha := (diskIntegrable_star hf).angular
  unfold diskIntegral
  rw [interval_star hf.radial]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [star_smul, interval_star (hf.angular p hp)]
  simp

end Adjoint

private theorem on_disk {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] (sol : D.SolvesAt E) (f g : ℝ → ℝ → W) (hf : DiskIntegrable D.cutoff f)
    (he : ∀ x y, IsUnit (D.shift .retarded x y E) →
      IsUnit (D.shift .advanced x y E) → f x y = g x y) :
    ∃ hg : DiskIntegrable D.cutoff g, diskIntegral D.cutoff f hf = diskIntegral D.cutoff g hg := by
  have h (p : ℝ) (hp : p ∈ Set.uIcc 0 D.cutoff) (θ : ℝ) :
      f (p * Real.cos θ) (p * Real.sin θ) = g (p * Real.cos θ) (p * Real.sin θ) :=
    he _ _ ((D.equilibrium sol .retarded).1 p hp θ) ((D.equilibrium sol .advanced).1 p hp θ)
  have radial (p : ℝ) (hp : p ∈ Set.uIcc 0 D.cutoff) :
      (p : ℂ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)) =
      (p : ℂ) • (∫ θ in (0 : ℝ)..(2 * Real.pi), g (p * Real.cos θ) (p * Real.sin θ)) := by
    simp_rw [h p hp]
  refine ⟨⟨?_, ?_⟩, intervalIntegral.integral_congr radial⟩
  · exact fun p hp => (hf.1 p hp).congr (fun θ _ => h p hp θ)
  · exact hf.2.congr (fun p hp => radial p (Set.Ioc_subset_Icc_self hp))

private theorem star_green (x y : ℝ) (hr : IsUnit (D.shift .retarded x y E))
    (ha : IsUnit (D.shift .advanced x y E)) :
    star (D.response.green .retarded (x, y) E) = D.response.green .advanced (x, y) E := by
  have hZ : star pauliZ = pauliZ := (pauliBasis_isHermitian .z).isSelfAdjoint.star_eq
  have hs : star (D.selfEnergy .retarded E) = D.selfEnergy .advanced E := by
    rw [selfEnergy, star_add, star_smul, star_smul, star_one, hZ]
    rfl
  have he : star (D.shift .retarded x y E) = D.shift .advanced x y E := by
    simp only [shift, star_sub, star_smul, star_one, hs,
      (hamiltonian_isHermitian D.params x y).isSelfAdjoint.star_eq,
      star_spectralParameter]
    rfl
  have hl := congrArg star (D.green_inverse hr).1
  rw [star_mul, ← map_star, he, star_one] at hl
  exact left_inv_eq_right_inv hl (D.green_inverse ha).1

private theorem star_current (j : Fin 2) (x y : ℝ) :
    star (D.response.current j (x, y)) = D.response.current j (x, y) := by
  have hm := D.params.effectiveMass_ne_zero
  change star ((D.charge : ℂ) • velocityBoundedOperator D.params j x y) =
    (D.charge : ℂ) • velocityBoundedOperator D.params j x y
  have hx : star pauliX = pauliX := (pauliBasis_isHermitian .x).isSelfAdjoint.star_eq
  have hy : star pauliY = pauliY := (pauliBasis_isHermitian .y).isSelfAdjoint.star_eq
  by_cases h : j = 0 <;>
    simp only [velocityBoundedOperator, velocityOperator,
      h, ite_true, ite_false, ← map_star, star_smul, star_add, star_sub, star_one, hx, hy,
      show ∀ a : ℝ, star (a : ℂ) = a from by simp]

private theorem star_raising : star raising = lowering := by
  rw [raising, lowering, ← map_star]
  apply congrArg (fun M : PauliMatrix => toOp M)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]

private theorem star_pair (x y : ℝ) (hr : IsUnit (D.shift .retarded x y E))
    (ha : IsUnit (D.shift .advanced x y E)) :
    star (D.pair E raising x y) = D.pair E lowering x y := by
  have hg := D.star_green E x y hr ha
  have hi := congrArg star hg
  rw [star_star] at hi
  rw [pair, star_mul, star_mul, ← hi, hg, star_raising, ← mul_assoc]
  rfl

private theorem star_surface (j : Fin 2) (x y : ℝ)
    (hr : IsUnit (D.shift .retarded x y E)) (ha' : IsUnit (D.shift .advanced x y E)) :
    star (D.surface j E 0 x y) = -D.surface j E 0 x y := by
  have hg := D.star_green E x y hr ha'
  have ha : star (D.response.green .advanced (x, y) E) = D.response.green .retarded (x, y) E := by
    rw [← hg, star_star]
  have hi : star I = -I := by simp
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  have hh : star (I / 2) = -(I / 2) := by simp [neg_div]
  simp only [surface, surfaceGreen, zero_sub, star_add, star_mul, star_smul,
    star_neg, ha, hg, D.star_current, hi, hh, neg_smul, neg_neg, mul_neg, neg_mul,
    smul_add, ← mul_assoc]
  abel

private theorem star_moment (sol : D.SolvesAt E) (f g : ℝ → ℝ → PauliOperator)
    (hf : DiskIntegrable D.cutoff f)
    (he : ∀ x y, IsUnit (D.shift .retarded x y E) →
      IsUnit (D.shift .advanced x y E) → star (f x y) = g x y) :
    ∃ hg : DiskIntegrable D.cutoff g, star (D.moment f hf) = D.moment g hg := by
  obtain ⟨hg, h⟩ := D.on_disk E sol (fun x y => star (f x y)) g (diskIntegrable_star hf) he
  refine ⟨hg, ?_⟩
  simp only [moment, star_smul, disk_star hf, h, show ∀ p : ℝ, star (p : ℂ) = p from by simp]

/-- The source is skew-adjoint and the RA kernel preserves adjoints. -/
theorem CircularMoments.adjoint {D : FieldResponse} {j : Fin 2} {E : ℝ} {b c k l : ℂ}
    (h : D.CircularMoments j E b c k l) (sol : D.SolvesAt E) : c = -star b ∧ l = star k := by
  have hn : star lowering = raising := by rw [← star_raising, star_star]
  have hs := congrArg star h.source
  obtain ⟨_, hs'⟩ := D.star_moment E sol _ (fun x y => -D.surface j E 0 x y) h.source_integrable
    (D.star_surface E j)
  rw [hs',
    star_add, star_smul, star_smul, star_raising, hn] at hs
  have hneg : D.moment (fun x y => -D.surface j E 0 x y) h.source_integrable.neg =
      -D.moment (D.surface j E 0) h.source_integrable := by
    rw [moment, moment, diskIntegral_neg h.source_integrable, smul_neg, smul_neg]
  rw [hneg, h.source] at hs
  have hp := congrArg star h.upper
  obtain ⟨_, hp'⟩ := D.star_moment E sol _ (D.pair E lowering) h.raising_integrable (D.star_pair E)
  rw [hp',
    h.lower, star_smul, star_raising] at hp
  simp only [raising, lowering, ← map_smul, ← map_add, ← map_neg] at hs hp
  constructor
  · have he : -c = star b := by
      simpa using congrArg (fun A : PauliMatrix => A 1 0) ((toOp).injective hs)
    exact neg_eq_iff_eq_neg.mp he
  · simpa using congrArg (fun A : PauliMatrix => A 1 0) ((toOp).injective hp)

/-- A single complex source amplitude and a single RA integral suffice
for both directions. The lower RA integral is automatically integrable. -/
theorem exists_circularMoments (sol : D.SolvesAt E)
    (hf : ∀ j, DiskIntegrable D.cutoff (D.surface j E 0))
    (hg : DiskIntegrable D.cutoff (D.pair E raising)) :
    ∃ b k : ℂ, ∀ j, D.CircularMoments j E (![b, -I * b] j)
      (-star (![b, -I * b] j)) k (star k) := by
  obtain ⟨_, _, _, _, hr, _⟩ := turn_spin
  choose b c h using fun j => D.source_form E j (hf j)
  obtain ⟨k, a, hk, _, ha⟩ := D.pair_form E (by rw [neg_sq, Complex.I_sq]) hr hg
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  have ha' : a = 0 := by
    rw [neg_mul] at ha
    exact (mul_eq_zero.mp (show I * a = 0 by linear_combination ha / 2)).resolve_left
      Complex.I_ne_zero
  have hu : D.moment (D.pair E raising) hg = k • raising := by simpa [ha'] using hk
  obtain ⟨hh, hstar⟩ := D.star_moment E sol _ (D.pair E lowering) hg (D.star_pair E)
  have hl := congrArg star hu
  rw [hstar, star_smul, star_raising] at hl
  have hm (j) : D.CircularMoments j E (b j) (c j) k (star k) :=
    ⟨hf j, hg, hh, h j, hu, hl⟩
  refine ⟨b 0, k, fun j => ?_⟩
  have hb : ![b 0, -I * b 0] j = b j := by
    fin_cases j
    · rfl
    · exact (D.source_quarter E hm).symm
  rw [hb, ← ((hm j).adjoint sol).1]
  exact hm j

private theorem measured_lower (i : Fin 2) (x y : ℝ)
    (hr : IsUnit (D.shift .retarded x y E)) (ha : IsUnit (D.shift .advanced x y E)) :
    -star (D.measured i (D.pair E raising) x y) = D.measured i (D.pair E lowering) x y := by
  symm
  rw [measured, measured, star_mul, ← finiteDimensionalOperatorTrace_star, star_mul,
    D.star_current, D.star_pair E x y hr ha, finiteDimensionalOperatorTrace_mul_comm,
    show star I = -I by simp]
  ring

/-- Integrability of either circular trace follows from its partner by adjunction. -/
theorem measured_lower_integrable (sol : D.SolvesAt E) (i : Fin 2)
    (h : DiskIntegrable D.cutoff (D.measured i (D.pair E raising))) :
    DiskIntegrable D.cutoff (D.measured i (D.pair E lowering)) := by
  have hs := diskIntegrable_star h
  obtain ⟨hl, _⟩ := D.on_disk E sol _ _ hs.neg (D.measured_lower E i)
  exact hl

/-- The factor i in the measured surface trace changes sign under the adjoint. -/
theorem responseIntegral_adjoint (sol : D.SolvesAt E) (i : Fin 2)
    (hi : DiskIntegrable D.cutoff (D.measured i (D.pair E raising))) :
    D.responseIntegral i (D.pair E lowering) (D.measured_lower_integrable E sol i hi) =
      -star (D.responseIntegral i (D.pair E raising) hi) := by
  have hs := diskIntegrable_star hi
  obtain ⟨_, h⟩ := D.on_disk E sol _ _ hs.neg (D.measured_lower E i)
  unfold responseIntegral diskConductivity
  rw [← h, star_mul, disk_star hi, diskIntegral_neg hs, mul_neg,
    show ∀ p : ℝ, star (p : ℂ) = p from by simp]
  ring

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
