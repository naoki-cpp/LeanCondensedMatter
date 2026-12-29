import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-! # Iterated polar integrals on a disk -/

namespace MeasureTheory

noncomputable section

/-- The two integrability conditions needed for linearity on a polar disk. -/
def DiskIntegrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
    (P : ℝ) (f : ℝ → ℝ → V) : Prop :=
  (∀ p ∈ Set.uIcc 0 P, IntervalIntegrable
    (fun θ => f (p * Real.cos θ) (p * Real.sin θ)) volume 0 (2 * Real.pi)) ∧
  IntervalIntegrable (fun p : ℝ => (p : ℂ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)) volume 0 P

/-- Polar integral with radial Jacobian, oriented from zero to the supplied radius. -/
def diskIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V]
    (P : ℝ) (f : ℝ → ℝ → V) : V :=
  ∫ p in (0 : ℝ)..P, (p : ℂ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)

/-- Continuity of a parameter-dependent polar disk integral. Only the
integrand is varied. -/
theorem continuous_diskIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (P : ℝ) (f : ℝ → ℝ → ℝ → V)
    (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
    Continuous (fun t => diskIntegral P (f t)) := by
  have hθ : Continuous (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : ℝ × ℝ) θ => f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ))
      (hf.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ =>
        ((z.1.1, z.1.2 * Real.cos z.2), z.1.2 * Real.sin z.2)) by fun_prop)) _ _
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t p => (p : ℂ) • ∫ θ in (0 : ℝ)..2 * Real.pi,
      f t (p * Real.cos θ) (p * Real.sin θ))
    ((Complex.continuous_ofReal.comp continuous_snd).smul hθ) 0 P

/-- Additivity when both iterated integrals exist. -/
theorem diskIntegral_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {P : ℝ} {f g : ℝ → ℝ → V} (hf : DiskIntegrable P f) (hg : DiskIntegrable P g) :
    diskIntegral P (fun x y => f x y + g x y) = diskIntegral P f + diskIntegral P g := by
  unfold diskIntegral
  rw [← intervalIntegral.integral_add hf.2 hg.2]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [intervalIntegral.integral_add (hf.1 p hp) (hg.1 p hp), smul_add]

/-- Integration of an affine combination. The angular
integrability is needed only for momenta in the disk. -/
theorem diskIntegral_affine {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {P : ℝ} {f g h : ℝ → ℝ → V} (hf : DiskIntegrable P f)
    (hg : DiskIntegrable P g) (hh : DiskIntegrable P h) (a b : ℂ) :
    diskIntegral P (fun x y => f x y + a • g x y + b • h x y) =
      diskIntegral P f + a • diskIntegral P g + b • diskIntegral P h := by
  have scale {u v : ℝ} {q : ℝ → V} (z : ℂ) (hq : IntervalIntegrable q volume u v) :
      IntervalIntegrable (fun x => z • q x) volume u v := hq.smul z
  unfold diskIntegral
  rw [← intervalIntegral.integral_smul a, ← intervalIntegral.integral_smul b,
    ← intervalIntegral.integral_add hf.2 (scale a hg.2),
    ← intervalIntegral.integral_add (hf.2.add (scale a hg.2)) (scale b hh.2)]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [intervalIntegral.integral_add ((hf.1 p hp).add (scale a (hg.1 p hp)))
      (scale b (hh.1 p hp)),
    intervalIntegral.integral_add (hf.1 p hp) (scale a (hg.1 p hp))]
  simp only [intervalIntegral.integral_smul, smul_add,
    smul_comm (p : ℂ) a, smul_comm (p : ℂ) b]

end

end MeasureTheory
