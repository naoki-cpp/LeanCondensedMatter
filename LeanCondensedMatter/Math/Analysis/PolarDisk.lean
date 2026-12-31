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
structure DiskIntegrable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V] [CompleteSpace V]
    (P : ℝ) (f : ℝ → ℝ → V) : Prop where
  /-- Integrate the angular profile only at radii within the disk. -/
  angular : ∀ p ∈ Set.uIcc 0 P, IntervalIntegrable
    (fun θ => f (p * Real.cos θ) (p * Real.sin θ)) volume 0 (2 * Real.pi)
  /-- Integrate the resulting angular averages with the radial Jacobian. -/
  radial : IntervalIntegrable (fun p : ℝ => (p : ℂ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)) volume 0 P

/-- Polar integral with radial Jacobian, oriented from zero to the supplied radius. -/
def diskIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [SMul ℂ V] [_complete : CompleteSpace V]
    (P : ℝ) (f : ℝ → ℝ → V) (hf : DiskIntegrable P f) : V :=
  have _ha := hf.angular
  have _hr := hf.radial
  ∫ p in (0 : ℝ)..P, (p : ℂ) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi), f (p * Real.cos θ) (p * Real.sin θ)

/-- Joint continuity gives both integrability conditions at every parameter value. -/
theorem diskIntegrable_of_continuous {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (P : ℝ) (f : ℝ → ℝ → ℝ → V)
    (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) (t : ℝ) :
    DiskIntegrable P (f t) := by
  have hc : Continuous (fun z : ℝ × ℝ => f t (z.1 * Real.cos z.2) (z.1 * Real.sin z.2)) :=
    hf.comp (show Continuous (fun z : ℝ × ℝ =>
      ((t, z.1 * Real.cos z.2), z.1 * Real.sin z.2)) by fun_prop)
  have ha (p : ℝ) : IntervalIntegrable (fun θ =>
      f t (p * Real.cos θ) (p * Real.sin θ)) volume 0 (2 * Real.pi) :=
    (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  refine ⟨fun p _ => ha p, ?_⟩
  apply Continuous.intervalIntegrable
  exact Complex.continuous_ofReal.smul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p θ => f t (p * Real.cos θ) (p * Real.sin θ)) hc _ _)

/-- Continuity of a parameter-dependent polar disk integral. Only the
integrand is varied. -/
theorem continuous_diskIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (P : ℝ) (f : ℝ → ℝ → ℝ → V)
    (hf : Continuous (fun z : (ℝ × ℝ) × ℝ => f z.1.1 z.1.2 z.2)) :
    Continuous (fun t => diskIntegral P (f t) (diskIntegrable_of_continuous P f hf t)) := by
  have _hangle (z : ℝ × ℝ) : IntervalIntegrable (fun θ =>
      f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ)) volume 0 (2 * Real.pi) :=
    (hf.comp (show Continuous (fun θ : ℝ =>
      ((z.1, z.2 * Real.cos θ), z.2 * Real.sin θ)) by fun_prop)).intervalIntegrable _ _
  have hθ : Continuous (fun z : ℝ × ℝ => ∫ θ in (0 : ℝ)..2 * Real.pi,
      f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (z : ℝ × ℝ) θ => f z.1 (z.2 * Real.cos θ) (z.2 * Real.sin θ))
      (hf.comp (show Continuous (fun z : (ℝ × ℝ) × ℝ =>
        ((z.1.1, z.1.2 * Real.cos z.2), z.1.2 * Real.sin z.2)) by fun_prop)) _ _
  have _ha (t p : ℝ) : IntervalIntegrable (fun θ => f t (p * Real.cos θ) (p * Real.sin θ))
      volume 0 (2 * Real.pi) := _hangle (t, p)
  have _hradial (t : ℝ) : IntervalIntegrable (fun p : ℝ => (p : ℂ) •
      ∫ θ in (0 : ℝ)..2 * Real.pi, f t (p * Real.cos θ) (p * Real.sin θ)) volume 0 P :=
    (Complex.continuous_ofReal.smul
      (hθ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun t p => (p : ℂ) • ∫ θ in (0 : ℝ)..2 * Real.pi,
      f t (p * Real.cos θ) (p * Real.sin θ))
    ((Complex.continuous_ofReal.comp continuous_snd).smul hθ) 0 P

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {P : ℝ} {f g h : ℝ → ℝ → V}

/-- Transport a disk integral along equality of its profiles. -/
theorem diskIntegral_congr (hf : DiskIntegrable P f) (hg : DiskIntegrable P g)
    (he : f = g) : diskIntegral P f hf = diskIntegral P g hg := by
  subst g
  rfl

/-- Addition preserves the inner and outer integrability conditions. -/
theorem DiskIntegrable.add (hf : DiskIntegrable P f) (hg : DiskIntegrable P g) :
    DiskIntegrable P (fun x y => f x y + g x y) := by
  refine ⟨fun p hp => (hf.angular p hp).add (hg.angular p hp), ?_⟩
  apply (hf.radial.add hg.radial).congr
  intro p hp
  have hp' := Set.Ioc_subset_Icc_self hp
  dsimp only
  rw [intervalIntegral.integral_add (hf.angular p hp') (hg.angular p hp'), smul_add]

/-- Multiplication by a constant preserves both integrability conditions. -/
theorem DiskIntegrable.smul (hf : DiskIntegrable P f) (a : ℂ) :
    DiskIntegrable P (fun x y => a • f x y) := by
  refine ⟨fun p hp => (hf.angular p hp).smul a, ?_⟩
  apply (hf.radial.smul a).congr
  intro p _
  dsimp only
  change a • ((p : ℂ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
    f (p * Real.cos θ) (p * Real.sin θ)) = _
  rw [intervalIntegral.integral_smul, smul_comm (p : ℂ) a]

/-- Pull a scalar through the two integrals of an integrable profile. -/
theorem diskIntegral_smul (hf : DiskIntegrable P f) (a : ℂ) :
    diskIntegral P (fun x y => a • f x y) (hf.smul a) = a • diskIntegral P f hf := by
  have _hi := (hf.smul a).radial
  have _ha := (hf.smul a).angular
  unfold diskIntegral
  rw [← intervalIntegral.integral_smul]
  apply intervalIntegral.integral_congr
  intro p _
  dsimp only
  rw [intervalIntegral.integral_smul, smul_comm (p : ℂ) a]

/-- Negating a profile preserves integrability. -/
theorem DiskIntegrable.neg (hf : DiskIntegrable P f) :
    DiskIntegrable P (fun x y => -f x y) := by
  simpa using hf.smul (-1)

/-- Negation preserves the iterated disk integral up to sign. -/
theorem diskIntegral_neg (hf : DiskIntegrable P f) :
    diskIntegral P (fun x y => -f x y) hf.neg = -diskIntegral P f hf := by
  simpa using diskIntegral_smul hf (-1)

/-- Additivity when both iterated integrals exist. -/
theorem diskIntegral_add (hf : DiskIntegrable P f) (hg : DiskIntegrable P g) :
    diskIntegral P (fun x y => f x y + g x y) (hf.add hg) = diskIntegral P f hf + diskIntegral P g hg := by
  have _hi := (hf.add hg).radial
  have _ha := (hf.add hg).angular
  unfold diskIntegral
  rw [← intervalIntegral.integral_add hf.2 hg.2]
  apply intervalIntegral.integral_congr
  intro p hp
  dsimp only
  rw [intervalIntegral.integral_add (hf.1 p hp) (hg.1 p hp), smul_add]

/-- Integration of an affine combination. The angular
integrability is needed only for momenta in the disk. -/
theorem diskIntegral_affine (hf : DiskIntegrable P f)
    (hg : DiskIntegrable P g) (hh : DiskIntegrable P h) (a b : ℂ) :
    diskIntegral P (fun x y => f x y + a • g x y + b • h x y)
        ((hf.add (hg.smul a)).add (hh.smul b)) =
      diskIntegral P f hf + a • diskIntegral P g hg + b • diskIntegral P h hh := by
  rw [diskIntegral_add (hf.add (hg.smul a)) (hh.smul b), diskIntegral_add hf (hg.smul a),
    diskIntegral_smul hg, diskIntegral_smul hh]

end

end MeasureTheory
