import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option linter.style.header false

/-!
# Linear maps of entrywise interval integrals
-/

open MeasureTheory

namespace LinearMap

/-- A linear functional of finitely many matrix entries commutes with their interval integrals. -/
theorem prefactor_entrywise_intervalIntegral {ι κ : Type*} [Finite ι] [Finite κ]
    (L : (ι → κ → ℂ) →ₗ[ℂ] ℂ) (kernel : ℝ → ι → κ → ℂ) (prefactor : ℂ)
    (a b : ℝ) (hkernel : ∀ i j, IntervalIntegrable (fun p => kernel p i j) volume a b) :
    L (fun i j => prefactor * ∫ p in a..b, kernel p i j) =
      prefactor * ∫ p in a..b, L (kernel p) := by
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  have hI : IntervalIntegrable kernel volume a b :=
    ⟨Integrable.of_eval fun i => Integrable.of_eval fun j => (hkernel i j).1,
      Integrable.of_eval fun i => Integrable.of_eval fun j => (hkernel i j).2⟩
  have heq : (∫ p in a..b, kernel p) = fun i j => ∫ p in a..b, kernel p i j := by
    funext i j
    simp only [intervalIntegral, Pi.sub_apply]
    rw [eval_integral (fun i => Integrable.of_eval fun j => (hkernel i j).1) i,
      eval_integral (fun j => (hkernel i j).1) j,
      eval_integral (fun i => Integrable.of_eval fun j => (hkernel i j).2) i,
      eval_integral (fun j => (hkernel i j).2) j]
  change L (prefactor • (fun i j => ∫ p in a..b, kernel p i j)) = _
  rw [map_smul, ← heq]
  have h := (L.toContinuousLinearMap.intervalIntegral_comp_comm hI).symm
  simp only [LinearMap.coe_toContinuousLinearMap'] at h
  rw [h, smul_eq_mul]

end LinearMap
