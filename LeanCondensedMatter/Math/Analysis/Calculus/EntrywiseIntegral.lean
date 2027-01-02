import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option linter.style.header false

/-!
# Linear maps of entrywise interval integrals

For a finite matrix of interval-integrable entries, applying a linear functional
commutes with integration. The proof assembles the entries into an integrable
matrix-valued function and uses continuity of linear maps in finite dimensions.
-/

open MeasureTheory

namespace LinearMap

/-- A linear functional of finitely many matrix entries over an `RCLike` field commutes with
entrywise interval integration for any measure on the real line. A pointwise formula for the
linear functional may be substituted directly under the integral. -/
theorem prefactor_entrywise_intervalIntegral {𝕜 ι κ : Type*} [RCLike 𝕜]
    [Finite ι] [Finite κ] {μ : Measure ℝ}
    (L : (ι → κ → 𝕜) →ₗ[𝕜] 𝕜) (kernel : ℝ → ι → κ → 𝕜) (prefactor : 𝕜)
    (a b : ℝ) (hkernel : ∀ i j, IntervalIntegrable (fun p => kernel p i j) μ a b)
    (f : ℝ → 𝕜) (hpoint : ∀ p, L (kernel p) = f p) :
    L (fun i j => prefactor * ∫ p in a..b, kernel p i j ∂μ) =
      prefactor * ∫ p in a..b, f p ∂μ := by
  letI := Fintype.ofFinite ι
  letI := Fintype.ofFinite κ
  have hI : IntervalIntegrable kernel μ a b :=
    ⟨Integrable.of_eval fun i => Integrable.of_eval fun j => (hkernel i j).1,
      Integrable.of_eval fun i => Integrable.of_eval fun j => (hkernel i j).2⟩
  have hlinear : IntervalIntegrable (fun p => L (kernel p)) μ a b :=
    ⟨L.toContinuousLinearMap.integrable_comp hI.1, L.toContinuousLinearMap.integrable_comp hI.2⟩
  have _hf : IntervalIntegrable f μ a b := by simpa only [hpoint] using hlinear
  have _hkernel := hI.def'.integrable
  have _hrow (i : ι) := hI.def'.eval i
  have _hentries (i : ι) (j : κ) := (hkernel i j).def'.integrable
  have heq : (∫ p in a..b, kernel p ∂μ) = fun i j => ∫ p in a..b, kernel p i j ∂μ := by
    funext i j
    simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Pi.smul_apply]
    rw [eval_integral (f := kernel) hI.def'.eval i,
      eval_integral (f := fun p => kernel p i) (hI.def'.eval i).eval j]
  change L (prefactor • (fun i j => ∫ p in a..b, kernel p i j ∂μ)) = _
  rw [map_smul, ← heq, smul_eq_mul]
  apply congrArg (prefactor * ·)
  simpa only [LinearMap.coe_toContinuousLinearMap', hpoint] using
    (L.toContinuousLinearMap.intervalIntegral_comp_comm hI).symm

end LinearMap
