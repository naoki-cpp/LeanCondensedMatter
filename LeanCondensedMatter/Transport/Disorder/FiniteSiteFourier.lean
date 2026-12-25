import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import LeanCondensedMatter.Math.OperatorAlgebra.FiniteTrace
import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import LeanCondensedMatter.Transport.Disorder.FiniteSiteTrace
import LeanCondensedMatter.Transport.Disorder.GaussianCrossed
import Mathlib.Tactic.FieldSimp

set_option linter.style.header false

/-!
# Finite Fourier representation of crossed site traces

For periodic lattices the site blocks are inverse Fourier coefficients.
The fixed-window limit uses the cutoff momentum grid at fixed regulator.
-/

namespace QuantumTheory.Transport.FiniteSiteFourier

open ContinuousLinearMap FiniteFourier
open scoped BigOperators ComplexConjugate

noncomputable section

variable {K ι : Type*} [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

variable [AddCommGroup K]

/-- Trace of the actual four local projectors and four Fourier multipliers. The
matrix product follows the oriented site loop, including its return to the first site. -/
theorem fourSiteTrace_multipliers (B C D E : K → Matrix ι ι ℂ) (a b c d : AddChar K ℂ) :
    fourBlockTrace (fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint)
      (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b c d =
      Matrix.trace (inverseFourierCoeff B (a - b) * inverseFourierCoeff C (b - c) * inverseFourierCoeff D (c - d) * inverseFourierCoeff E (d - a)) := by
  simpa only [localFourBlockTrace, matrixBlock, characterFiberBlock_matrixMultiplier] using
    fourBlockTrace_eq_localFourBlockTrace
      (characterFiberEmbedding (K := K) (ι := ι)) (fun s => (characterFiberEmbedding s).adjoint)
      (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b c d

private theorem sum_bijective_rows {S : Type*} [Fintype S] (sep : S → S → S)
    (hsep : ∀ x, Function.Bijective (sep x)) (f : S → ℂ) :
    (∑ a, ∑ b, f (sep a b)) = (Fintype.card S : ℂ) * ∑ s, f s := by
  simp_rw [show ∀ a, (∑ b, f (sep a b)) = ∑ s, f s from fun a =>
    (Equiv.ofBijective (sep a) (hsep a)).sum_comp f]
  simp

/-- The white-noise weight `g/a` per orthonormal site of cell area `a`, trace per area
`1/(N a)`, and four physical Fourier blocks each scaled by `a` give exactly
`g² · a` after the `N` translations of each separation are counted. This is a
finite normalization identity, not a continuum or cell-size limit. -/
theorem whiteNoise_crossed_tracePerArea
    {S : Type*} [Fintype S] [Nonempty S] (sep : S → S → S)
    (hsep : ∀ x, Function.Bijective (sep x))
    (g a : ℝ) (ha : a ≠ 0) (K : S → ℂ) :
    ((g / a : ℝ) : ℂ)^2 / (((Fintype.card S : ℝ) * a : ℝ) : ℂ) *
        (∑ x, ∑ y, (a : ℂ)^4 * K (sep x y)) =
      (g : ℂ)^2 * ∑ r, (a : ℂ) * K r := by
  classical
  rw [sum_bijective_rows sep hsep (fun r => (a : ℂ)^4 * K r),
    ← Finset.mul_sum Finset.univ K ((a : ℂ)^4), ← Finset.mul_sum Finset.univ K (a : ℂ)]
  push_cast
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hn : (Fintype.card S : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The unweighted crossed-site sum of any four momentum symbols. Each displacement
occurs once for each possible origin; the remaining sum is over actual lattice
displacements, not a continuum measure. -/
theorem opposite_site_sum (B C D E : K → Matrix ι ι ℂ) :
    (∑ a : AddChar K ℂ, ∑ b : AddChar K ℂ,
      fourBlockTrace (fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint)
        (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b a b) =
      (Fintype.card (AddChar K ℂ) : ℂ) * ∑ s : AddChar K ℂ,
        Matrix.trace (inverseFourierCoeff B s * inverseFourierCoeff C (-s) * inverseFourierCoeff D s * inverseFourierCoeff E (-s)) := by
  simp only [fourSiteTrace_multipliers]
  simpa only [neg_sub] using sum_bijective_rows (fun a b : AddChar K ℂ => a - b)
    (fun a => (Equiv.subLeft a).bijective)
    (fun s => Matrix.trace (inverseFourierCoeff B s * inverseFourierCoeff C (-s) * inverseFourierCoeff D s * inverseFourierCoeff E (-s)))

/-- All five placements of a local scalar impurity in the ordered two-Green trace,
now with explicit inverse Fourier matrices at every displacement. The measured and
source current symbols are `A X R` and `R Y A`. The all-on-one-branch terms remain
at both ends; no continuum or ladder approximation is used.
[Ado et al., Eqs. (13)–(14)](https://arxiv.org/pdf/1504.03658#page=4)
motivate the mixed-branch loop topology. -/
theorem quartic_site_sum (X R Y A : K → Matrix ι ι ℂ) :
    let P := fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint
    let Jx := A * X * R
    let Jy := R * Y * A
    let F := fun B C D E : K → Matrix ι ι ℂ =>
      (Fintype.card (AddChar K ℂ) : ℂ) * ∑ s : AddChar K ℂ,
        Matrix.trace (inverseFourierCoeff B s * inverseFourierCoeff C (-s) * inverseFourierCoeff D s * inverseFourierCoeff E (-s))
    (∑ a : AddChar K ℂ, ∑ b : AddChar K ℂ,
      quarticTwoGreenSiteWord P (matrixMultiplier X) (matrixMultiplier R) (matrixMultiplier Y) (matrixMultiplier A) a b a b) =
      F (Jx * Y * A) A A A + F Jx Jy A A + F Jx R Jy A + F Jx R R Jy + F (Jy * X * R) R R R := by
  simp only [quarticTwoGreenSiteWord, Finset.sum_add_distrib, ← map_mul matrixMultiplier, opposite_site_sum]

end
end QuantumTheory.Transport.FiniteSiteFourier

namespace QuantumTheory.Transport.FiniteSiteFourier

open Filter
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

private theorem tendsto_trace {L : Filter ℕ} {f : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (hf : Tendsto f L (𝓝 A)) : Tendsto (fun n => Matrix.trace (f n)) L (𝓝 (Matrix.trace A)) :=
  (continuous_id.matrix_trace : Continuous (Matrix.trace : Matrix ι ι ℂ → ℂ)).continuousAt.tendsto.comp hf

/-- Inner limit of an actual normalized finite-site crossed trace on any fixed
finite window of integer displacements: measured current `A X R`, source
current `R Y A`, and the conjugate Ψ word. The input symbols are fixed.
Here `w` is the scalar weight of the mixed contraction (e.g. `g²`);
no endpoints, displacement refinement, or regulator limit is implied. -/
theorem tendsto_crossed_finite_displacement_sum (d : GaussianCrossedDiagram)
    (M : ℕ) [NeZero M] (R ℏ : ℝ) (hR : 0 ≤ R) (hℏ : ℏ ≠ 0) (hNyquist : 2 * R < M)
    (X G Y A : (Fin 2 → ℝ) → Matrix ι ι ℂ)
    (hX : Continuous X) (hG : Continuous G) (hY : Continuous Y) (hA : Continuous A)
    (w : ℂ) (s : Finset (ℤ × ℤ)) :
    let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
    let K n := physicalCutoffKernel (ι := ι) M n R ℏ
    let P (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) :=
      polarCutoffKernel R ℏ B ![a * (z.1 : ℝ), a * (z.2 : ℝ)]
    Tendsto (fun n : ℕ => (w * (a : ℂ) ^ 2) * ∑ z ∈ s,
      gaussianCrossedTraceKernel d (K n G) (K n A) ![K n (A * X * G), K n (G * Y * A)] z)
      atTop (𝓝 ((w * (a : ℂ) ^ 2) * ∑ z ∈ s,
        gaussianCrossedTraceKernel d (P G) (P A) ![P (A * X * G), P (G * Y * A)] z)) := by
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  let K n := physicalCutoffKernel (ι := ι) M n R ℏ
  let P (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) := polarCutoffKernel R ℏ B ![a * (z.1 : ℝ), a * (z.2 : ℝ)]
  have conv (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (hB : Continuous B) (z : ℤ × ℤ) :
      Tendsto (fun n => K n B z) atTop (𝓝 (P B z)) :=
    tendsto_physicalCutoffKernel M R ℏ hR hℏ hNyquist B hB z
  have hJx : Continuous (A * X * G) := (hA.matrix_mul hX).matrix_mul hG
  have hJy : Continuous (G * Y * A) := (hG.matrix_mul hY).matrix_mul hA
  have point (z : ℤ × ℤ) : Tendsto (fun n => gaussianCrossedTraceKernel d
      (K n G) (K n A) ![K n (A * X * G), K n (G * Y * A)] z) atTop
      (𝓝 (gaussianCrossedTraceKernel d (P G) (P A) ![P (A * X * G), P (G * Y * A)] z)) := by
    have hjx := conv (A * X * G) hJx z
    have hgr := conv G hG (-z)
    cases d with
    | x =>
      exact tendsto_trace (((hjx.mul hgr).mul (conv (G * Y * A) hJy z)).mul (conv A hA (-z)))
    | psi =>
      have h := tendsto_trace (((hjx.mul hgr).mul (conv G hG z)).mul (conv (G * Y * A) hJy (-z)))
      exact h.add (Complex.continuous_conj.continuousAt.tendsto.comp h)
  exact (tendsto_finsetSum s (fun z _ => point z)).const_mul (w * (a : ℂ) ^ 2)

end
end QuantumTheory.Transport.FiniteSiteFourier
