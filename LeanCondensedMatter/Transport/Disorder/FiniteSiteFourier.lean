import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import LeanCondensedMatter.Transport.Disorder.FiniteSiteTrace

set_option linter.style.header false

/-!
# Site kernels on a finite periodic lattice

Momentum labels form a finite abelian group. A site is a character of the momentum
group, so the inverse Fourier coefficient at a displacement has the positive phase.
The finite momentum average uses counting measure divided by the number of momenta.
-/

namespace QuantumTheory.Transport.FiniteSiteFourier

open ContinuousLinearMap FiniteFourier
open scoped BigOperators ComplexConjugate

noncomputable section

variable {K ι : Type*} [Fintype K] [DecidableEq K]
  [Fintype ι] [DecidableEq ι]

variable [AddCommGroup K]

/-- Square-torus Fourier weight in physical momentum units. If the lattice spacing
is `a`, the momentum mesh is `2πℏ/(Na)`; the orthonormal-site Fourier coefficient is the
area of one cell times the physical momentum quadrature. -/
theorem square_torus_fourier_weight (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0) :
    (Fintype.card (ZMod N × ZMod N) : ℝ)⁻¹ =
      a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp [ha, hℏ, hN, Real.pi_ne_zero]

omit [DecidableEq ι] [Fintype ι] in
/-- Actual square-lattice coefficient with its integer-site phase and physical
momentum mesh. Changing either integer representative by a period gives the same
site character. No refinement or removal of the Brillouin zone is asserted. -/
theorem kernel_square_torus (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (B : ZMod N × ZMod N → Matrix ι ι ℂ) (x y : ℤ) :
    inverseFourierCoeff B (ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N))) =
      ((a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 : ℝ) : ℂ) •
        ∑ k, Complex.exp (2 * Real.pi * Complex.I *
          ((x : ℂ) * k.1.val / N + (y : ℂ) * k.2.val / N)) • B k := by
  have weight := congrArg (fun r : ℝ => (r : ℂ)) (square_torus_fourier_weight N a ℏ ha hℏ)
  rw [inverseFourierCoeff, show (Fintype.card (ZMod N × ZMod N) : ℂ)⁻¹ = _ from
    (by simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using weight)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have phase := ZMod.rectangularFourierEquiv_intCast N N x y (k.1.val : ℤ) (k.2.val : ℤ)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at phase
  rw [phase]

/-- Trace of the actual four local projectors and four Fourier multipliers. The
matrix product follows the oriented site loop, including its return to the first site. -/
theorem fourSiteTrace_multipliers (B C D E : K → Matrix ι ι ℂ) (a b c d : AddChar K ℂ) :
    fourBlockTrace (fun s : AddChar K ℂ => (characterFiberEmbedding (ι := ι) s).comp (characterFiberEmbedding s).adjoint)
      (matrixMultiplier B) (matrixMultiplier C) (matrixMultiplier D) (matrixMultiplier E) a b c d =
      Matrix.trace (inverseFourierCoeff B (a - b) * inverseFourierCoeff C (b - c) * inverseFourierCoeff D (c - d) * inverseFourierCoeff E (d - a)) := by
  simpa only [matrixBlock, characterFiberBlock_matrixMultiplier] using fourBlockTrace_eq_matrix_trace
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
