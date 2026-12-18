import LeanCondensedMatter.Transport.Disorder.FiniteSiteMomentumGrid

set_option linter.style.header false

/-!
# Finite-window limits of the mixed crossed site trace

The inner limit only refines the momentum grid. The displacement window is
a fixed finite set of lattice differences. Dividing each orthonormal-site
block by the position-cell area gives the physical inverse Fourier matrix;
the outer sum has precisely one position-cell area per displacement.
-/

namespace QuantumTheory.Transport.FiniteSiteFourier

open Filter PolarRadialKernels
open scoped BigOperators Topology

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Position-cell normalized Fourier block at an integer displacement on the
square torus of side `M(n+1)`, with momentum spacing `1/(n+1)`. -/
def physicalCutoffKernel (M n : ℕ) [NeZero M] (R ℏ : ℝ)
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) : Matrix ι ι ℂ :=
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  let N := M * (n + 1)
  ((a : ℂ) ^ 2)⁻¹ • kernel (cutoffSample (N := N) R (n + 1) B)
    (ZMod.rectangularFourierEquiv N N ((z.1 : ZMod N), (z.2 : ZMod N)))

/-- Matrix-valued physical polar inverse Fourier transform at fixed momentum
cutoff. The Fourier phase and measure are the entrywise canonical ones. -/
def polarCutoffKernel (R ℏ : ℝ) (B : (Fin 2 → ℝ) → Matrix ι ι ℂ)
    (r : Fin 2 → ℝ) : Matrix ι ι ℂ :=
  fun i j => finiteCutoffMomentumPolarInverseFourier ℏ R
    (fun p θ => B (polarPoint2D p θ) i j) r

omit [Fintype ι] in
/-- Physical normalization cancels the site-cell factor before taking the
fixed-displacement momentum refinement. -/
theorem tendsto_physicalCutoffKernel (M : ℕ) [NeZero M] (R ℏ : ℝ) (hR : 0 ≤ R)
    (hℏ : ℏ ≠ 0) (hNyquist : 2 * R < M)
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (hB : Continuous B) (z : ℤ × ℤ) :
    let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
    Tendsto (fun n => physicalCutoffKernel M n R ℏ B z) atTop
      (𝓝 (polarCutoffKernel R ℏ B ![a * (z.1 : ℝ), a * (z.2 : ℝ)])) := by
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have ha : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) hM))
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have h := (tendsto_kernel_cutoffSample M R ℏ hR hℏ hNyquist B z.1 z.2 i j
    (hB.matrix_elem i j)).const_mul (((a : ℂ) ^ 2)⁻¹)
  simpa only [physicalCutoffKernel, Matrix.smul_apply, smul_eq_mul, polarCutoffKernel,
    ← mul_assoc, inv_mul_cancel₀ ha, one_mul, a] using h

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
