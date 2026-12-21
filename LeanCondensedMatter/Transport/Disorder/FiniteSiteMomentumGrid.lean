import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import LeanCondensedMatter.Transport.Disorder.FiniteSiteFourier
import Mathlib.Data.ZMod.ValMinAbs

set_option linter.style.header false

/-!
# Exact identification of torus and Cartesian disk momentum samples

Below the Nyquist momentum the disk never identifies two different Cartesian
mesh points on the torus. Centered representatives include every cutoff point;
all remaining torus points are zero-padded. The physical Fourier phase uses a
site displacement independently of the reciprocal-mesh indexing. At fixed
position-cell area, momentum refinement gives the corresponding physical
Fourier block and its ordered crossed trace on a fixed displacement window.
-/

namespace QuantumTheory.Transport.FiniteSiteFourier

open Set
open scoped BigOperators Pointwise

noncomputable section

/-- Centered Cartesian coordinates of a torus momentum label, in units of the
mesh spacing `1/n`. At the Nyquist tie the positive representative is used. -/
def centeredMomentum (n : ℕ) {N : ℕ} (k : ZMod N × ZMod N) : Fin 2 → ℝ :=
  ![(k.1.valMinAbs : ℝ) / n, (k.2.valMinAbs : ℝ) / n]

private theorem mem_integer_span (p : Fin 2 → ℝ) :
    p ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) ↔
      ∀ j, ∃ q : ℤ, (q : ℝ) = p j := by
  simpa only [Pi.basisFun_repr, Set.mem_range, algebraMap_int_eq, Int.coe_castRingHom] using
    (Pi.basisFun ℝ (Fin 2)).mem_span_iff_repr_mem ℤ p

private theorem abs_coord_le_of_mem_disk {p : Fin 2 → ℝ} {R : ℝ} (hp : p ∈ momentumDisk R)
    (j : Fin 2) : |p j| ≤ R := by
  rcases hp with ⟨z, hz, rfl⟩
  have hz' : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
  fin_cases j
  · exact (Complex.abs_re_le_norm z).trans hz'
  · exact (Complex.abs_im_le_norm z).trans hz'

private theorem centered_mem_grid {N : ℕ} (n : ℕ) (R : ℝ) (k : ZMod N × ZMod N)
    (hk : centeredMomentum n k ∈ momentumDisk R) : centeredMomentum n k ∈ cutoffMomentumGrid R n := by
  refine ⟨hk, ?_⟩
  have h : ![(k.1.valMinAbs : ℝ), (k.2.valMinAbs : ℝ)] ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) := by
    apply (mem_integer_span _).mpr
    intro j
    fin_cases j
    · exact ⟨k.1.valMinAbs, rfl⟩
    · exact ⟨k.2.valMinAbs, rfl⟩
  refine ⟨_, h, ?_⟩
  funext j
  fin_cases j
  · change (n : ℝ)⁻¹ * (k.1.valMinAbs : ℝ) = (k.1.valMinAbs : ℝ) / n
    rw [div_eq_mul_inv, mul_comm]
  · change (n : ℝ)⁻¹ * (k.2.valMinAbs : ℝ) = (k.2.valMinAbs : ℝ) / n
    rw [div_eq_mul_inv, mul_comm]

private theorem centered_injective {N : ℕ} {n : ℕ} (hn : 0 < n) :
    Function.Injective (centeredMomentum n : ZMod N × ZMod N → Fin 2 → ℝ) := by
  intro k l hg
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  apply Prod.ext
  · apply ZMod.injective_valMinAbs
    have he := congrFun hg (0 : Fin 2)
    change (k.1.valMinAbs : ℝ) / n = (l.1.valMinAbs : ℝ) / n at he
    exact_mod_cast (div_left_inj₀ hnr).mp he
  · apply ZMod.injective_valMinAbs
    have he := congrFun hg (1 : Fin 2)
    change (k.2.valMinAbs : ℝ) / n = (l.2.valMinAbs : ℝ) / n at he
    exact_mod_cast (div_left_inj₀ hnr).mp he

private theorem exists_centered_of_mem_grid {N n : ℕ} [NeZero N] (hn : 0 < n) {R : ℝ}
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ)) {p : Fin 2 → ℝ}
    (hp : p ∈ cutoffMomentumGrid R n) : ∃ k : ZMod N × ZMod N, centeredMomentum n k = p := by
  obtain ⟨v, hv, he⟩ := hp.2
  choose q hq using (mem_integer_span v).mp hv
  have coord (j : Fin 2) : (q j : ℝ) / n = p j := by
    have hj : (n : ℝ)⁻¹ * v j = p j := congrFun he j
    rw [← hj, ← hq j, div_eq_mul_inv, mul_comm]
  have rep (j : Fin 2) : ((q j : ℤ) : ZMod N).valMinAbs = q j := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h := abs_coord_le_of_mem_disk hp.1 j
    rw [← coord j, abs_div, abs_of_pos hnpos, div_le_iff₀ hnpos, abs_le] at h
    have hlo : -(N : ℝ) < (q j : ℝ) * 2 := by linarith [h.1, hNyquist]
    have hhi : (q j : ℝ) * 2 ≤ (N : ℝ) := by linarith [h.2, hNyquist]
    exact ⟨rfl, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  refine ⟨((q 0 : ℤ), (q 1 : ℤ)), ?_⟩
  funext j
  fin_cases j
  · change (((q 0 : ℤ) : ZMod N).valMinAbs : ℝ) / n = p 0
    rw [rep, coord]
  · change (((q 1 : ℤ) : ZMod N).valMinAbs : ℝ) / n = p 1
    rw [rep, coord]

/-- Exact bijection for the cutoff part of a square torus. Strict Nyquist
excludes the edge ambiguity, including for even side length. -/
def centeredCutoffEquiv (N n : ℕ) [NeZero N] (hn : 0 < n) (R : ℝ)
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ)) :
    {k : ZMod N × ZMod N // centeredMomentum n k ∈ momentumDisk R} ≃ cutoffMomentumGrid R n := by
  let g (k : {k : ZMod N × ZMod N // centeredMomentum n k ∈ momentumDisk R}) :
      cutoffMomentumGrid R n :=
    ⟨centeredMomentum n k.val, centered_mem_grid n R k.val k.property⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro k l e
    apply Subtype.ext
    exact centered_injective hn (congrArg Subtype.val e)
  · intro p
    obtain ⟨k, hk⟩ := exists_centered_of_mem_grid (N := N) hn hNyquist p.property
    exact ⟨⟨k, hk.symm ▸ p.property.1⟩, Subtype.ext hk⟩

/-- Sample a Cartesian matrix field on the square torus, setting all momentum
labels outside the given disk to zero. This truncates the symbol being
transformed, not individual factors of a matrix product. -/
def cutoffSample {ι : Type*} (R : ℝ) (n : ℕ) {N : ℕ}
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (k : ZMod N × ZMod N) : Matrix ι ι ℂ :=
  (momentumDisk R).indicator B (centeredMomentum n k)

private theorem centeredPhase (N n : ℕ) [NeZero N] (hn : 0 < n)
    (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (hmesh : (n : ℝ)⁻¹ = 2 * Real.pi * ℏ / ((N : ℝ) * a))
    (x y : ℤ) (k : ZMod N × ZMod N) :
    ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N)) k =
      Complex.exp (Complex.I * ((dotProduct (centeredMomentum n k)
        ![a * (x : ℝ), a * (y : ℝ)] / ℏ : ℝ) : ℂ)) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := ZMod.rectangularFourierEquiv_intCast N N x y k.1.valMinAbs k.2.valMinAbs
  rw [ZMod.coe_valMinAbs, ZMod.coe_valMinAbs] at h
  rw [h]
  have scale : a = 2 * Real.pi * ℏ * n / N := by
    field_simp [hn', ha, hN] at hmesh
    apply (eq_div_iff hN).2
    linear_combination hmesh
  have hmode (u v : ℤ) : ((v : ℝ) / n * (a * (u : ℝ))) / ℏ =
      2 * Real.pi * ((u : ℝ) * v / N) := by
    rw [scale]
    field_simp [hn', hN, hℏ]
  rw [show dotProduct (centeredMomentum n k) ![a * (x : ℝ), a * (y : ℝ)] / ℏ =
      ((k.1.valMinAbs : ℝ) / n * (a * (x : ℝ))) / ℏ +
      ((k.2.valMinAbs : ℝ) / n * (a * (y : ℝ))) / ℏ from by
        simp [dotProduct, Fin.sum_univ_two, centeredMomentum, add_div]]
  rw [hmode, hmode]
  push_cast
  congr 1
  ring

private theorem sum_indicator_of_equiv {α β : Type*} [Fintype α]
    (s : Set α) (e : s ≃ β) (g : α → ℂ) (f : β → ℂ) (h : ∀ k : s, g k = f (e k)) :
    (∑ k, s.indicator g k) = ∑' p, f p := by
  calc
    _ = ∑' k, s.indicator g k := (tsum_fintype _).symm
    _ = ∑' k : s, g k := (tsum_subtype s g).symm
    _ = ∑' k : s, f (e k) := tsum_congr h
    _ = _ := e.tsum_eq f

/-- Entrywise identification of the actual zero-padded torus Fourier kernel
with the same Cartesian sum used in the regulated polar limit. The factor
`a²` is the position-cell area, not part of the physical momentum measure.
The field may be a propagator, the measured `A X R`, or the source `R Y A`
without identifying those ordered matrix products. -/
theorem kernel_cutoffSample {ι : Type*}
    (N n : ℕ) [NeZero N] (hn : 0 < n) (R a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (hmesh : (n : ℝ)⁻¹ = 2 * Real.pi * ℏ / ((N : ℝ) * a))
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ))
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (x y : ℤ) (i j : ι) :
    kernel (cutoffSample (N := N) R n B)
        (ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N))) i j =
      (a : ℂ) ^ 2 * (momentumMeasurePrefactor ℏ : ℂ) *
        ((∑' p : cutoffMomentumGrid R n, Complex.exp (Complex.I *
          ((dotProduct (p : Fin 2 → ℝ) ![a * (x : ℝ), a * (y : ℝ)] / ℏ : ℝ) : ℂ)) * B p i j) /
          (n : ℂ) ^ 2) := by
  classical
  let phase (p : Fin 2 → ℝ) := Complex.exp (Complex.I *
    ((dotProduct p ![a * (x : ℝ), a * (y : ℝ)] / ℏ : ℝ) : ℂ))
  let f (p : Fin 2 → ℝ) := phase p * B p i j
  let e := centeredCutoffEquiv N n hn R hNyquist
  let good : Set (ZMod N × ZMod N) := {k | centeredMomentum n k ∈ momentumDisk R}
  have sums : (∑ k : ZMod N × ZMod N, good.indicator (fun k => f (centeredMomentum n k)) k) =
      ∑' p : cutoffMomentumGrid R n, f p := by
    exact sum_indicator_of_equiv good e (fun k => f (centeredMomentum n k))
      (fun p => f p) (fun _ => rfl)
  have weight := square_torus_fourier_weight N a ℏ ha hℏ
  rw [← hmesh] at weight
  have wc := congrArg (fun v : ℝ => (v : ℂ)) weight
  have wc' : (Fintype.card (ZMod N × ZMod N) : ℂ)⁻¹ =
      (a : ℂ) ^ 2 * (momentumMeasurePrefactor ℏ : ℂ) / (n : ℂ) ^ 2 := by
    simp only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_mul] at wc
    rw [wc, momentumMeasurePrefactor]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hn.ne', hℏ, Real.pi_ne_zero]
  simp only [kernel, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [show (∑ k : ZMod N × ZMod N,
      ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N)) k * cutoffSample R n B k i j) =
      ∑' p : cutoffMomentumGrid R n, f p from by
    rw [← sums]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [centeredPhase N n hn a ℏ ha hℏ hmesh]
    by_cases hk : centeredMomentum n k ∈ momentumDisk R
    · rw [cutoffSample, Set.indicator_of_mem hk, Set.indicator_of_mem (show k ∈ good from hk)]
    · rw [cutoffSample, Set.indicator_of_notMem hk, Set.indicator_of_notMem (show k ∉ good from hk)]
      simp only [Matrix.zero_apply, mul_zero]]
  rw [wc', div_mul_eq_mul_div, ← mul_div_assoc]

/-- Zero-padding commutes with the ordered pointwise product. This permits
`A X R` and `R Y A` to be formed either before or after sampling, but does
not commute their matrix factors. -/
theorem cutoffSample_mul {ι : Type*} [Fintype ι] (R : ℝ) (n : ℕ) {N : ℕ}
    (B C : (Fin 2 → ℝ) → Matrix ι ι ℂ) :
    cutoffSample (N := N) R n (B * C) = cutoffSample R n B * cutoffSample R n C := by
  funext k
  by_cases hk : centeredMomentum n k ∈ momentumDisk R
  · simp only [cutoffSample, Set.indicator_of_mem hk, Pi.mul_apply]
  · simp only [cutoffSample, Set.indicator_of_notMem hk, Pi.mul_apply, zero_mul]

section FixedDisplacement

open Filter PolarRadialKernels
open scoped Topology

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
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) hM
  have ha₂ : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha)
  apply tendsto_pi_nhds.2
  intro i
  apply tendsto_pi_nhds.2
  intro j
  have h := (tendsto_cutoffMomentumGrid_inverseFourier ℏ R hR (fun p => B p i j)
    (hB.matrix_elem i j) ![a * (z.1 : ℝ), a * (z.2 : ℝ)]).comp (Filter.tendsto_add_atTop_nat 1)
  apply h.congr'
  refine Filter.Eventually.of_forall fun n => ?_
  have hn : 0 < n + 1 := Nat.succ_pos _
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hm : ((n + 1 : ℕ) : ℝ)⁻¹ =
      2 * Real.pi * ℏ / ((M * (n + 1) : ℕ) * a) := by
    rw [Nat.cast_mul]
    dsimp [a]
    field_simp [hM, hn', hℏ, Real.pi_ne_zero]
  have hy : 2 * R * ((n + 1 : ℕ) : ℝ) < (M * (n + 1) : ℕ) := by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right hNyquist (Nat.cast_pos.mpr hn)
  simp only [Function.comp_apply, physicalCutoffKernel, Matrix.smul_apply, smul_eq_mul]
  rw [kernel_cutoffSample (M * (n + 1)) (n + 1) hn R a ℏ ha hℏ hm hy B z.1 z.2 i j]
  change _ = ((a : ℂ) ^ 2)⁻¹ * ((a : ℂ) ^ 2 * _ * _)
  simp only [← mul_assoc, inv_mul_cancel₀ ha₂, one_mul]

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

end FixedDisplacement

end
end QuantumTheory.Transport.FiniteSiteFourier
