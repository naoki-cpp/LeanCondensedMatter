import LeanCondensedMatter.Transport.Analysis.MomentumGrid
import LeanCondensedMatter.Transport.Disorder.FiniteSiteFourier
import Mathlib.Data.ZMod.ValMinAbs

set_option linter.style.header false

/-!
# Exact identification of torus and Cartesian disk momentum samples

Below the Nyquist momentum the disk never identifies two different Cartesian
mesh points on the torus. Centered representatives include every cutoff point;
all remaining torus points are zero-padded. The physical Fourier phase uses a
site displacement independently of the reciprocal-mesh indexing.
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

/-- At fixed position-cell spacing and a disk strictly below Nyquist, increasing
the square torus side length gives the physical polar inverse Fourier transform,
entrywise. This holds for each fixed field and fixed lattice displacement;
no broadening, cutoff, or outer displacement limit is taken. -/
theorem tendsto_kernel_cutoffSample {ι : Type*}
    (M : ℕ) [NeZero M] (R ℏ : ℝ) (hR : 0 ≤ R) (hℏ : ℏ ≠ 0)
    (hNyquist : 2 * R < (M : ℝ)) (B : (Fin 2 → ℝ) → Matrix ι ι ℂ)
    (x y : ℤ) (i j : ι) (hB : Continuous (fun p => B p i j)) :
    let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
    Filter.Tendsto (fun n : ℕ =>
      let N := M * (n + 1)
      kernel (cutoffSample (N := N) R (n + 1) B)
        (ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N))) i j)
      Filter.atTop
      (nhds ((a : ℂ) ^ 2 * finiteCutoffMomentumPolarInverseFourier ℏ R
        (fun p θ => B (PolarRadialKernels.polarPoint2D p θ) i j) ![a * (x : ℝ), a * (y : ℝ)])) := by
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hℏ) hM
  have h := ((tendsto_cutoffMomentumGrid_inverseFourier ℏ R hR (fun p => B p i j) hB
    ![a * (x : ℝ), a * (y : ℝ)]).comp (Filter.tendsto_add_atTop_nat 1)).const_mul ((a : ℂ) ^ 2)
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
  simpa only [Function.comp_apply, mul_assoc] using (kernel_cutoffSample (M * (n + 1)) (n + 1) hn R a ℏ
    ha hℏ hm hy B x y i j).symm

end
end QuantumTheory.Transport.FiniteSiteFourier
