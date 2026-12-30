import LeanCondensedMatter.Math.Analysis.Fourier.DiskGrid
import LeanCondensedMatter.Transport.Analysis.PolarFourier
import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

set_option linter.style.header false

/-!
# Cartesian momentum meshes and the regulated inverse Fourier transform

The cutoff is a Euclidean disk, not a ball for the supremum norm on coordinate
pairs. At fixed position, a Cartesian mesh of spacing `1/n` samples each
continuous field entry with cell area `1/n²`. The polar integral is the same
integral, not a second discretization or an angular average. The integrand is
held fixed: no limit of the broadening, cutoff, or position integral is implied.
-/

noncomputable section

namespace QuantumTheory.Transport

open MeasureTheory Filter Set PolarRadialKernels
open scoped Topology Pointwise
open DiskGrid

/-- Genuine disk-truncated Cartesian momentum sums converge entrywise to the
existing physical polar inverse transform. The field (and hence any regulator)
is fixed and continuous; `ℏ ≠ 0` is the physical regime. -/
theorem tendsto_cutoffMomentumGrid_inverseFourier
    (hbar R : ℝ) [_hbar_ne : NeZero hbar] (hR : 0 ≤ R) (field : (Fin 2 → ℝ) → ℂ) (hf : Continuous field)
    (r : Fin 2 → ℝ) :
    Tendsto (fun n : ℕ => (momentumMeasurePrefactor hbar : ℂ) *
      ((∑' k : cutoffMomentumGrid R n,
        Complex.exp (Complex.I * (((dotProduct (k : Fin 2 → ℝ) r / hbar : ℝ) : ℂ))) * field k) /
        (n : ℂ) ^ 2)) atTop
      (𝓝 (finiteCutoffMomentumPolarInverseFourier hbar R (fun p θ => field (polarPoint2D p θ)) r)) := by
  let f (k : Fin 2 → ℝ) := Complex.exp (Complex.I * (((dotProduct k r / hbar : ℝ) : ℂ))) * field k
  have hc : Continuous f := by
    dsimp [f, dotProduct]
    fun_prop (disch := assumption)
  have h := (tendsto_cutoffMomentumGrid_integral R f hc).const_mul (momentumMeasurePrefactor hbar : ℂ)
  rw [integral_momentumDisk_eq_polar R hR f hc] at h
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ (fun p θ => field (polarPoint2D p θ)) _
    (hf.comp (continuous_polarPoint2D continuous_fst continuous_snd))]
  simpa only [f, mul_assoc] using h

/-- For an `N × N` position lattice with spacing `a`, the momentum cell has
physical weight `1/(Na)²`, not the unitary site's `1/N²`. -/
theorem momentumMeasurePrefactor_mul_mesh_sq (hbar a : ℝ) [NeZero hbar] (N : ℕ)
    (hh : hbar ≠ 0) (ha : a ≠ 0) (hN : N ≠ 0) :
    momentumMeasurePrefactor hbar * (2 * Real.pi * hbar / (N * a)) ^ 2 =
      (1 / (N : ℝ) ^ 2) / a ^ 2 := by
  unfold momentumMeasurePrefactor
  field_simp [Real.pi_ne_zero, hh, ha, Nat.cast_ne_zero.mpr hN]

/-- Continuity of a disk-truncated Fourier block in physical displacement. -/
theorem continuous_finiteCutoffMomentumPolarInverseFourier
    (hbar R : ℝ) [NeZero hbar] (hR : 0 ≤ R) (field : (Fin 2 → ℝ) → ℂ) (hf : Continuous field) :
    Continuous (finiteCutoffMomentumPolarInverseFourier hbar R
      (fun p θ => field (polarPoint2D p θ))) := by
  let F (r k : Fin 2 → ℝ) := Complex.exp (Complex.I * (((dotProduct k r / hbar : ℝ) : ℂ))) * field k
  have hc (r) : Continuous (F r) := by dsimp [F, dotProduct]; fun_prop (disch := assumption)
  have hs := isCompact_momentumDisk R
  have hi : Continuous (fun r => ∫ k in momentumDisk R, F r k) := by
    apply continuous_of_dominated (bound := fun k => ‖field k‖)
    · exact fun r => (hc r).aestronglyMeasurable
    · intro r
      exact .of_forall fun k => by
        change ‖Complex.exp (Complex.I * (((dotProduct k r / hbar : ℝ) : ℂ))) * field k‖ ≤ ‖field k‖
        rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    · exact hf.norm.continuousOn.integrableOn_compact hs
    · exact .of_forall fun k => by dsimp [F, dotProduct]; fun_prop
  convert (continuous_const (y := (momentumMeasurePrefactor hbar : ℂ))).mul hi using 1
  ext1 r
  change _ = (momentumMeasurePrefactor hbar : ℂ) * ∫ k in momentumDisk R, F r k
  rw [integral_momentumDisk_eq_polar R hR _ (hc r)]
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ (fun p θ => field (polarPoint2D p θ)) _
    (hf.comp (continuous_polarPoint2D continuous_fst continuous_snd))]
  simp only [F, mul_assoc]

/-- The sampled site may approach the target through physical lattice positions.
Neither the momentum cutoff nor the regulator is removed. -/
theorem tendsto_cutoffMomentumGrid_inverseFourier_of_tendsto
    (hbar R : ℝ) [_hbar_ne : NeZero hbar] (hR : 0 ≤ R) (field : (Fin 2 → ℝ) → ℂ) (hf : Continuous field)
    {r : ℕ → Fin 2 → ℝ} {r₀ : Fin 2 → ℝ} (hr : Tendsto r atTop (𝓝 r₀)) :
    Tendsto (fun n : ℕ => (momentumMeasurePrefactor hbar : ℂ) *
      ((∑' k : cutoffMomentumGrid R n,
        Complex.exp (Complex.I * (((dotProduct (k : Fin 2 → ℝ) (r n) / hbar : ℝ) : ℂ))) * field k) /
        (n : ℂ) ^ 2)) atTop
      (𝓝 (finiteCutoffMomentumPolarInverseFourier hbar R (fun p θ => field (polarPoint2D p θ)) r₀)) := by
  let F (q : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
    Complex.exp (Complex.I * (((dotProduct q.2 q.1 / hbar : ℝ) : ℂ))) * field q.2
  have hF : Continuous F := by dsimp [F, dotProduct]; fun_prop (disch := assumption)
  have h := (tendsto_cutoffMomentumGrid_integral_of_tendsto R F hF hr).const_mul
    (momentumMeasurePrefactor hbar : ℂ)
  rw [integral_momentumDisk_eq_polar R hR (fun k => F (r₀, k)) (hF.comp (continuous_const.prodMk continuous_id))] at h
  rw [finiteCutoffMomentumPolarInverseFourier_eq_integral _ _ (fun p θ => field (polarPoint2D p θ)) _
    (hf.comp (continuous_polarPoint2D continuous_fst continuous_snd))]
  simpa only [F, mul_assoc] using h

end QuantumTheory.Transport

namespace QuantumTheory.Transport.FiniteSiteFourier

open DiskGrid Set FiniteFourier
open scoped BigOperators Pointwise

noncomputable section

variable {ι : Type*}

/-- Square-torus Fourier weight in physical momentum units. If the lattice spacing
is `a`, the momentum mesh is `2πℏ/(Na)`; the orthonormal-site Fourier coefficient is the
area of one cell times the physical momentum quadrature. -/
theorem square_torus_fourier_weight (N : ℕ) [NeZero N] (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0) :
    (Fintype.card (ZMod N × ZMod N) : ℝ)⁻¹ =
      a ^ 2 * (2 * Real.pi * ℏ / (N * a)) ^ 2 / (2 * Real.pi * ℏ) ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  field_simp [ha, hℏ, hN, Real.pi_ne_zero]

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

end

noncomputable section

/-- Sample a Cartesian matrix field on the square torus, setting all momentum
labels outside the given disk to zero. This truncates the symbol being
transformed, not individual factors of a matrix product. -/
def cutoffSample {ι : Type*} (R : ℝ) (n : ℕ) (hn : 0 < n) {N : ℕ}
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (k : ZMod N × ZMod N) : Matrix ι ι ℂ :=
  (momentumDisk R).indicator B (centeredMomentum n hn k)

private theorem centeredPhase (N n : ℕ) [NeZero N] (hn : 0 < n)
    (a ℏ : ℝ) (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (hmesh : (n : ℝ)⁻¹ = 2 * Real.pi * ℏ / ((N : ℝ) * a))
    (x y : ℤ) (k : ZMod N × ZMod N) :
    ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N)) k =
      Complex.exp (Complex.I * ((dotProduct (centeredMomentum n hn k)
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
  rw [show dotProduct (centeredMomentum n hn k) ![a * (x : ℝ), a * (y : ℝ)] / ℏ =
      ((k.1.valMinAbs : ℝ) / n * (a * (x : ℝ))) / ℏ +
      ((k.2.valMinAbs : ℝ) / n * (a * (y : ℝ))) / ℏ from by
        simp [dotProduct, Fin.sum_univ_two, centeredMomentum, add_div]]
  rw [hmode, hmode]
  push_cast
  congr 1
  ring

/-- Entrywise identification of the actual zero-padded torus Fourier coefficient
with the same Cartesian sum used in the regulated polar limit. The factor
`a²` is the position-cell area, not part of the physical momentum measure.
The field may be a propagator, the measured `A X R`, or the source `R Y A`
without identifying those ordered matrix products. -/
theorem kernel_cutoffSample {ι : Type*}
    (N n : ℕ) [NeZero N] (hn : 0 < n) (R a ℏ : ℝ) [NeZero ℏ] (ha : a ≠ 0) (hℏ : ℏ ≠ 0)
    (hmesh : (n : ℝ)⁻¹ = 2 * Real.pi * ℏ / ((N : ℝ) * a))
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ))
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (x y : ℤ) (i j : ι) :
    inverseFourierCoeff (cutoffSample (N := N) R n hn B)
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
  let good : Set (ZMod N × ZMod N) := {k | centeredMomentum n hn k ∈ momentumDisk R}
  have sums : (∑ k : ZMod N × ZMod N, good.indicator (fun k => f (centeredMomentum n hn k)) k) =
      ∑' p : cutoffMomentumGrid R n, f p := by
    let g := fun k : ZMod N × ZMod N => f (centeredMomentum n hn k)
    calc
      _ = ∑' k, good.indicator g k := (tsum_fintype _).symm
      _ = ∑' k : good, g k := (tsum_subtype good g).symm
      _ = ∑' k : good, f (e k) := tsum_congr (fun _ => rfl)
      _ = _ := e.tsum_eq (fun p => f p)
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
  simp only [inverseFourierCoeff, Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  rw [show (∑ k : ZMod N × ZMod N,
      ZMod.rectangularFourierEquiv N N ((x : ZMod N), (y : ZMod N)) k * cutoffSample R n hn B k i j) =
      ∑' p : cutoffMomentumGrid R n, f p from by
    rw [← sums]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [centeredPhase N n hn a ℏ ha hℏ hmesh]
    by_cases hk : centeredMomentum n hn k ∈ momentumDisk R
    · rw [cutoffSample, Set.indicator_of_mem hk, Set.indicator_of_mem (show k ∈ good from hk)]
    · rw [cutoffSample, Set.indicator_of_notMem hk, Set.indicator_of_notMem (show k ∉ good from hk)]
      simp only [Matrix.zero_apply, mul_zero]]
  rw [wc', div_mul_eq_mul_div, ← mul_div_assoc]

/-- Zero-padding commutes with the ordered pointwise product. This permits
`A X R` and `R Y A` to be formed either before or after sampling, but does
not commute their matrix factors. -/
theorem cutoffSample_mul {ι : Type*} [Fintype ι] (R : ℝ) (n : ℕ) (hn : 0 < n) {N : ℕ}
    (B C : (Fin 2 → ℝ) → Matrix ι ι ℂ) :
    cutoffSample (N := N) R n hn (B * C) = cutoffSample R n hn B * cutoffSample R n hn C := by
  funext k
  exact congrFun (Set.indicator_mul (momentumDisk R) B C) (centeredMomentum n hn k)

section FixedDisplacement

open Filter PolarRadialKernels
open scoped Topology

variable {ι : Type*} [Fintype ι]

/-- Position-cell normalized Fourier block at an integer displacement on the
square torus of side `M(n+1)`, with momentum spacing `1/(n+1)`. -/
def physicalCutoffKernel (M n : ℕ) [NeZero M] (R ℏ : ℝ) [NeZero ℏ]
    (B : (Fin 2 → ℝ) → Matrix ι ι ℂ) (z : ℤ × ℤ) : Matrix ι ι ℂ :=
  let a : ℝ := 2 * Real.pi * ℏ / (M : ℝ)
  let N := M * (n + 1)
  have _ha : (a : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (NeZero.ne ℏ))
      (Nat.cast_ne_zero.mpr (NeZero.ne M))))
  ((a : ℂ) ^ 2)⁻¹ • inverseFourierCoeff (cutoffSample (N := N) R (n + 1) (Nat.succ_pos _) B)
    (ZMod.rectangularFourierEquiv N N ((z.1 : ZMod N), (z.2 : ZMod N)))

/-- Matrix-valued physical polar inverse Fourier transform at fixed momentum
cutoff. The Fourier phase and measure are the entrywise canonical ones. -/
def polarCutoffKernel (R ℏ : ℝ) [NeZero ℏ] (B : (Fin 2 → ℝ) → Matrix ι ι ℂ)
    (r : Fin 2 → ℝ) : Matrix ι ι ℂ :=
  fun i j => finiteCutoffMomentumPolarInverseFourier ℏ R
    (fun p θ => B (polarPoint2D p θ) i j) r

omit [Fintype ι] in
/-- Physical normalization cancels the site-cell factor before taking the
fixed-displacement momentum refinement. -/
theorem tendsto_physicalCutoffKernel (M : ℕ) [NeZero M] (R ℏ : ℝ) [NeZero ℏ] (hR : 0 ≤ R)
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
  letI : NeZero ℏ := ⟨hℏ⟩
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

end FixedDisplacement

end
end QuantumTheory.Transport.FiniteSiteFourier
