import LeanCondensedMatter.Math.LinearAlgebra.FiniteAverage
import LeanCondensedMatter.Transport.Disorder.Moments
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Gaussian crossed Hall diagrams

The X and Ψ kernels of [Ado et al., Eqs. (13a,b)–(14)](https://arxiv.org/pdf/1504.03658)
use two planar current insertions, not necessarily a two-dimensional internal space.
Only the trace algebra is generalized to arbitrary finite matrices. The model supplies
the Fourier-transformed current blocks, propagators, disorder weights and measure;
neither a weak-disorder limit nor vanishing of Ψ is assumed.
-/

namespace QuantumTheory.Transport

noncomputable section

/-- The two single-crossing Gaussian impurity topologies. -/
inductive GaussianCrossedDiagram where
  | x
  | psi
  deriving DecidableEq

instance : Fintype GaussianCrossedDiagram where
  elems := {.x, .psi}
  complete := by intro diagram; cases diagram <;> simp

/-- A finite sum over the two Gaussian crossed topologies is the `X` contribution plus the `Psi`
contribution. -/
theorem sum_gaussianCrossedDiagram {M : Type*} [AddCommMonoid M]
    (f : GaussianCrossedDiagram → M) :
    ∑ diagram : GaussianCrossedDiagram, f diagram = f .x + f .psi := by
  change ∑ diagram ∈ ({.x, .psi} : Finset GaussianCrossedDiagram), f diagram = _
  simp

variable {ι : Type*} [Fintype ι]

/-- Pointwise trace kernel for the two leading crossed Gaussian Hall topologies.

The separation type is required only to support `r ↦ -r`, allowing the same topology to be reused
for Cartesian real-space vectors and scalar radial coordinates.

The `realSpaceCurrentBlock` argument is Ado's `J_r` block from Eq. (14), not the local dressed vertex
`Γ`. For `x` this is
`Tr(Jˣ(r) Gᴿ(-r) Jʸ(r) Gᴬ(-r))`.

For `psi` the traced amplitude is
`Tr(Jˣ(r) Gᴿ(-r) Gᴿ(r) Jʸ(-r)) + h.c.`;
the Hermitian-conjugate contribution is represented after taking the trace as complex conjugation.
-/
def gaussianCrossedTraceKernel {R : Type*} [Neg R]
    (diagram : GaussianCrossedDiagram)
    (greenRetarded greenAdvanced : R → Matrix ι ι ℂ)
    (realSpaceCurrentBlock : Fin 2 → R → Matrix ι ι ℂ)
    (r : R) : ℂ :=
  match diagram with
  | .x =>
      Matrix.trace
        (realSpaceCurrentBlock 0 r * greenRetarded (-r) *
          realSpaceCurrentBlock 1 r * greenAdvanced (-r))
  | .psi =>
      let amplitude :=
        Matrix.trace
          (realSpaceCurrentBlock 0 r * greenRetarded (-r) * greenRetarded r *
            realSpaceCurrentBlock 1 (-r))
      amplitude + (starRingEnd ℂ) amplitude

/-- Normalize the difference of two source insertions without losing the conjugate Ψ
word: one disorder factor goes on the measured vertex and one square root on each
single propagator. This is exact before taking any limits. -/
theorem gaussianCrossedTraceKernel_weighted_source_sub {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A X Y Z : R → Matrix ι ι ℂ) (r : R) (W : ℝ) (hW : 0 ≤ W) :
    (W : ℂ)^2 * (gaussianCrossedTraceKernel d G A ![X,Y] r -
        gaussianCrossedTraceKernel d G A ![X,Z] r) =
      gaussianCrossedTraceKernel d (fun x => ((√W : ℝ) : ℂ) • G x)
        (fun x => ((√W : ℝ) : ℂ) • A x)
        ![(fun x => (W : ℂ) • X x), (fun x => Y x - Z x)] r := by
  have hs : ((√W : ℝ) : ℂ)^2 = (W : ℂ) := by exact_mod_cast Real.sq_sqrt hW
  rw [← hs]
  cases d <;> simp only [gaussianCrossedTraceKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    smul_smul, smul_eq_mul, map_mul, map_sub, map_pow, Complex.conj_ofReal] <;> ring

/-- Scaling all four blocks by a common real factor scales the crossed trace by
its fourth power, including the conjugate Ψ word. -/
theorem gaussianCrossedTraceKernel_smul_real {D : Type*} [Neg D]
    (d : GaussianCrossedDiagram) (a : ℝ) (R A : D → Matrix ι ι ℂ)
    (J : Fin 2 → D → Matrix ι ι ℂ) (r : D) :
    gaussianCrossedTraceKernel d (fun r => (a : ℂ) • R r) (fun r => (a : ℂ) • A r)
        (fun i r => (a : ℂ) • J i r) r =
      (a : ℂ)^4 * gaussianCrossedTraceKernel d R A J r := by
  cases d <;> simp only [gaussianCrossedTraceKernel, smul_mul_assoc, mul_smul_comm,
    smul_smul, Matrix.trace_smul, smul_eq_mul, map_mul, Complex.conj_ofReal, mul_add]
  all_goals ring

/-- Normalize a two-vertex subtraction by telescoping the left and right
current differences. The same square-root-disorder factor goes on each single
propagator, and the remaining weight goes on the current that was not subtracted. -/
theorem gaussianCrossedTraceKernel_weighted_sub {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A X Y U V : R → Matrix ι ι ℂ) (r : R) (W : ℝ) (hW : 0 ≤ W) :
    (W : ℂ)^2 * (gaussianCrossedTraceKernel d G A ![X,Y] r -
        gaussianCrossedTraceKernel d G A ![U,V] r) =
      let R' := fun x => ((√W : ℝ) : ℂ) • G x
      let A' := fun x => ((√W : ℝ) : ℂ) • A x
      gaussianCrossedTraceKernel d R' A' ![(fun x => (W : ℂ) • X x), (fun x => Y x - V x)] r +
      gaussianCrossedTraceKernel d R' A' ![(fun x => X x - U x), (fun x => (W : ℂ) • V x)] r := by
  have hs : ((√W : ℝ) : ℂ)^2 = (W : ℂ) := by exact_mod_cast Real.sq_sqrt hW
  rw [← hs]
  cases d <;> simp only [gaussianCrossedTraceKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    smul_smul, smul_eq_mul, map_mul, map_sub, map_pow, Complex.conj_ofReal] <;> ring

/-- Ordered trace around four impurity positions, before any identification of positions.
The two current blocks each include one retarded and one advanced leg in Eq. (14);
the extra propagators come from the placement of the four impurities. In the Ψ case the
mirror trace is included by conjugation. Impurity amplitudes themselves are real scalars
and multiply this word outside the internal matrix trace. -/
def impurityTraceWord {S R : Type*} (diagram : GaussianCrossedDiagram)
    (separation : S → S → R) (greenR greenA : R → Matrix ι ι ℂ)
    (current : Fin 2 → R → Matrix ι ι ℂ) (a b c d : S) : ℂ :=
  match diagram with
  | .x =>
      Matrix.trace
        (current 0 (separation a b) * greenR (separation b c) *
          current 1 (separation c d) * greenA (separation d a))
  | .psi =>
      let amplitude := Matrix.trace
        (current 0 (separation a b) * greenR (separation b c) *
          greenR (separation c d) * current 1 (separation d a))
      amplitude + (starRingEnd ℂ) amplitude

open scoped BigOperators

/-- With an explicitly supplied fourth-moment Wick identity, the two noncrossing pairings
of four cyclic positions retain their own trace weights. The crossing `(13)(24)` for
site-diagonal pair moments instead identifies opposite positions and evaluates the
existing X or Ψ kernel. This is a finite fourth-order trace calculation with supplied
propagators, not an equality with a resummed ladder or the full conductivity. -/
theorem average_fourth_impurityTraceWord_eq_noncrossing_add_crossed
    {H Ω S R : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype Ω] [Fintype S] [DecidableEq S] [Neg R]
    (ens : FiniteDisorderEnsemble (H := H) (Ω := Ω))
    (u : Ω → S → ℝ) (variance : ℝ)
    (hpair : ∀ a b, ens.scalarPairMoment u a b = if b = a then (variance : ℂ) else 0)
    (hfour : ∀ a b c d,
      ens.average (fun ω => (u ω a : ℂ) * u ω b * u ω c * u ω d) =
        ens.scalarPairMoment u a b * ens.scalarPairMoment u c d +
          ens.scalarPairMoment u a c * ens.scalarPairMoment u b d +
          ens.scalarPairMoment u a d * ens.scalarPairMoment u b c)
    (diagram : GaussianCrossedDiagram) (separation : S → S → R)
    (hsep : ∀ a b, separation b a = -separation a b)
    (greenR greenA : R → Matrix ι ι ℂ) (current : Fin 2 → R → Matrix ι ι ℂ) :
    let W := impurityTraceWord diagram separation greenR greenA current
    let C := ens.scalarPairMoment u
    ens.average (fun ω => ∑ a, ∑ b, ∑ c, ∑ d,
        ((u ω a : ℂ) * u ω b * u ω c * u ω d) * W a b c d) =
      (∑ a, ∑ b, ∑ c, ∑ d, (C a b * C c d + C a d * C b c) * W a b c d) +
        ∑ a, ∑ b, (variance : ℂ) ^ 2 *
          gaussianCrossedTraceKernel diagram greenR greenA current (separation a b) := by
  let W := impurityTraceWord diagram separation greenR greenA current
  have h (a b : S) :
      W a b a b = gaussianCrossedTraceKernel diagram greenR greenA current (separation a b) := by
    cases diagram <;> simp only [W, impurityTraceWord, gaussianCrossedTraceKernel, hsep a b]
  simpa only [← pow_two, h] using ens.average.map_fourth_moment_sum_of_wick
    (fun ω i => (u ω i : ℂ)) (ens.scalarPairMoment u) (fun _ => (variance : ℂ)) hpair hfour W

/-- The four-matrix trace is bilinear in the two current insertions.
Rotating these two source currents by opposite plane-vector axes produces a
constant antisymmetric term and the two traceless second harmonics. This
algebraic fact applies to both crossed topologies before complex conjugation. -/
private theorem trace_four_rotated_currents
    (A B C D G H : Matrix ι ι ℂ) (c s : ℝ) :
    Matrix.trace
      ((((c : ℂ) • A - (s : ℂ) • B) * G) *
        ((s : ℂ) • C + (c : ℂ) • D) * H) =
      (c : ℂ) ^ 2 * Matrix.trace (A * G * D * H) -
        (s : ℂ) ^ 2 * Matrix.trace (B * G * C * H) +
        ((c : ℂ) * (s : ℂ)) *
          (Matrix.trace (A * G * C * H) -
            Matrix.trace (B * G * D * H)) := by
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

/-- The four-current tensor values that enter a rotated crossed source pair.
In the `Psi` branch the Hermitian-conjugate trace is included exactly as in
the canonical crossed topology, so the rotation coefficients must be real. -/
theorem gaussianCrossedTraceKernel_rotated_sources
    {R : Type*} [Neg R] (diagram : GaussianCrossedDiagram)
    (greenRetarded greenAdvanced : R → Matrix ι ι ℂ)
    (current : Fin 2 → R → Matrix ι ι ℂ) (r : R) (c s : ℝ) :
    gaussianCrossedTraceKernel diagram greenRetarded greenAdvanced
        (fun axis ρ =>
          if axis = 0 then
            (c : ℂ) • current 0 ρ - (s : ℂ) • current 1 ρ
          else
            (s : ℂ) • current 0 ρ + (c : ℂ) • current 1 ρ) r =
      (c : ℂ) ^ 2 *
        gaussianCrossedTraceKernel diagram greenRetarded greenAdvanced current r -
      (s : ℂ) ^ 2 *
        gaussianCrossedTraceKernel diagram greenRetarded greenAdvanced
          (fun axis ρ => if axis = 0 then current 1 ρ else current 0 ρ) r +
      (c : ℂ) * (s : ℂ) *
        (gaussianCrossedTraceKernel diagram greenRetarded greenAdvanced
            (fun _ ρ => current 0 ρ) r -
          gaussianCrossedTraceKernel diagram greenRetarded greenAdvanced
            (fun _ ρ => current 1 ρ) r) := by
  cases diagram with
  | x =>
      simp only [gaussianCrossedTraceKernel, ↓reduceIte]
      exact trace_four_rotated_currents
        (current 0 r) (current 1 r) (current 0 r) (current 1 r)
        (greenRetarded (-r)) (greenAdvanced (-r)) c s
  | psi =>
      classical
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hamplitude := trace_four_rotated_currents
        (current 0 r) (current 1 r)
        (current 0 (-r)) (current 1 (-r))
        (greenRetarded (-r) * greenRetarded r) (1 : Matrix ι ι ℂ) c s
      simp only [Matrix.mul_assoc, Matrix.mul_one] at hamplitude
      have hconj := congrArg (starRingEnd ℂ) hamplitude
      simp only [map_add, map_sub, map_mul, map_pow] at hconj
      have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := by simp
      have hs : (starRingEnd ℂ) (s : ℂ) = (s : ℂ) := by simp
      rw [hc, hs] at hconj
      simp only [gaussianCrossedTraceKernel, ↓reduceIte,
        ite_eq_right h10, Matrix.mul_assoc]
      rw [hconj, hamplitude]
      ring

/-- Antisymmetrizing the current insertions before integration gives one trace
for X and a trace paired with its complex conjugate for Psi. -/
theorem gaussianCrossedTraceKernel_sub_swapped {R : Type*} [Neg R]
    (diagram : GaussianCrossedDiagram) (greenR greenA : R → Matrix ι ι ℂ)
    (current : Fin 2 → R → Matrix ι ι ℂ) (r : R) :
    gaussianCrossedTraceKernel diagram greenR greenA
        (fun axis ρ => current (if axis = 0 then 0 else 1) ρ) r -
      gaussianCrossedTraceKernel diagram greenR greenA
        (fun axis ρ => current (if axis = 0 then 1 else 0) ρ) r =
      match diagram with
      | .x =>
          Matrix.trace
            ((current 0 r * greenR (-r) * current 1 r -
                current 1 r * greenR (-r) * current 0 r) *
              greenA (-r))
      | .psi =>
          let amplitude := Matrix.trace
            (current 0 r * greenR (-r) * greenR r * current 1 (-r) -
              current 1 r * greenR (-r) * greenR r * current 0 (-r))
          amplitude + (starRingEnd ℂ) amplitude := by
  cases diagram with
  | x => simp [gaussianCrossedTraceKernel, Matrix.sub_mul, Matrix.trace_sub]
  | psi =>
      simp [gaussianCrossedTraceKernel, Matrix.trace_sub]
      abel

/-- The trace-level `Psi` kernel is real by construction of its Hermitian-conjugate pair. -/
@[simp] theorem gaussianCrossedTraceKernel_psi_im {R : Type*} [Neg R]
    (greenRetarded greenAdvanced : R → Matrix ι ι ℂ)
    (realSpaceCurrentBlock : Fin 2 → R → Matrix ι ι ℂ)
    (r : R) :
    (gaussianCrossedTraceKernel .psi greenRetarded greenAdvanced realSpaceCurrentBlock r).im = 0 := by
  simp [gaussianCrossedTraceKernel]

/-- A common similarity transformation cancels in the X trace and in both terms of Ψ. -/
theorem gaussianCrossedTraceKernel_conjugate [DecidableEq ι] {R : Type*} [Neg R]
    (diagram : GaussianCrossedDiagram) (greenR greenA : R → Matrix ι ι ℂ)
    (current : Fin 2 → R → Matrix ι ι ℂ) (r : R) (U V : Matrix ι ι ℂ) (hVU : V * U = 1) :
    gaussianCrossedTraceKernel diagram
        (fun t => U * greenR t * V) (fun t => U * greenA t * V)
        (fun i t => U * current i t * V) r =
      gaussianCrossedTraceKernel diagram greenR greenA current r := by
  have h (A B C D : Matrix ι ι ℂ) :
      Matrix.trace ((U * A * V) * (U * B * V) * (U * C * V) * (U * D * V)) =
        Matrix.trace (A * B * C * D) := by
    calc
      _ = Matrix.trace (U * (A * B * C * D) * V) := by
        simp only [Matrix.mul_assoc]
        repeat rw [← Matrix.mul_assoc V U, hVU, Matrix.one_mul]
      _ = _ := by rw [Matrix.trace_mul_cycle, hVU, Matrix.one_mul]
  cases diagram <;> simp only [gaussianCrossedTraceKernel, h]

open scoped Topology Matrix.Norms.Operator
open Filter MeasureTheory

private theorem norm_trace_four_le (A B C D : Matrix ι ι ℂ) :
    ‖Matrix.trace (A * B * C * D)‖ ≤ (Fintype.card ι : ℝ) * (‖A‖ * ‖B‖ * ‖C‖ * ‖D‖) := by
  classical
  let M := A * B * C * D
  calc
    ‖Matrix.trace M‖ ≤ ∑ i, ‖M i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖M‖ := Finset.sum_le_sum fun i _ => Matrix.norm_apply_le_linfty_opNorm M i i
    _ = (Fintype.card ι : ℝ) * ‖M‖ := by simp
    _ ≤ _ := by
      dsimp only [M]
      gcongr
      calc
        ‖A * B * C * D‖ ≤ ‖A * B * C‖ * ‖D‖ := norm_mul_le _ _
        _ ≤ (‖A * B‖ * ‖C‖) * ‖D‖ := by gcongr; apply norm_mul_le
        _ ≤ _ := by gcongr; apply norm_mul_le

/-- Pointwise bound for both crossed words, including the conjugate in Ψ.
The current product uses the actual evaluation points, including the reflected Ψ source. -/
theorem norm_gaussianCrossedTraceKernel_le {R : Type*} [Neg R] (d : GaussianCrossedDiagram)
    (G A : R → Matrix ι ι ℂ) (J : Fin 2 → R → Matrix ι ι ℂ) (r : R) :
    let S := match d with | .x => A (-r) | .psi => G r
    let t := match d with | .x => r | .psi => -r
    let k : ℝ := match d with | .x => 1 | .psi => 2
    ‖gaussianCrossedTraceKernel d G A J r‖ ≤
      k * (Fintype.card ι : ℝ) * (‖J 0 r‖ * ‖J 1 t‖) * (‖G (-r)‖ * ‖S‖) := by
  cases d with
  | x => exact (norm_trace_four_le (J 0 r) (G (-r)) (J 1 r) (A (-r))).trans_eq (by ring)
  | psi =>
    let z := Matrix.trace (J 0 r * G (-r) * G r * J 1 (-r))
    change ‖z + (starRingEnd ℂ) z‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [Complex.norm_conj, ← two_mul]
    exact ((mul_le_mul_of_nonneg_left
      (norm_trace_four_le (J 0 r) (G (-r)) (G r) (J 1 (-r))) (by norm_num)).trans_eq (by ring))

/-- Integrated X/Ψ bound for the actual ordered words. The measure may already be restricted to
a displacement tail. The retarded factor at `-r` is paired by Cauchy–Schwarz with the advanced
factor at `-r` (X) or the retarded factor at `r` (Ψ); the latter also has its conjugate word.
In particular, a uniformly small first current and bounded defect current control the absolute
integral when the two Green factors are bounded in L². This does not derive the L² norms from
a momentum-space model or interchange limits. -/
theorem integral_norm_gaussianCrossedTraceKernel_le
    {R : Type*} [Neg R] [MeasurableSpace R] (μ : Measure R)
    (d : GaussianCrossedDiagram) (G A : R → Matrix ι ι ℂ)
    (J : Fin 2 → R → Matrix ι ι ℂ) (δ M : ℝ) (hδ : 0 ≤ δ) (hM : 0 ≤ M) :
    let S := fun r : R => match d with | .x => A (-r) | .psi => G r
    let t := fun r : R => match d with | .x => r | .psi => -r
    let k : ℝ := match d with | .x => 1 | .psi => 2
    AEStronglyMeasurable (gaussianCrossedTraceKernel d G A J) μ →
    (∀ᵐ r ∂μ, ‖J 0 r‖ ≤ δ ∧ ‖J 1 (t r)‖ ≤ M) →
    MemLp (fun r => G (-r)) 2 μ → MemLp S 2 μ →
    Integrable (gaussianCrossedTraceKernel d G A J) μ ∧
      ∫ r, ‖gaussianCrossedTraceKernel d G A J r‖ ∂μ ≤
        k * (Fintype.card ι : ℝ) * δ * M *
          (Real.sqrt (∫ r, ‖G (-r)‖ ^ 2 ∂μ) * Real.sqrt (∫ r, ‖S r‖ ^ 2 ∂μ)) := by
  classical
  intro S t k hm hJ hG hS
  let C := k * (Fintype.card ι : ℝ) * δ * M
  have hk : 0 ≤ k := by cases d <;> norm_num [k]
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hb : ∀ᵐ r ∂μ, ‖gaussianCrossedTraceKernel d G A J r‖ ≤ C * (‖G (-r)‖ * ‖S r‖) := by
    filter_upwards [hJ] with r hr
    refine (norm_gaussianCrossedTraceKernel_le d G A J r).trans ?_
    change k * (Fintype.card ι : ℝ) * (‖J 0 r‖ * ‖J 1 (t r)‖) * (‖G (-r)‖ * ‖S r‖) ≤ _
    calc
      _ ≤ k * (Fintype.card ι : ℝ) * (δ * M) * (‖G (-r)‖ * ‖S r‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hr.1 hr.2 (norm_nonneg _) hδ) (by positivity)) (by positivity)
      _ = _ := by dsimp [C]; ring
  have hi : Integrable (fun r => ‖G (-r)‖ * ‖S r‖) μ := hG.norm.integrable_mul hS.norm
  have hiC := hi.const_mul C
  have hI := hiC.mono' hm hb
  refine ⟨hI, (integral_mono_ae hI.norm hiC hb).trans ?_⟩
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  have hG' : MemLp (fun r => G (-r)) (ENNReal.ofReal 2) μ := by simpa using hG
  have hS' : MemLp S (ENNReal.ofReal 2) μ := by simpa using hS
  simpa [Real.sqrt_eq_rpow] using integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hG' hS'

private theorem sqrt_mass_restrict_le {R : Type*} [MeasurableSpace R] {μ : Measure R}
    {F : R → Matrix ι ι ℂ} (hF : MemLp F 2 μ) (s : Set R) :
    Real.sqrt (∫ r in s, ‖F r‖ ^ 2 ∂μ) ≤ Real.sqrt (∫ r, ‖F r‖ ^ 2 ∂μ) := by
  apply Real.sqrt_le_sqrt
  exact integral_mono_measure Measure.restrict_le_self (.of_forall fun _ => sq_nonneg _)
    (hF.integrable_norm_pow (p := 2) (by decide))

/-- Vanishing compact-window integrals extend to the whole displacement domain
when the tail is bounded by an arbitrarily small multiple of the product of
two functions with bounded product of L² norms. This form also applies to sums
of crossed words whose small currents occur in different positions. -/
theorem tendsto_integral_of_window_tail_le_mul_norm
    {R T : Type*} [MeasurableSpace R] (μ : Measure R) (L : Filter T)
    (K : T → R → ℂ) (G A : T → R → Matrix ι ι ℂ)
    (D : ℕ → Set R) (hD : ∀ n, MeasurableSet (D n))
    (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ᶠ u in L, AEStronglyMeasurable (K u) μ ∧ MemLp (G u) 2 μ ∧
      MemLp (A u) 2 μ ∧
      Real.sqrt (∫ r, ‖G u r‖ ^ 2 ∂μ) * Real.sqrt (∫ r, ‖A u r‖ ^ 2 ∂μ) ≤ B)
    (hlocal : ∀ n, (∀ᶠ u in L, IntegrableOn (K u) (D n) μ) ∧
      Filter.Tendsto (fun u => ∫ r in D n, K u r ∂μ) L (𝓝 0))
    (htail : ∀ δ > 0, ∃ n, ∀ᶠ u in L, ∀ᵐ r ∂(μ.restrict (D n)ᶜ),
      ‖K u r‖ ≤ δ * (‖G u r‖ * ‖A u r‖)) :
    Filter.Tendsto (fun u => ∫ r, K u r ∂μ) L (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := (ε / 2) / (B + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n, hn⟩ := htail δ hδ
  obtain ⟨hI, hlim⟩ := hlocal n
  filter_upwards [hG, hI, Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε), hn]
    with u hu hi hsmall hj
  obtain ⟨hm, hR, hS, hmass⟩ := hu
  let μ' := μ.restrict (D n)ᶜ
  have hR' : MemLp (G u) 2 μ' := hR.restrict _
  have hS' : MemLp (A u) 2 μ' := hS.restrict _
  have hI' : Integrable (fun r => ‖G u r‖ * ‖A u r‖) μ' :=
    hR'.norm.integrable_mul hS'.norm
  have hc : Integrable (K u) μ' := (hI'.const_mul δ).mono' hm.restrict hj
  have hbound : ‖∫ r in (D n)ᶜ, K u r ∂μ‖ ≤ δ * B := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_ae hc.norm (hI'.const_mul δ) hj).trans ?_)
    rw [integral_const_mul]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    have hR'' : MemLp (G u) (ENNReal.ofReal 2) μ' := by simpa using hR'
    have hS'' : MemLp (A u) (ENNReal.ofReal 2) μ' := by simpa using hS'
    calc
      _ ≤ Real.sqrt (∫ r in (D n)ᶜ, ‖G u r‖ ^ 2 ∂μ) *
          Real.sqrt (∫ r in (D n)ᶜ, ‖A u r‖ ^ 2 ∂μ) := by
        simpa [μ', Real.sqrt_eq_rpow] using integral_mul_norm_le_Lp_mul_Lq
          Real.HolderConjugate.two_two hR'' hS''
      _ ≤ _ := (mul_le_mul (sqrt_mass_restrict_le hR _) (sqrt_mass_restrict_le hS _)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans hmass
  have hi' : Integrable (K u) μ := by
    simpa only [Set.union_compl_self, integrableOn_univ] using hi.union hc
  rw [dist_zero_right, ← integral_add_compl (hD n) hi']
  apply (norm_add_le _ _).trans_lt
  rw [dist_zero_right] at hsmall
  have heq : δ * (B + 1) = ε / 2 := div_mul_cancel₀ _ (by linarith : B + 1 ≠ 0)
  linarith only [hsmall, hbound, heq, hδ]

/-- A finite-window limit extends to the full displacement integral if the first current
becomes uniformly small outside suitably large windows, the defect current stays bounded
there, and the product of the two global Green L² masses stays bounded. No decay of either
Green function in displacement is required. The parameter filter may encode ordered limits. -/
theorem tendsto_integral_gaussianCrossedTraceKernel_of_window_tail
    {R T : Type*} [Neg R] [MeasurableSpace R] (μ : Measure R) (L : Filter T)
    (d : GaussianCrossedDiagram) (G A : T → R → Matrix ι ι ℂ)
    (J : T → Fin 2 → R → Matrix ι ι ℂ) (D : ℕ → Set R) (hD : ∀ n, MeasurableSet (D n))
    (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) :
    let K := fun u => gaussianCrossedTraceKernel d (G u) (A u) (J u)
    let S := fun u r => match d with | .x => A u (-r) | .psi => G u r
    let t := fun r : R => match d with | .x => r | .psi => -r
    (∀ᶠ u in L, AEStronglyMeasurable (K u) μ ∧ MemLp (fun r => G u (-r)) 2 μ ∧
      MemLp (S u) 2 μ ∧
      Real.sqrt (∫ r, ‖G u (-r)‖ ^ 2 ∂μ) * Real.sqrt (∫ r, ‖S u r‖ ^ 2 ∂μ) ≤ B) →
    (∀ n, (∀ᶠ u in L, IntegrableOn (K u) (D n) μ) ∧
      Filter.Tendsto (fun u => ∫ r in D n, K u r ∂μ) L (𝓝 0)) →
    (∀ δ > 0, ∃ n, ∀ᶠ u in L, ∀ᵐ r ∂(μ.restrict (D n)ᶜ),
      ‖J u 0 r‖ ≤ δ ∧ ‖J u 1 (t r)‖ ≤ M) →
    Filter.Tendsto (fun u => ∫ r, K u r ∂μ) L (𝓝 0) := by
  intro K S t hG hlocal htail
  let k : ℝ := match d with | .x => 1 | .psi => 2
  have hk : 0 ≤ k := by cases d <;> norm_num [k]
  apply tendsto_integral_of_window_tail_le_mul_norm μ L K (fun u r => G u (-r)) S D hD B hB hG hlocal
  intro ε hε
  let C := k * (Fintype.card ι : ℝ) * M
  let δ := ε / (C + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨n, hn⟩ := htail δ hδ
  refine ⟨n, ?_⟩
  filter_upwards [hn] with u hu
  filter_upwards [hu] with r hr
  refine (norm_gaussianCrossedTraceKernel_le d (G u) (A u) (J u) r).trans ?_
  change k * (Fintype.card ι : ℝ) * (‖J u 0 r‖ * ‖J u 1 (t r)‖) *
    (‖G u (-r)‖ * ‖S u r‖) ≤ _
  have heq : δ * (C + 1) = ε := div_mul_cancel₀ _ (by linarith : C + 1 ≠ 0)
  have hsmall : δ * C ≤ ε := by linarith
  calc
    _ ≤ k * (Fintype.card ι : ℝ) * (δ * M) * (‖G u (-r)‖ * ‖S u r‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul hr.1 hr.2 (norm_nonneg _) hδ.le) (by positivity)) (by positivity)
    _ = (δ * C) * (‖G u (-r)‖ * ‖S u r‖) := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)

end

end QuantumTheory.Transport
