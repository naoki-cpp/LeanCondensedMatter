import LeanCondensedMatter.Models.MassiveDirac.Keldysh.Vertex
import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Dilution criterion for the quadratic slice

[Onoda, Sugimoto and Nagaosa, Fig. 4](https://arxiv.org/pdf/cond-mat/0605580#page=4).
Keep the strength, band, charge and cutoff fixed. First take the boundary
value at positive density. In the outer limit the leading RA propagation
is real and the two current residues differ by a quarter turn between the
longitudinal and Hall channels. These pole estimates are hypotheses.
-/

namespace QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField

noncomputable section

open QuantumTheory.Transport Filter
open Complex (I)
open scoped Topology

private theorem diagonal_amplitude {n u g z : ℂ} (hn : n ≠ 0)
    (h : z = n * u + u * (g * z)) :
    1 - u * g ≠ 0 ∧ z / n = u / (1 - u * g) := by
  have he : z * (1 - u * g) = n * u := by linear_combination h
  have hd : 1 - u * g ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at he
    have hu := (mul_eq_zero.mp he.symm).resolve_left hn
    simp [hu] at hd
  exact ⟨hd, (div_eq_div_iff hn hd).mpr (he.trans (mul_comm n u))⟩

/-- The two pole factors and their exact dependence on the impurity strength.
The loop itself is evaluated on the self-consistent branch. -/
theorem weight_eq (D : OnodaField) {E : ℝ} (sol : D.SolvesAt E) (hn : 0 < D.density) :
    let G := D.loop .retarded E
    let u := (D.strength : ℂ)
    1 - u * G 0 0 ≠ 0 ∧ 1 - u * G 1 1 ≠ 0 ∧
      D.weight E = (u / (1 - u * G 0 0)) * star (u / (1 - u * G 1 1)) := by
  intro G u
  obtain ⟨h, hs⟩ := (D.equilibrium sol .retarded).2
  let S := D.selfEnergy .retarded E
  let T := scalarImpurityTMatrix u G h
  have he : S = (D.density : ℂ) • T := hs
  have hf : S = (D.density : ℂ) • (u • (1 : Matrix2)) + u • (G * S) := by
    calc
      S = (D.density : ℂ) • (u • (1 : Matrix2) + u • (G * T)) :=
        he.trans (congrArg (fun M : Matrix2 => (D.density : ℂ) • M)
          (scalarImpurityTMatrix_fixedPoint u G h))
      _ = _ := by
        rw [he, smul_add, mul_smul_comm, smul_comm (D.density : ℂ) u (G * T)]
  have hs' : S = D.scalar E • (1 : Matrix2) + D.axial E • InternalSpace.pauliZ := rfl
  have h0 : D.scalar E + D.axial E = D.density * u +
      u * (G 0 0 * (D.scalar E + D.axial E)) := by
    simpa [hs', Matrix.mul_apply, Fin.sum_univ_two, InternalSpace.pauliZ] using
      congrArg (fun M : Matrix2 => M 0 0) hf
  have h1 : D.scalar E - D.axial E = D.density * u +
      u * (G 1 1 * (D.scalar E - D.axial E)) := by
    simpa [hs', Matrix.mul_apply, Fin.sum_univ_two, InternalSpace.pauliZ, sub_eq_add_neg] using
      congrArg (fun M : Matrix2 => M 1 1) hf
  have hne := Complex.ofReal_ne_zero.mpr hn.ne'
  obtain ⟨hd, hplus⟩ := diagonal_amplitude hne h0
  obtain ⟨hd', hminus⟩ := diagonal_amplitude hne h1
  exact ⟨hd, hd', by rw [weight, hplus, hminus]⟩

/-- The quantities needed in one measured coordinate. Only the trace
integrals carry the sheet normalization and the extra factor of density. -/
structure Moments where
  /-- Upper-lower product of scattering amplitudes. -/
  w : ℂ
  /-- Upper RA integral including density. -/
  k : ℂ
  /-- Lower RA integral including density. -/
  l : ℂ
  /-- Bare surface including the RR and AA subtraction. -/
  bare : ℂ
  /-- Upper source contracted with the measured RA integral. -/
  upper : ℂ
  /-- Lower source contracted with the measured RA integral. -/
  lower : ℂ
  /-- Occupied response including both field insertions. -/
  sea : ℂ

/-- Resummed, density-scaled sheet response with both spectral terms. -/
def Moments.total (m : Moments) : ℂ :=
  m.bare + dressed m.w m.upper m.k + dressed (star m.w) m.lower m.l + m.sea

variable (D : OnodaField)

/-- Density times the longitudinal (r = 0) or antisymmetric Hall (r = 1)
projection in units of e²/h. -/
def sheet (r : Fin 2) : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    let p := (⟨f⟩ : ConductivityTensor (Fin 2)).dimensionlessPair D.charge D.hbar
    (D.density : ℂ) * (if r = 0 then p.sxx else p.sxy)
  map_add' := by
    intro f g
    fin_cases r <;>
      simp [ConductivityTensor.dimensionlessPair, ConductivityTensor.longitudinal,
        ConductivityTensor.hallComponent, dimensionlessSheetConductivity] <;> ring
  map_smul' := by
    intro a f
    fin_cases r <;>
      simp [ConductivityTensor.dimensionlessPair, ConductivityTensor.longitudinal,
        ConductivityTensor.hallComponent, dimensionlessSheetConductivity] <;> ring

/-- Pre-resummation moments of a finite-width slice. The same propagation
integrals k and l enter both current directions. -/
def moments (r : Fin 2) (a μ : ℝ) (b c : Fin 2 → ℂ) (k l : ℂ) : Moments where
  w := D.weight μ
  k := k
  l := l
  bare := D.sheet r (fun i j => D.responseIntegral i (D.surface j μ 0))
  upper := D.sheet r (fun i j => b j * D.responseIntegral i (D.pair μ raising))
  lower := D.sheet r (fun i j => c j * D.responseIntegral i (D.pair μ lowering))
  sea := D.sheet r (fun i j => D.response.sigmaII i j a μ D.hbar D.cutoff)

/-- Substituting the circular solution into the actual Keldysh tensor.
Only the surface vertex at μ is fixed. The sea is unchanged. -/
theorem sheet_eq_total (r : Fin 2) (a μ : ℝ) (b c : Fin 2 → ℂ) (k l : ℂ)
    (hu : ∀ j, D.surfaceSelfEnergy j μ = vertex (D.weight μ) (b j) (c j) k l)
    (hf : ∀ i j, DiskIntegrable D.cutoff (D.measured i (D.surface j μ 0)))
    (hg : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising)))
    (hh : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ lowering))) :
    D.sheet r (fun i j => D.response.sigmaI i j μ D.hbar D.cutoff +
      D.response.sigmaII i j a μ D.hbar D.cutoff) = (D.moments r a μ b c k l).total := by
  let w := D.weight μ
  have he : (fun i j => D.response.sigmaI i j μ D.hbar D.cutoff +
      D.response.sigmaII i j a μ D.hbar D.cutoff) =
      (fun i j => D.responseIntegral i (D.surface j μ 0)) +
      (w / (1 - w * k)) • (fun i j => b j * D.responseIntegral i (D.pair μ raising)) +
      (star w / (1 - star w * l)) • (fun i j => c j * D.responseIntegral i (D.pair μ lowering)) +
      (fun i j => D.response.sigmaII i j a μ D.hbar D.cutoff) := by
    funext i j
    change D.responseIntegral i (D.surface j μ (D.surfaceSelfEnergy j μ)) + _ = _
    rw [hu, vertex, D.responseIntegral_surface i (hf i j) (hg i) (hh i)]
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dressed]
    ring
  rw [he, map_add, map_add, map_add, map_smul, map_smul]
  simp only [w, Moments.total, moments, dressed, smul_eq_mul]
  ring

namespace Moments

/-- Convergence of the individual scattering, propagation and trace integrals.
These conditions do not involve the dressed vertex or the Hall ratio. -/
structure Limits {α : Type*} (m : α → Moments) (F : Filter α) (p : Moments) : Prop where
  weight : Tendsto (fun x => (m x).w) F (𝓝 p.w)
  upper_pair : Tendsto (fun x => (m x).k) F (𝓝 p.k)
  lower_pair : Tendsto (fun x => (m x).l) F (𝓝 p.l)
  source : Tendsto (fun x => (m x).bare) F (𝓝 p.bare)
  upper_trace : Tendsto (fun x => (m x).upper) F (𝓝 p.upper)
  lower_trace : Tendsto (fun x => (m x).lower) F (𝓝 p.lower)
  occupied : Tendsto (fun x => (m x).sea) F (𝓝 p.sea)

/-- Apply first to broadening at fixed density, then to the boundary data
as the density goes to zero. -/
theorem Limits.tendsto_total {α : Type*} {m : α → Moments} {F : Filter α} {p : Moments}
    (h : Limits m F p) (hk : 1 - p.w * p.k ≠ 0) (hl : 1 - star p.w * p.l ≠ 0) :
    Tendsto (fun x => (m x).total) F (𝓝 p.total) :=
  ((h.source.add ((h.weight.mul h.upper_trace).div
    (tendsto_const_nhds.sub (h.weight.mul h.upper_pair)) hk)).add
    ((h.weight.star.mul h.lower_trace).div
      (tendsto_const_nhds.sub (h.weight.star.mul h.lower_pair)) hl)).add h.occupied

/-- Real sheet coordinate after removal of the density factor. -/
def dc (p : Moments) (n : ℝ) : ℝ := p.total.re / n

private theorem Limits.boundary {m : ℝ → ℝ → Moments} {p : ℝ → Moments} {q : Moments}
    (hp : Limits p (𝓝[>] 0) q) (hk : 1 - q.w * q.k ≠ 0) (hl : 1 - star q.w * q.l ≠ 0)
    (h : ∀ᶠ n in 𝓝[>] (0 : ℝ), Limits (m n) (𝓝[>] 0) (p n)) :
    ∀ᶠ n in 𝓝[>] (0 : ℝ), Tendsto (fun η => (m n η).dc n) (𝓝[>] 0) (𝓝 ((p n).dc n)) := by
  have hu : Tendsto (fun n => 1 - (p n).w * (p n).k) (𝓝[>] 0) (𝓝 (1 - q.w * q.k)) :=
    tendsto_const_nhds.sub (hp.weight.mul hp.upper_pair)
  have hd : Tendsto (fun n => 1 - star (p n).w * (p n).l) (𝓝[>] 0)
      (𝓝 (1 - star q.w * q.l)) := tendsto_const_nhds.sub (hp.weight.star.mul hp.lower_pair)
  filter_upwards [h, hu.eventually_ne hk, hd.eventually_ne hl] with n hn hn₁ hn₂
  exact ((Complex.continuous_re.tendsto _).comp (hn.tendsto_total hn₁ hn₂)).div_const n

/-- Pole criterion for clean skew scaling at fixed impurity strength.
At the boundary the two propagation integrals approach the same real K.
The longitudinal source residues both tend to C. A quarter turn multiplies
them by −i and i in the antisymmetric Hall coordinate. The bare Hall and
occupied traces are subleading. B is the bare longitudinal residue.
Positivity is required only of the resulting Drude coefficient. -/
theorem tendsto_dilution {X Y : ℝ → ℝ → Moments} {x y : ℝ → Moments}
    {w : ℂ} {K B C : ℝ}
    (hXη : ∀ᶠ n in 𝓝[>] (0 : ℝ), Limits (X n) (𝓝[>] 0) (x n))
    (hYη : ∀ᶠ n in 𝓝[>] (0 : ℝ), Limits (Y n) (𝓝[>] 0) (y n))
    (hx : Limits x (𝓝[>] 0) ⟨w, K, K, B, C, C, 0⟩)
    (hy : Limits y (𝓝[>] 0) ⟨w, K, K, 0, -I * C, I * C, 0⟩)
    (hk : 1 - w * K ≠ 0) (hpos : 0 < B + 2 * (dressed w C K).re) :
    let z := dressed w C K
    (∀ᶠ n in 𝓝[>] (0 : ℝ), 0 < (x n).dc n ∧
      Tendsto (fun η => (Y n η).dc n / (X n η).dc n) (𝓝[>] 0) (𝓝 ((y n).dc n / (x n).dc n))) ∧
      Tendsto (fun n => (y n).dc n / (x n).dc n) (𝓝[>] 0)
        (𝓝 (2 * z.im / (B + 2 * z.re))) := by
  intro z
  have hK : star (K : ℂ) = K := by simp
  have hl : 1 - star w * K ≠ 0 := by
    have h := star_ne_zero.mpr hk
    rwa [star_sub, star_one, star_mul, hK, mul_comm (K : ℂ)] at h
  have hu : dressed (star w) C K = star z := by
    unfold z dressed
    rw [star_div₀, star_mul, star_sub, star_one, star_mul, hK,
      show star (C : ℂ) = C by simp]
    ring
  have hp : dressed w (-I * C) K = -I * z := by unfold z dressed; ring
  have hm : dressed (star w) (I * C) K = I * star z := by rw [← hu]; unfold dressed; ring
  have ex : (total ⟨w, K, K, B, C, C, 0⟩).re = B + 2 * z.re := by
    simp only [total, hu, add_zero]
    change ((B : ℂ) + z + star z).re = _
    simp
    ring
  have ey : (total ⟨w, K, K, 0, -I * C, I * C, 0⟩).re = 2 * z.im := by
    simp only [total, hp, hm]
    simp
    ring
  have hX : Tendsto (fun n => (x n).total.re) (𝓝[>] 0) (𝓝 (B + 2 * z.re)) := by
    rw [← ex]
    exact (Complex.continuous_re.tendsto _).comp (hx.tendsto_total hk hl)
  have hY : Tendsto (fun n => (y n).total.re) (𝓝[>] 0) (𝓝 (2 * z.im)) := by
    rw [← ey]
    exact (Complex.continuous_re.tendsto _).comp (hy.tendsto_total hk hl)
  constructor
  · filter_upwards [hX.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin,
      hx.boundary hk hl hXη, hy.boundary hk hl hYη] with n hn hn' tx ty
    have h : 0 < (x n).dc n := div_pos hn hn'
    exact ⟨h, ty.div tx h.ne'⟩
  · apply (hY.div hX hpos.ne').congr'
    filter_upwards [self_mem_nhdsWithin] with n hn
    exact (div_div_div_cancel_right₀ (show n ≠ 0 from ne_of_gt hn) _ _).symm

end Moments

end
end QuantumTheory.Models.MassiveDirac.Keldysh.OnodaField
