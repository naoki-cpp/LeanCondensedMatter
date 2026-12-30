import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Circular
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Skew
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.TMatrix
import LeanCondensedMatter.Models.RashbaExchange.Keldysh.Vertex
import LeanCondensedMatter.Transport.Core.ConductivityScaling
import LeanCondensedMatter.Transport.Core.ConductivityTensor
import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Transport.Keldysh.Disk
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

set_option linter.style.header false

/-!
# Dilution criterion for the Rashba-exchange model

[Onoda, Sugimoto and Nagaosa, Fig. 4](https://arxiv.org/pdf/cond-mat/0605580#page=4).
Keep the strength, band, charge and cutoff fixed. First take the boundary
value at positive density. Rotation and adjunction fix both current
coordinates of the vertex correction already at finite width. Only the
bare surface and occupied traces require separate estimates in each
coordinate.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse

noncomputable section

open InternalSpace (PauliMatrix pauliZ)
open MeasureTheory

open QuantumTheory.Transport Filter
open QuantumTheory.Transport.Keldysh.LinearField (sigmaI sigmaII)
open Complex (I)
open scoped Topology

private theorem diagonal_amplitude {n u g z : ℂ} (hn : n ≠ 0)
    (h : z = n * u + u * (g * z)) :
    ∃ _ : 1 - u * g ≠ 0, z / n = u / (1 - u * g) := by
  have he : z * (1 - u * g) = n * u := by linear_combination h
  have hd : 1 - u * g ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at he
    have hu := (mul_eq_zero.mp he.symm).resolve_left hn
    simp [hu] at hd
  exact ⟨hd, (div_eq_div_iff hn hd).mpr (he.trans (mul_comm n u))⟩

/-- The two pole factors and their exact dependence on the impurity strength.
The loop itself is evaluated on the self-consistent branch. -/
theorem weight_eq (D : FieldResponse) {E : ℝ} (sol : D.SolvesAt E) (hn : 0 < D.density) :
    let G := D.loop .retarded E (D.loopRegular sol .retarded)
    let u := (D.strength : ℂ)
    ∃ _ : 1 - u * G 0 0 ≠ 0, ∃ _ : 1 - u * G 1 1 ≠ 0,
      D.weight E = (u / (1 - u * G 0 0)) * star (u / (1 - u * G 1 1)) := by
  intro G u
  obtain ⟨h, hs⟩ := (D.equilibrium sol .retarded).2
  let S := D.selfEnergy .retarded E
  let T := scalarImpurityTMatrix u G h
  have he : S = (D.density : ℂ) • T := hs
  have hf : S = (D.density : ℂ) • (u • (1 : PauliMatrix)) + u • (G * S) := by
    calc
      S = (D.density : ℂ) • (u • (1 : PauliMatrix) + u • (G * T)) :=
        he.trans (congrArg (fun M : PauliMatrix => (D.density : ℂ) • M)
          (scalarImpurityTMatrix_fixedPoint u G h))
      _ = _ := by
        rw [he, smul_add, mul_smul_comm, smul_comm (D.density : ℂ) u (G * T)]
  have hs' : S = D.scalar E • (1 : PauliMatrix) + D.axial E • pauliZ := rfl
  have h0 : D.scalar E + D.axial E = D.density * u +
      u * (G 0 0 * (D.scalar E + D.axial E)) := by
    simpa [hs', Matrix.mul_apply, Fin.sum_univ_two, pauliZ] using
      congrArg (fun M : PauliMatrix => M 0 0) hf
  have h1 : D.scalar E - D.axial E = D.density * u +
      u * (G 1 1 * (D.scalar E - D.axial E)) := by
    simpa [hs', Matrix.mul_apply, Fin.sum_univ_two, pauliZ, sub_eq_add_neg] using
      congrArg (fun M : PauliMatrix => M 1 1) hf
  have hne := Complex.ofReal_ne_zero.mpr hn.ne'
  obtain ⟨hd, hplus⟩ := diagonal_amplitude hne h0
  obtain ⟨hd', hminus⟩ := diagonal_amplitude hne h1
  exact ⟨hd, hd', by rw [weight, ite_eq_left hn.ne', hplus, hminus]⟩

/-- Independent moments for both sheet coordinates. Only the trace
integrals carry the sheet normalization and the extra factor of density. -/
structure Moments where
  /-- Upper-lower product of scattering amplitudes. -/
  w : ℂ
  /-- Upper RA integral including density. -/
  k : ℂ
  /-- Upper source contracted with the longitudinal measured RA integral. -/
  upper : ℂ
  /-- Longitudinal and Hall bare surfaces with their RR and AA subtraction. -/
  bare : Fin 2 → ℂ
  /-- Occupied response with both field insertions in each coordinate. -/
  sea : Fin 2 → ℂ

/-- The longitudinal correction is twice the real part of the dressed
upper channel. Its imaginary part gives half the antisymmetric Hall correction. -/
def Moments.total (m : Moments) (r : Fin 2) : ℂ :=
  let z := dressed m.w m.upper m.k
  let t := if r = 0 then z else -I * z
  m.bare r + t + star t + m.sea r

variable (D : FieldResponse)

/-- Density times the longitudinal (r = 0) or antisymmetric Hall (r = 1)
projection in units of q²/h. The normalization can be fixed along a family. -/
def sheet {q : ℝ} (hq : q ≠ 0) (r : Fin 2) : (Fin 2 → Fin 2 → ℂ) →ₗ[ℂ] ℂ where
  toFun f :=
    let p := (⟨f⟩ : ConductivityTensor (Fin 2)).dimensionlessPair q D.hbar hq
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

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- Upper-channel source and propagation coefficients read directly from
the two disk integrals. The cutoff can vary here without changing the
self-energy functions. -/
def upperSource (μ : ℝ) (hf : DiskIntegrable D.cutoff (D.surface 0 μ 0)) : ℂ :=
  ((toOp).symm (D.moment (D.surface 0 μ 0) hf)) 0 1

/-- Upper propagation coefficient of the density-scaled RA pair. -/
def upperPair (μ : ℝ) (hf : DiskIntegrable D.cutoff (D.pair μ raising)) : ℂ :=
  ((toOp).symm (D.moment (D.pair μ raising) hf)) 0 1

/-- Scaled measured upper trace before multiplication by the source. -/
def upperTrace {e : ℝ} (he : e ≠ 0) (μ : ℝ)
    (hf : DiskIntegrable D.cutoff (D.measured 0 (D.pair μ raising))) : ℂ :=
  D.sheet he 0 (fun _ _ => D.responseIntegral 0 (D.pair μ raising) hf)

theorem CircularMoments.upperPair_eq {X : FieldResponse} {j : Fin 2} {μ : ℝ} {b c k l : ℂ}
    (h : X.CircularMoments j μ b c k l) : X.upperPair μ h.raising_integrable = k := by
  rw [upperPair, h.upper]
  simp [raising]

/-- Integrability of precisely the profiles used by the reduced tensor. -/
structure MomentIntegrable (D : FieldResponse) (a μ : ℝ) : Prop where
  source : DiskIntegrable D.cutoff (D.surface 0 μ 0)
  pair : DiskIntegrable D.cutoff (D.pair μ raising)
  trace : DiskIntegrable D.cutoff (D.measured 0 (D.pair μ raising))
  bare : ∀ i j, DiskIntegrable D.cutoff (D.measured i (D.surface j μ 0))
  sea : D.response.SeaIntegrable a μ D.cutoff

/-- Project the independent trace integrals before ladder resummation.
The lower channel and the transverse current vertex are reconstructed by symmetry. -/
def moments {q : ℝ} (hq : q ≠ 0) (a μ : ℝ) (hm : D.MomentIntegrable a μ) : Moments where
  w := D.weight μ
  k := D.upperPair μ hm.pair
  upper := D.upperSource μ hm.source * D.upperTrace hq μ hm.trace
  bare r := D.sheet hq r (fun i j => D.responseIntegral i (D.surface j μ 0) (hm.bare i j))
  sea r := D.sheet hq r (fun i j => sigmaII D.response i j a μ D.hbar D.cutoff (hm.sea i j))

private theorem upper_contraction {q : ℝ} (hq : q ≠ 0) (a μ : ℝ)
    (hm : D.MomentIntegrable a μ) (hi : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising)))
    (b : Fin 2 → ℂ) {c k l : ℂ} (h : D.CircularMoments 0 μ (b 0) c k l) :
    D.sheet hq 0 (fun i j => b j * D.responseIntegral i (D.pair μ raising) (hi i)) =
      (D.moments hq a μ hm).upper := by
  have hb : D.upperSource μ hm.source = b 0 := by
    rw [upperSource, h.source]
    simp [raising, lowering]
  let L := dimensionlessSheetConductivity q D.hbar hq
  let J := D.responseIntegral 0 (D.pair μ raising) (hi 0)
  change (D.density : ℂ) * L (b 0 * J) = D.upperSource μ hm.source * ((D.density : ℂ) * L J)
  rw [hb, mul_left_comm (b 0)]
  exact congrArg (fun z : ℂ => (D.density : ℂ) * z) (map_smul L (b 0) J)

/-- At finite width the upper Hall contraction is −i times its longitudinal
counterpart. The lower contraction is its complex conjugate in each coordinate.
Both signs use the antisymmetric projection, including its factor of one half. -/
theorem sheet_channels (μ : ℝ) (sol : D.SolvesAt μ) {q : ℝ} (hq : q ≠ 0)
    (b c : Fin 2 → ℂ) (k l : ℂ)
    (h : ∀ j, D.CircularMoments j μ (b j) (c j) k l)
    (hi : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising))) :
    let F := fun i j => b j * D.responseIntegral i (D.pair μ raising) (hi i)
    let G := fun i j => c j * D.responseIntegral i (D.pair μ lowering) (D.measured_lower_integrable μ sol i (hi i))
    D.sheet hq 1 F = -I * D.sheet hq 0 F ∧ ∀ r, D.sheet hq r G = star (D.sheet hq r F) := by
  intro F G
  have hq₂ : q ^ 2 ≠ 0 := pow_ne_zero _ hq
  have h₂ : (2 : ℂ) ≠ 0 := two_ne_zero
  let L := dimensionlessSheetConductivity q D.hbar hq
  constructor
  · have hh : (F 0 1 - F 1 0) / 2 = -I * F 0 0 := by
      apply (div_eq_iff h₂).mpr
      dsimp only [F]
      rw [D.source_quarter μ h, D.responseIntegral_quarter μ hi]
      ring
    change (D.density : ℂ) * L ((F 0 1 - F 1 0) / 2) = -I * ((D.density : ℂ) * L (F 0 0))
    rw [hh, mul_left_comm (-I) (D.density : ℂ) (L (F 0 0))]
    exact congrArg (fun z : ℂ => (D.density : ℂ) * z) (map_smul L (-I) (F 0 0))
  · have he : G = fun i j => star (F i j) := by
      funext i j
      dsimp only [F, G]
      rw [((h j).adjoint sol).1, D.responseIntegral_adjoint μ sol i (hi i), star_mul, neg_mul_neg, mul_comm]
    intro r
    rw [he]
    fin_cases r <;>
      simp [sheet, ConductivityTensor.dimensionlessPair, ConductivityTensor.longitudinal,
        ConductivityTensor.hallComponent, dimensionlessSheetConductivity]

private theorem dressed_scale {w k : ℂ} (b : ℂ) (hk : 1 - w * k ≠ 0) :
    dressed w b k = dressed w 1 k * b := by
  apply mul_right_cancel₀ hk
  rw [dressed_mul b hk, mul_right_comm, dressed_mul 1 hk, mul_one]

/-- Substituting the circular solution into the actual Keldysh tensor.
Only the surface vertex at μ is fixed. The sea is unchanged. -/
theorem sheet_eq_total (r : Fin 2) (a μ : ℝ) (sol : D.SolvesAt μ) {q : ℝ} (hq : q ≠ 0)
    (b c : Fin 2 → ℂ) (k l : ℂ)
    (h : ∀ j, D.CircularMoments j μ (b j) (c j) k l)
    (hk : 1 - D.weight μ * k ≠ 0)
    (hu : ∀ j, D.surfaceSelfEnergy j μ = vertex (D.weight μ) (b j) (c j) k l)
    (hm : D.MomentIntegrable a μ) (hI : D.response.SurfaceIntegrable μ D.cutoff)
    (hg : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising))) :
    D.sheet hq r (fun i j => sigmaI D.response i j μ D.hbar D.cutoff (hI i j) +
      sigmaII D.response i j a μ D.hbar D.cutoff (hm.sea i j)) = (D.moments hq a μ hm).total r := by
  let w := D.weight μ
  have hd : star (1 - w * k) = 1 - star w * l := by
    rw [star_sub, star_one, star_mul, mul_comm (star k), ← ((h 0).adjoint sol).2]
  have hl : 1 - star w * l ≠ 0 := by
    rw [← hd]
    exact star_ne_zero.mpr hk
  have he : (fun i j => sigmaI D.response i j μ D.hbar D.cutoff (hI i j) +
      sigmaII D.response i j a μ D.hbar D.cutoff (hm.sea i j)) =
      (fun i j => D.responseIntegral i (D.surface j μ 0) (hm.bare i j)) +
      dressed w 1 k • (fun i j => b j * D.responseIntegral i (D.pair μ raising) (hg i)) +
      dressed (star w) 1 l • (fun i j => c j * D.responseIntegral i (D.pair μ lowering) (D.measured_lower_integrable μ sol i (hg i))) +
      (fun i j => sigmaII D.response i j a μ D.hbar D.cutoff (hm.sea i j)) := by
    funext i j
    have heq : sigmaI D.response i j μ D.hbar D.cutoff (hI i j) =
        D.responseIntegral i (D.surface j μ (vertex w (b j) (c j) k l))
          (D.measured_surface_integrable i (hm.bare i j) (hg i)
            (D.measured_lower_integrable μ sol i (hg i)) _ _) := by
      unfold sigmaI responseIntegral QuantumTheory.Transport.Keldysh.diskConductivity
      apply congrArg (_ * ·)
      apply diskIntegral_congr
      exact congrArg (fun U => D.measured i (D.surface j μ U)) (hu j)
    rw [heq]
    delta vertex
    rw [D.responseIntegral_surface i (hm.bare i j) (hg i)
      (D.measured_lower_integrable μ sol i (hg i))]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [dressed_scale (b j) hk, dressed_scale (c j) hl,
      mul_assoc (dressed w 1 k) (b j), mul_assoc (dressed (star w) 1 l) (c j)]
  let F := fun i j => b j * D.responseIntegral i (D.pair μ raising) (hg i)
  let G := fun i j => c j * D.responseIntegral i (D.pair μ lowering) (D.measured_lower_integrable μ sol i (hg i))
  obtain ⟨hF, hG⟩ := D.sheet_channels μ sol hq b c k l h hg
  have hs : star (dressed w 1 k) = dressed (star w) 1 l := by
    apply mul_right_cancel₀ hl
    rw [dressed_mul 1 hl, ← hd, mul_comm, ← star_mul, dressed_mul 1 hk, mul_one, mul_one]
  have hu' : dressed w 1 k * D.sheet hq r F =
      if r = 0 then dressed w (D.sheet hq 0 F) k else -I * dressed w (D.sheet hq 0 F) k := by
    rw [dressed_scale (D.sheet hq 0 F) hk]
    fin_cases r
    · rfl
    · change dressed w 1 k * D.sheet hq 1 F = -I * (dressed w 1 k * D.sheet hq 0 F)
      rw [show D.sheet hq 1 F = -I * D.sheet hq 0 F from hF, mul_left_comm]
  have hv : dressed (star w) 1 l * D.sheet hq r G = star (dressed w 1 k * D.sheet hq r F) := by
    rw [star_mul, hs, mul_comm, show D.sheet hq r G = star (D.sheet hq r F) from hG r]
  rw [he, map_add, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hv, hu',
    D.upper_contraction hq a μ hm hg b (h 0), ← (h 0).upperPair_eq]
  rfl

/-- A supplied physical field on the occupied interval. Both local
field equations are required and the in-plane solution is measured with
integrable surface kernels. -/
structure IsMetallicResponse (D : FieldResponse) (a μ : ℝ) : Prop where
  equilibrium : ∀ E ∈ Set.uIcc a μ, D.SolvesAt E
  response : ∀ E, ∀ hE : E ∈ Set.uIcc a μ, ∀ j, D.IsResponseAt (equilibrium E hE) j
  plane : ∀ j, ∃ x y : ℂ, D.surfaceSelfEnergy j μ = x • raising + y • lowering
  surface : ∀ j, DiskIntegrable D.cutoff (D.surface j μ 0)
  pair : DiskIntegrable D.cutoff (D.pair μ raising)
  measured : ∀ i j, DiskIntegrable D.cutoff (D.measured i (D.surface j μ 0))
  upper : ∀ i, DiskIntegrable D.cutoff (D.measured i (D.pair μ raising))

/-- Integrability of the solved surface follows from the in-plane ansatz. -/
theorem IsMetallicResponse.surfaceIntegrable {D : FieldResponse} {a μ : ℝ}
    (h : IsMetallicResponse D a μ) : D.response.SurfaceIntegrable μ D.cutoff := by
  intro i j
  change DiskIntegrable D.cutoff (D.measured i (D.surface j μ (D.surfaceSelfEnergy j μ)))
  obtain ⟨x, y, he⟩ := h.plane j
  rw [he]
  exact D.measured_surface_integrable i (h.measured i j) (h.upper i)
    (D.measured_lower_integrable μ (h.equilibrium μ Set.right_mem_uIcc) i (h.upper i)) x y

/-- The reduced tensor uses the same occupied trace as the physical response. -/
theorem IsMetallicResponse.momentIntegrable {D : FieldResponse} {a μ : ℝ}
    (h : IsMetallicResponse D a μ) (hsea : D.response.SeaIntegrable a μ D.cutoff) :
    D.MomentIntegrable a μ :=
  ⟨h.surface 0, h.pair, h.upper 0, h.measured, hsea⟩

/-- The projection agrees with the physical tensor for an in-plane
solution of the two field equations. -/
theorem IsMetallicResponse.moments_eq_sheet {D : FieldResponse} {a μ : ℝ}
    (h : IsMetallicResponse D a μ) (hn : 0 < D.density) {q : ℝ} (hq : q ≠ 0)
    (hsea : D.response.SeaIntegrable a μ D.cutoff)
    (hk : 1 - D.weight μ * D.upperPair μ h.pair ≠ 0) (r : Fin 2) :
    (D.moments hq a μ (h.momentIntegrable hsea)).total r =
      D.sheet hq r (fun i j => D.response.sigmaI i j μ D.hbar D.cutoff (h.surfaceIntegrable i j) +
        D.response.sigmaII i j a μ D.hbar D.cutoff (hsea i j)) := by
  have sol := h.equilibrium μ Set.right_mem_uIcc
  obtain ⟨b, k, hm⟩ := D.exists_circularMoments μ sol h.surface h.pair
  rw [(hm 0).upperPair_eq] at hk
  have hl : 1 - star (D.weight μ) * star k ≠ 0 := by
    rw [← show star (1 - D.weight μ * k) = 1 - star (D.weight μ) * star k by simp [mul_comm]]
    exact star_ne_zero.mpr hk
  have hv := fun j => (hm j).surfaceSelfEnergy_eq
    (h.response μ Set.right_mem_uIcc j) hn hk hl (h.plane j)
  exact (D.sheet_eq_total r a μ sol hq _ _ _ _ hm hk hv (h.momentIntegrable hsea) h.surfaceIntegrable h.upper).symm

namespace Moments

/-- The two coordinates share all three ladder limits. Each bare and
occupied trace retains its own limit. -/
structure Limits {α : Type*} (m : α → Moments) (F : Filter α) (p : Moments) : Prop where
  weight : Tendsto (fun x => (m x).w) F (𝓝 p.w)
  pair : Tendsto (fun x => (m x).k) F (𝓝 p.k)
  trace : Tendsto (fun x => (m x).upper) F (𝓝 p.upper)
  source : ∀ r, Tendsto (fun x => (m x).bare r) F (𝓝 (p.bare r))
  occupied : ∀ r, Tendsto (fun x => (m x).sea r) F (𝓝 (p.sea r))

/-- Continuity of the common ladder denominator at either limit. -/
theorem Limits.denominator {α : Type*} {m : α → Moments} {F : Filter α} {p : Moments}
    (h : Limits m F p) :
    Tendsto (fun x => 1 - (m x).w * (m x).k) F (𝓝 (1 - p.w * p.k)) :=
  tendsto_const_nhds.sub (h.weight.mul h.pair)

/-- One regular complex denominator controls the two sheet coordinates. -/
theorem Limits.tendsto_total {α : Type*} {m : α → Moments} {F : Filter α} {p : Moments}
    (h : Limits m F p) (hk : 1 - p.w * p.k ≠ 0) (r : Fin 2) :
    Tendsto (fun x => (m x).total r) F (𝓝 (p.total r)) := by
  have hz : Tendsto (fun x => dressed (m x).w (m x).upper (m x).k) F
      (𝓝 (dressed p.w p.upper p.k)) := by
    rw [dressed_of_ne_zero _ hk]
    refine ((h.weight.mul h.trace).div h.denominator hk).congr' ?_
    filter_upwards [h.denominator.eventually_ne hk] with x hx
    exact (dressed_of_ne_zero (m x).upper hx).symm
  by_cases hr : r = 0
  · simp only [total, hr, ite_true]
    exact (((h.source 0).add hz).add hz.star).add (h.occupied 0)
  · simp only [total, hr, ite_false]
    have ht := hz.const_mul (-I)
    exact (((h.source r).add ht).add ht.star).add (h.occupied r)

/-- At fixed strength take η to zero at positive density before taking n
to zero. Only the upper propagation and longitudinal vertex residue need
real dilute limits K and C. The scaled bare Hall response and both occupied
traces vanish. Positivity of the Drude coefficient ensures both quotients
are taken on tails where the real longitudinal response is positive. -/
theorem tendsto_dilution {M : ℝ → ℝ → Moments} {p : ℝ → Moments}
    {w : ℂ} {K B C : ℝ}
    (hη : ∀ᶠ n in 𝓝[>] (0 : ℝ), Limits (M n) (𝓝[>] 0) (p n))
    (hp : Limits p (𝓝[>] 0) ⟨w, K, C, ![B, 0], 0⟩)
    (hk : 1 - w * K ≠ 0) (hpos : 0 < B + 2 * (dressed w C K).re) :
    let z := dressed w C K
    let s := fun r => (fun n => ((p n).total r).re) / (id : ℝ → ℝ)
    let t := fun n r η => ((M n η).total r).re
    (∀ᶠ n in 𝓝[>] (0 : ℝ), 0 < s 0 n ∧ (∀ᶠ η in 𝓝[>] 0,
        0 < t n 0 η ∧ 1 - (M n η).w * (M n η).k ≠ 0) ∧
      Tendsto (t n 1 / t n 0) (𝓝[>] 0) (𝓝 ((s 1 / s 0) n))) ∧
      Tendsto (s 1 / s 0) (𝓝[>] 0) (𝓝 (2 * z.im / (B + 2 * z.re))) := by
  intro z s t
  let q : Moments := ⟨w, K, C, ![B, 0], 0⟩
  have ex : (q.total 0).re = B + 2 * z.re := by
    simp [q, total, z]
    ring
  have ey : (q.total 1).re = 2 * z.im := by
    simp [q, total, z]
    ring
  let u := fun r n => ((p n).total r).re
  have hx : Tendsto (u 0) (𝓝[>] (0 : ℝ)) (𝓝 (B + 2 * z.re)) := by
    rw [← ex]
    exact (Complex.continuous_re.tendsto _).comp (hp.tendsto_total hk 0)
  have hy : Tendsto (u 1) (𝓝[>] (0 : ℝ)) (𝓝 (2 * z.im)) := by
    rw [← ey]
    exact (Complex.continuous_re.tendsto _).comp (hp.tendsto_total hk 1)
  have he : u 1 / u 0 =ᶠ[𝓝[>] (0 : ℝ)] s 1 / s 0 := by
    filter_upwards [hx.eventually (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with n h hn
    have hn' : n ≠ 0 := ne_of_gt hn
    have hx' : u 0 n ≠ 0 := ne_of_gt h
    have hs : u 0 n / n ≠ 0 := div_ne_zero hx' hn'
    exact (div_div_div_cancel_right₀ hn' (u 1 n) (u 0 n)).symm
  constructor
  · filter_upwards [hη, hp.denominator.eventually_ne hk, hx.eventually (Ioi_mem_nhds hpos),
      self_mem_nhdsWithin, he] with n hn hreg hxn hn' hen
    have hxη : Tendsto (t n 0) (𝓝[>] (0 : ℝ)) (𝓝 (u 0 n)) :=
      (Complex.continuous_re.tendsto _).comp (hn.tendsto_total hreg 0)
    have hyη : Tendsto (t n 1) (𝓝[>] (0 : ℝ)) (𝓝 (u 1 n)) :=
      (Complex.continuous_re.tendsto _).comp (hn.tendsto_total hreg 1)
    have h : 0 < u 0 n := hxn
    refine ⟨div_pos h hn', (hxη.eventually (Ioi_mem_nhds h)).and (hn.denominator.eventually_ne hreg), ?_⟩
    rw [← hen]
    exact hyη.div hxη h.ne'
  · have hr : Tendsto (u 1 / u 0) (𝓝[>] (0 : ℝ)) (𝓝 (2 * z.im / (B + 2 * z.re))) :=
      hy.div hx hpos.ne'
    exact hr.congr' he

end Moments

end
end QuantumTheory.Models.RashbaExchange.Keldysh.FieldResponse
