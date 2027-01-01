import LeanCondensedMatter.Math.Analysis.DiskGrid
import Mathlib.Data.ZMod.ValMinAbs

set_option linter.style.header false

/-!
# Centered Fourier modes on a disk

For a square torus with `N` sites per side, the centered representatives of the retained
modes enumerate the disk grid of spacing `1/n` exactly once when `2 * R * n < N`.
This strict bound excludes the Nyquist tie for even `N`.
-/

noncomputable section

namespace DiskGrid

open Set
open scoped Pointwise

/-- Centered Cartesian coordinates of a torus momentum label, in units of the
mesh spacing `1/n`. At the Nyquist tie the positive representative is used. -/
def centeredMomentum (n : ℕ) (_hn : 0 < n) {N : ℕ} (k : ZMod N × ZMod N) : Fin 2 → ℝ :=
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

private theorem centered_mem_grid {N : ℕ} (n : ℕ) (hn : 0 < n) (R : ℝ) (k : ZMod N × ZMod N)
    (hk : centeredMomentum n hn k ∈ momentumDisk R) : centeredMomentum n hn k ∈ cutoffMomentumGrid R n := by
  rw [cutoffMomentumGrid_eq R hn.ne']
  refine ⟨hk, ?_⟩
  have h : ![(k.1.valMinAbs : ℝ), (k.2.valMinAbs : ℝ)] ∈
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 2))) := by
    apply (mem_integer_span _).mpr
    intro j
    fin_cases j
    · exact ⟨k.1.valMinAbs, rfl⟩
    · exact ⟨k.2.valMinAbs, rfl⟩
  refine ⟨_, h, funext fun j => ?_⟩
  fin_cases j <;> exact (div_eq_inv_mul _ _).symm

private theorem centered_injective {N : ℕ} {n : ℕ} (hn : 0 < n) :
    Function.Injective (centeredMomentum n hn : ZMod N × ZMod N → Fin 2 → ℝ) := by
  have hcoord : Function.Injective (fun k : ZMod N => (k.valMinAbs : ℝ) / n) := by
    intro k l h
    apply ZMod.injective_valMinAbs
    exact_mod_cast (div_left_inj₀ (Nat.cast_ne_zero.mpr hn.ne')).mp h
  intro k l h
  exact Prod.ext (hcoord (congrFun h 0)) (hcoord (congrFun h 1))

private theorem exists_centered_of_mem_grid {N n : ℕ} [NeZero N] (hn : 0 < n) {R : ℝ}
    (hNyquist : 2 * R * (n : ℝ) < (N : ℝ)) {p : Fin 2 → ℝ}
    (hp : p ∈ cutoffMomentumGrid R n) : ∃ k : ZMod N × ZMod N, centeredMomentum n hn k = p := by
  rw [cutoffMomentumGrid_eq R hn.ne'] at hp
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
    {k : ZMod N × ZMod N // centeredMomentum n hn k ∈ momentumDisk R} ≃ cutoffMomentumGrid R n := by
  let g (k : {k : ZMod N × ZMod N // centeredMomentum n hn k ∈ momentumDisk R}) :
      cutoffMomentumGrid R n :=
    ⟨centeredMomentum n hn k.val, centered_mem_grid n hn R k.val k.property⟩
  refine Equiv.ofBijective g ⟨?_, ?_⟩
  · intro k l e
    apply Subtype.ext
    exact centered_injective hn (congrArg Subtype.val e)
  · intro p
    obtain ⟨k, hk⟩ := exists_centered_of_mem_grid (N := N) hn hNyquist p.property
    exact ⟨⟨k, hk.symm ▸ p.property.1⟩, Subtype.ext hk⟩

end DiskGrid
