import LeanCondensedMatter.QuantumMechanics.AngularMomentum.SpinHalfManyBody
import LeanCondensedMatter.Math.Analysis.Fourier.FiniteCyclic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Eigenspace.Basic

set_option linter.style.header false

/-!
# The finite spin-1/2 ferromagnetic ring

The physical ring has N ≥ 3, uniform nearest-neighbor exchange and no external field.
Each bond is counted once. The convention is `H = -(2J / ℏ²) ∑ Sⱼ · Sⱼ₊₁` and `J > 0`
is ferromagnetic. Source: Stancil-Prabhakar, Section 2.5, equations (2.71)-(2.89).
The full spin Hamiltonian restricts exactly to the one-magnon discrete Laplacian.
-/

namespace Models.Heisenberg

open QuantumTheory.SpinHalf
open scoped BigOperators InnerProductSpace

noncomputable section

variable {N : ℕ} [NeZero N]

/-- The zero-field spin-1/2 ring Hamiltonian in the exchange representation. -/
def hamiltonian (J : ℝ) : EuclideanSpace ℂ (ZMod N → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N → Fin 2) :=
  ∑ i : ZMod N, (J : ℂ) •
    ((1 / 2 : ℂ) • LinearMap.id - (exchange i (i + 1)).toLinearMap)

/-- Energy of the fully polarized state for either sign of J. It is a ground-state
energy for J ≥ 0 by `excitationHamiltonian_isPositive`. -/
def polarizedEnergy (N : ℕ) (J : ℝ) : ℝ := -J * N / 2

/-- The exchange Hamiltonian measured relative to the polarized energy. -/
def excitationHamiltonian (J : ℝ) : EuclideanSpace ℂ (ZMod N → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N → Fin 2) :=
  (J : ℂ) • ∑ i : ZMod N, (LinearMap.id - (exchange i (i + 1)).toLinearMap)

theorem hamiltonian_eq_excitation_add_polarizedEnergy (J : ℝ) :
    hamiltonian (N := N) J = excitationHamiltonian J +
      (polarizedEnergy N J : ℂ) • LinearMap.id := by
  unfold hamiltonian excitationHamiltonian polarizedEnergy
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, ZMod.card]
  push_cast
  module

theorem excitationHamiltonian_isPositive (J : ℝ) (hJ : 0 ≤ J) :
    (excitationHamiltonian (N := N) J).IsPositive := by
  exact (LinearMap.isPositive_sum Finset.univ
    (fun i _ => id_sub_exchange_isPositive i (i + 1))).smul_of_nonneg (by exact_mod_cast hJ)

theorem hamiltonian_isSelfAdjoint (J : ℝ) : IsSelfAdjoint (hamiltonian (N := N) J) := by
  apply (LinearMap.isSymmetric_iff_isSelfAdjoint _).mp
  apply LinearMap.isSymmetric_sum
  intro i _
  exact ((LinearMap.IsSymmetric.id.smul (by simp [map_ofNat])).sub
    (exchange_isSymmetric i (i + 1))).smul (by simp)

theorem hamiltonian_polarized (J : ℝ) :
    hamiltonian (N := N) J polarized = (polarizedEnergy N J : ℂ) • polarized := by
  rw [hamiltonian_eq_excitation_add_polarizedEnergy]
  simp [excitationHamiltonian, exchange_polarized, -Finset.sum_sub_distrib]

/-- The polarized energy eigenspace is precisely the symmetric sector for nonzero
exchange. For positive exchange this is the ground space, for negative exchange
the top eigenspace. See Pratt, arXiv:quant-ph/0411125, Eq. (3) and Appendix;
the physical bond-once interpretation uses N ≥ 3 and Jᵢⱼ = -2J. -/
theorem eigenspace_hamiltonian_polarizedEnergy {J : ℝ} (hJ : J ≠ 0) :
    Module.End.eigenspace (hamiltonian (N := N) J) (polarizedEnergy N J : ℂ) =
      symmetricSubspace (ZMod N) := by
  ext ψ
  rw [Module.End.mem_eigenspace_iff, hamiltonian_eq_excitation_add_polarizedEnergy,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, add_eq_right,
    excitationHamiltonian, LinearMap.smul_apply, smul_eq_zero, Complex.ofReal_eq_zero,
    or_iff_right hJ, LinearMap.sum_apply]
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  constructor
  · intro h
    have hfix (i : ZMod N) : exchange i (i + 1) ψ = ψ := by
      have hz := congrArg (fun v => RCLike.re (inner ℂ v ψ)) h
      simp only [sum_inner, map_sum, inner_zero_left, map_zero] at hz
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => (id_sub_exchange_isPositive j (j + 1)).re_inner_nonneg_left ψ)).mp hz
        i (Finset.mem_univ i)
      change RCLike.re (inner ℂ (ψ - exchange i (i + 1) ψ) ψ) = 0 at hzero
      rw [inner_sub_left, map_sub, inner_self_eq_norm_sq, sub_eq_zero] at hzero
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq (𝕜 := ℂ),
        (exchange i (i + 1)).norm_map, ← hzero]
      ring
    -- Swaps along the open chain already generate every site permutation.
    let M : Submonoid (Equiv.Perm (ZMod N)) :=
      { carrier := {σ | ∀ c, ψ (c ∘ σ) = ψ c}
        one_mem' := fun _ => rfl
        mul_mem' := fun {σ τ} hσ hτ c => (hτ (c ∘ σ)).trans (hσ c) }
    suffices htop : ⊤ ≤ M from fun σ => htop (show σ ∈ ⊤ from trivial)
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n =>
      let S : Submonoid (Equiv.Perm (Fin (n + 1))) := M
      suffices hs : ⊤ ≤ S from hs
      rw [← Equiv.Perm.mclosure_swap_castSucc_succ, Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      change Equiv.swap i.castSucc i.succ ∈ S
      rw [← Fin.coeSucc_eq_succ]
      intro c
      exact congrArg (fun v : EuclideanSpace ℂ (ZMod (n + 1) → Fin 2) => v c) (hfix i.castSucc)
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    apply sub_eq_zero.mpr
    ext c
    exact (h (Equiv.swap i (i + 1)) c).symm

/-- For J > 0 the full ground-state multiplicity is N + 1, not just the
degeneracy visible among zero- and one-flip states. -/
theorem finrank_eigenspace_hamiltonian_polarizedEnergy {J : ℝ} (hJ : J ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (hamiltonian (N := N) J)
      (polarizedEnergy N J : ℂ)) = N + 1 := by
  rw [eigenspace_hamiltonian_polarizedEnergy hJ, finrank_symmetricSubspace, ZMod.card]

variable (hN : 2 < N)

include hN in
omit [NeZero N] in
private theorem site_ne_next (i : ZMod N) : i ≠ i + 1 := by
  simpa only [ne_eq, left_eq_add, ZMod.one_eq_zero_iff] using Nat.ne_of_gt (Nat.lt_trans Nat.one_lt_two hN)

include hN in
/-- Equality with the dimensionful Heisenberg spin-product Hamiltonian. -/
theorem hamiltonian_eq_spinSum (J hbar : ℝ) (hhbar : hbar ≠ 0) :
    hamiltonian (N := N) J =
      (-2 * (J : ℂ) / (hbar : ℂ) ^ 2) •
        ∑ i : ZMod N, spinDot hbar i (i + 1) := by
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [spinDot_eq_exchange hbar i (i + 1) (site_ne_next hN i)]
  have hh : (hbar : ℂ) ≠ 0 := by exact_mod_cast hhbar
  ext ψ c
  simp
  field_simp [hh]
  ring

include hN in
/-- Exact action on a single reversed spin; neighboring sites are understood modulo N. -/
theorem excitationHamiltonian_oneMagnonKet (J : ℝ) (k : ZMod N) :
    excitationHamiltonian J (oneMagnonKet k) =
      (J : ℂ) • ((oneMagnonKet k - oneMagnonKet (k + 1)) +
        (oneMagnonKet k - oneMagnonKet (k - 1))) := by
  have hprev : k - 1 ≠ k := by simpa using site_ne_next hN (k - 1)
  have hterm (i : ZMod N) :
      ((LinearMap.id : EuclideanSpace ℂ (ZMod N → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N → Fin 2)) -
        (exchange i (i + 1)).toLinearMap) (oneMagnonKet k) =
        (if i = k then oneMagnonKet k - oneMagnonKet (k + 1) else 0) +
        (if i = k - 1 then oneMagnonKet k - oneMagnonKet (k - 1) else 0) := by
    change oneMagnonKet k - exchange i (i + 1) (oneMagnonKet k) = _
    rw [exchange_oneMagnonKet]
    by_cases hik : i = k
    · subst i
      simp [hprev.symm]
    · by_cases hip : i = k - 1
      · subst i
        simp [hprev]
      · have hki : k ≠ i + 1 := Ne.symm (mt eq_sub_iff_add_eq.mpr hip)
        simp [Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) hki, hik, hip]
  simp only [excitationHamiltonian, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [hterm]
  simp [Finset.sum_add_distrib]

include hN in
/-- The exact one-magnon restriction of the full spin Hamiltonian. The embedding is
isometric, and this identity proves that its range is invariant. -/
theorem excitationHamiltonian_comp_oneMagnonEmbedding (J : ℝ) :
    (excitationHamiltonian (N := N) J).comp oneMagnonEmbedding.toLinearMap =
      oneMagnonEmbedding.toLinearMap.comp (ZMod.cyclicLaplacian J) := by
  apply (EuclideanSpace.basisFun (ZMod N) ℂ).toBasis.ext
  intro k
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
  have hemb (i : ZMod N) : oneMagnonEmbedding (EuclideanSpace.single i 1) =
      oneMagnonKet i := by
    simp [oneMagnonEmbedding_apply, PiLp.single_apply]
  rw [hemb, excitationHamiltonian_oneMagnonKet hN, ZMod.cyclicLaplacian_single]
  simp only [map_smul, map_add, map_sub, hemb]

end
end Models.Heisenberg
