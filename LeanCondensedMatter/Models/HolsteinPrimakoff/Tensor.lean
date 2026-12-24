import LeanCondensedMatter.Models.HolsteinPrimakoff.MultiSite
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option linter.style.header false

/-!
# Tensor product of finite Holstein–Primakoff spins

Here `d = 2s`, and the local basis index counts spin deviations. The identification with the simultaneous
physical sector is complex-linear and uses the algebraic tensor product.
-/

namespace Models.HolsteinPrimakoff

open SecondQuantization SecondQuantization.Bosonic PiTensorProduct Module
open scoped TensorProduct

noncomputable section

variable {Mode : Type*} [Fintype Mode]

local notation "Spin " d => EuclideanSpace ℂ (Fin (d + 1))
local notation "ket " k => EuclideanSpace.single k (1 : ℂ)

private def productBasis (d : ℕ) :
    Basis (Mode → Fin (d + 1)) ℂ (⨂[ℂ] (_ : Mode), Spin d) :=
  Basis.piTensorProduct fun _ => (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis

/-- Identify the tensor product of site spins with the bounded occupation sector. -/
def spinTensorEquiv (d : ℕ) :
    (⨂[ℂ] (_ : Mode), Spin d) ≃ₗ[ℂ] simultaneousSubspace (Mode := Mode) d :=
  letI := Classical.decEq Mode
  ((productBasis d).equiv (EuclideanSpace.basisFun _ ℂ).toBasis (Equiv.refl _)).trans
    (spinStateEquiv d)

/-- A pure tensor of coordinate vectors gives the corresponding occupation basis state. -/
theorem spinTensorEquiv_tprod (d : ℕ) (c : Mode → Fin (d + 1)) :
    (spinTensorEquiv d (⨂ₜ[ℂ] i, ket (c i)) : FockSpace Mode) =
      basisState (configurationEquivOccupation d c).val := by
  classical
  have hb : productBasis d c = ⨂ₜ[ℂ] i, ket (c i) := by
    simp [productBasis, Basis.piTensorProduct_apply, EuclideanSpace.basisFun_apply]
  rw [← hb, spinTensorEquiv, LinearEquiv.trans_apply, Basis.equiv_apply]
  simpa [EuclideanSpace.basisFun_apply] using spinStateEquiv_single d c

variable [DecidableEq Mode]

private theorem occupation_update {d : ℕ} (c : Mode → Fin (d + 1)) (i : Mode)
    (k : Fin (d + 1)) {n : Occupation Mode} (hi : n i = k.val)
    (hne : ∀ j, j ≠ i → n j = (c j).val) :
    n = (configurationEquivOccupation d (Function.update c i k)).val := by
  ext j
  by_cases e : j = i
  · subst j; simpa [configurationEquivOccupation] using hi
  · simpa [configurationEquivOccupation, e] using hne j e

private theorem tensor_shift (d : ℕ) (i : Mode)
    (A : Module.End ℂ (FockSpace Mode)) (w : Fin (d + 1) → ℂ) (f : Fin (d + 1) → Fin (d + 1))
    (h : ∀ c : Mode → Fin (d + 1),
      A (basisState (configurationEquivOccupation d c).val) =
        w (c i) • basisState (configurationEquivOccupation d (Function.update c i (f (c i)))).val) :
    ∃ L : Module.End ℂ (Spin d), ∀ ψ,
      (spinTensorEquiv d (PiTensorProduct.map (Function.update (1 : Mode → Module.End ℂ (Spin d)) i L) ψ) :
        FockSpace Mode) = A (spinTensorEquiv d ψ) := by
  let b := (EuclideanSpace.basisFun (Fin (d + 1)) ℂ).toBasis
  let L := b.constr ℂ (fun k => w k • ket (f k))
  let E := (simultaneousSubspace (Mode := Mode) d).subtype.comp (spinTensorEquiv d).toLinearMap
  refine ⟨L, LinearMap.congr_fun (show E.comp (PiTensorProduct.map
    (Function.update (1 : Mode → Module.End ℂ (Spin d)) i L)) = A.comp E from ?_)⟩
  apply (productBasis d).ext
  intro c
  have hL : L (ket (c i)) = w (c i) • ket (f (c i)) := by
    simpa only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using
      b.constr_basis ℂ (fun k => w k • ket (f k)) (c i)
  have hu : (fun j => Function.update (1 : Mode → Module.End ℂ (Spin d)) i L j (ket (c j))) =
      Function.update (fun j => ket (Function.update c i (f (c i)) j)) i
        (w (c i) • ket (Function.update c i (f (c i)) i)) := by
    funext j
    by_cases e : j = i
    · subst j; simp [hL]
    · simp [Function.update_of_ne e]
  simp only [productBasis, Basis.piTensorProduct_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, LinearMap.comp_apply, map_tprod, hu,
    MultilinearMap.map_update_smul, Function.update_eq_self, map_smul]
  simp [E, spinTensorEquiv_tprod, h]

/-- Every polynomial in the spin generators at site `i` acts on that tensor factor alone.
The other factors carry the identity, including at the ladder endpoints. -/
theorem exists_spinTensor_factor (hbar : ℝ) (d : ℕ) (i : Mode)
    {A : Module.End ℂ (FockSpace Mode)} (hA : A ∈ spinAlgebra hbar d i) :
    ∃ L : Module.End ℂ (Spin d), ∀ ψ,
      (spinTensorEquiv d (PiTensorProduct.map (Function.update (1 : Mode → Module.End ℂ (Spin d)) i L) ψ) :
        FockSpace Mode) = A (spinTensorEquiv d ψ) := by
  induction hA using Algebra.adjoin_induction with
  | mem A h =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · refine tensor_shift d i _ (fun k => (hbar : ℂ) * Real.sqrt k.val *
        Real.sqrt ((d : ℝ) - (k.val - 1 : ℕ))) (fun k => ⟨k.val - 1, by omega⟩) ?_
      intro c
      rw [spinPlus_basisState]
      rw [occupation_update c i ⟨(c i).val - 1, by omega⟩
        (n := removeOccupation i (configurationEquivOccupation d c).val)
        (by simp [configurationEquivOccupation])
        (fun j hj => by rw [removeOccupation_apply_ne hj]; simp [configurationEquivOccupation])]
      simp [configurationEquivOccupation]
    · refine tensor_shift d i _ (fun k => (hbar : ℂ) * Real.sqrt ((k.val : ℝ) + 1) *
        Real.sqrt ((d : ℝ) - k.val)) (fun k => if h : k.val < d then ⟨k.val + 1, by omega⟩ else k) ?_
      intro c
      by_cases h : (c i).val < d
      · rw [spinMinus_basisState, dite_eq_left h]
        rw [occupation_update c i ⟨(c i).val + 1, by omega⟩
          (n := createOccupation i (configurationEquivOccupation d c).val)
          (by simp [configurationEquivOccupation])
          (fun j hj => by rw [createOccupation_apply_ne hj]; simp [configurationEquivOccupation])]
        simp [configurationEquivOccupation]
      · have ht : (c i).val = d := by omega
        rw [spinMinus_basisState_of_top _ _ _ _ (by simpa [configurationEquivOccupation] using ht)]
        simp [ht]
    · refine tensor_shift d i _ (fun k => (hbar : ℂ) * ((d : ℂ) / 2 - k.val)) id ?_
      intro c
      rw [spinZ_basisState]
      simp [configurationEquivOccupation]
  | algebraMap r =>
    refine ⟨r • 1, fun ψ => ?_⟩
    rw [PiTensorProduct.map_update_smul, Function.update_one]
    erw [PiTensorProduct.map_one]
    simp [Algebra.algebraMap_eq_smul_one]
  | add A B _ _ ha hb =>
    obtain ⟨L, hL⟩ := ha
    obtain ⟨K, hK⟩ := hb
    refine ⟨L + K, fun ψ => ?_⟩
    rw [PiTensorProduct.map_update_add, LinearMap.add_apply, map_add, Submodule.coe_add, hL, hK]
    rfl
  | mul A B _ _ ha hb =>
    obtain ⟨L, hL⟩ := ha
    obtain ⟨K, hK⟩ := hb
    refine ⟨L * K, fun ψ => ?_⟩
    have e := Function.update_mul (1 : Mode → Module.End ℂ (Spin d)) 1 i L K
    rw [one_mul] at e
    rw [e]
    erw [PiTensorProduct.map_mul (Function.update (1 : Mode → Module.End ℂ (Spin d)) i L)
      (Function.update (1 : Mode → Module.End ℂ (Spin d)) i K), mul_apply_eq_comp, hL, hK]
    rfl

end
end Models.HolsteinPrimakoff
