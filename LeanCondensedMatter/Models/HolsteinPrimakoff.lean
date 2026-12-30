import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Bosonic.Algebra.CCR
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Span.Basic

set_option linter.style.header false

/-!
# Exact local Holstein-Primakoff representation

The natural number `twiceSpin` represents 2s. The physical subspace at a site has
occupation at most 2s. The ordering is S+ = hbar sqrt(2s-N) a and
S- = hbar a† sqrt(2s-N), with Sz = hbar(s-N).
Source: Stancil-Prabhakar, Section 2.7.1, equations (2.146), (2.149), and (2.150).
The ambient domain is algebraic bosonic Fock space. No square-root expansion,
quadratic Hamiltonian, Hilbert-space completion, or finite-dimensional CCR is assumed.
-/

namespace Models.HolsteinPrimakoff

open SecondQuantization
open SecondQuantization.Bosonic

noncomputable section
variable {Mode : Type*}

/-- The physical occupation sector at one site, with occupation at most 2s.
Other modes are spectators. A many-site physical domain imposes each site's cap.
Stancil-Prabhakar, Section 2.7.1. -/
def physicalSubspace (twiceSpin : ℕ) (i : Mode) : Submodule ℂ (FockSpace Mode) :=
  Finsupp.supported ℂ ℂ {n : Occupation Mode | n i ≤ twiceSpin}

/-- Square root of the remaining capacity, extended by zero above the spin cap.
The extension lets us compose operators on the ambient bosonic space. -/
def deviationWeight (twiceSpin n : ℕ) : ℝ :=
  have _hn := le_max_right ((twiceSpin : ℝ) - n) 0
  Real.sqrt (max ((twiceSpin : ℝ) - n) 0)

theorem deviationWeight_of_le {twiceSpin n : ℕ} (hn : n ≤ twiceSpin) :
    deviationWeight twiceSpin n = Real.sqrt ((twiceSpin : ℝ) - n) := by
  have hd : 0 ≤ (twiceSpin : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hn)
  exact congrArg Real.sqrt (max_eq_left hd)

theorem deviationWeight_eq_zero {twiceSpin n : ℕ} (hn : twiceSpin ≤ n) :
    deviationWeight twiceSpin n = 0 := by
  have hd : (twiceSpin : ℝ) - n ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hn)
  simp [deviationWeight, max_eq_right hd]

/-- The square-root occupation factor sqrt(2s-N), diagonal in the occupation basis.
Only its action on the capped physical sector is interpreted as a spin operator. -/
def deviationFactor (twiceSpin : ℕ) (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  Finsupp.diagonalOperator (fun n : Occupation Mode => (deviationWeight twiceSpin (n i) : ℂ))

/-- Exact spin raising: sqrt(2s-N) acts after bosonic annihilation.
Stancil-Prabhakar, Section 2.7.1, equation (2.149). -/
def spinPlus (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  (hbar : ℂ) • (deviationFactor twiceSpin i).comp (annihilate i)

/-- Exact spin lowering: sqrt(2s-N) acts before bosonic creation.
Stancil-Prabhakar, Section 2.7.1, equation (2.150). -/
def spinMinus (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  (hbar : ℂ) • (create i).comp (deviationFactor twiceSpin i)

/-- Longitudinal spin component relative to the polarized reference.
Stancil-Prabhakar, Section 2.7.1, equation (2.146). -/
def spinZ (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) : FockSpace Mode →ₗ[ℂ] FockSpace Mode :=
  (hbar : ℂ) • (((twiceSpin : ℂ) / 2) • LinearMap.id - numberOperator i)

theorem deviationFactor_basisState (twiceSpin : ℕ) (i : Mode) (n : Occupation Mode) :
    deviationFactor twiceSpin i (basisState n) =
      (deviationWeight twiceSpin (n i) : ℂ) • basisState n := by
  exact Finsupp.diagonalOperator_single _ n

theorem spinPlus_basisState (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) (n : Occupation Mode) :
    spinPlus hbar twiceSpin i (basisState n) =
      ((hbar : ℂ) * (Real.sqrt (n i : ℝ) : ℂ) *
        (deviationWeight twiceSpin (removeOccupation i n i) : ℂ)) •
          basisState (removeOccupation i n) := by
  simp only [spinPlus, LinearMap.smul_apply, LinearMap.comp_apply,
    annihilate_basisState_eq, map_smul, deviationFactor_basisState,
    smul_smul]
  congr 1
  ring

theorem spinMinus_basisState (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) (n : Occupation Mode) :
    spinMinus hbar twiceSpin i (basisState n) =
      ((hbar : ℂ) * (Real.sqrt ((n i : ℝ) + 1) : ℂ) *
        (deviationWeight twiceSpin (n i) : ℂ)) • basisState (createOccupation i n) := by
  simp only [spinMinus, LinearMap.smul_apply, LinearMap.comp_apply,
    deviationFactor_basisState, map_smul, create_basisState_eq, smul_smul]
  congr 1
  ring

theorem spinZ_basisState (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) (n : Occupation Mode) :
    spinZ hbar twiceSpin i (basisState n) =
      ((hbar : ℂ) * ((twiceSpin : ℂ) / 2 - n i)) • basisState n := by
  simp only [spinZ, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply,
    numberOperator_basisState]
  rw [← sub_smul, smul_smul]

/-- Spin raising vanishes at the fully polarized endpoint n=0. -/
theorem spinPlus_basisState_of_zero (hbar : ℝ) (twiceSpin : ℕ) (i : Mode)
    (n : Occupation Mode) (hn : n i = 0) : spinPlus hbar twiceSpin i (basisState n) = 0 := by
  simp only [spinPlus, LinearMap.smul_apply, LinearMap.comp_apply,
    annihilate_basisState_of_zero hn, map_zero, smul_zero]

/-- Spin lowering vanishes at the endpoint n=2s, rather than leaving the physical sector. -/
theorem spinMinus_basisState_of_top (hbar : ℝ) (twiceSpin : ℕ) (i : Mode)
    (n : Occupation Mode) (hn : n i = twiceSpin) :
    spinMinus hbar twiceSpin i (basisState n) = 0 := by
  rw [spinMinus_basisState, deviationWeight_eq_zero hn.ge, Complex.ofReal_zero, mul_zero, zero_smul]

private theorem preserves_physicalSubspace (twiceSpin : ℕ) (i : Mode)
    (A : FockSpace Mode →ₗ[ℂ] FockSpace Mode)
    (hA : ∀ n : Occupation Mode, n i ≤ twiceSpin →
      A (basisState n) ∈ physicalSubspace twiceSpin i)
    (ψ : FockSpace Mode) (hψ : ψ ∈ physicalSubspace twiceSpin i) :
    A ψ ∈ physicalSubspace twiceSpin i := by
  have h : physicalSubspace twiceSpin i ≤ (physicalSubspace twiceSpin i).comap A := by
    conv_lhs => rw [physicalSubspace, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    exact hA n hn
  exact h hψ

/-- Local spin raising preserves the occupation cap at every site. -/
theorem spinPlus_mem_physicalSubspace (hbar : ℝ) (twiceSpin : ℕ) (i j : Mode)
    (ψ : FockSpace Mode) (hψ : ψ ∈ physicalSubspace twiceSpin j) :
    spinPlus hbar twiceSpin i ψ ∈ physicalSubspace twiceSpin j := by
  apply preserves_physicalSubspace twiceSpin j _ _ ψ hψ
  intro n hn
  rw [spinPlus_basisState]
  apply Submodule.smul_mem
  apply Finsupp.single_mem_supported
  change removeOccupation i n j ≤ twiceSpin
  rcases eq_or_ne j i with rfl | hji
  · rw [removeOccupation_apply_same]
    exact (loweredOccupation_le _).trans hn
  · rwa [removeOccupation_apply_ne hji]

/-- Local spin lowering preserves every site's cap, vanishing at its own upper endpoint. -/
theorem spinMinus_mem_physicalSubspace (hbar : ℝ) (twiceSpin : ℕ) (i j : Mode)
    (ψ : FockSpace Mode) (hψ : ψ ∈ physicalSubspace twiceSpin j) :
    spinMinus hbar twiceSpin i ψ ∈ physicalSubspace twiceSpin j := by
  apply preserves_physicalSubspace twiceSpin j _ _ ψ hψ
  intro n hn
  by_cases ht : n i = twiceSpin
  · rw [spinMinus_basisState_of_top hbar twiceSpin i n ht]
    exact Submodule.zero_mem _
  rw [spinMinus_basisState]
  apply Submodule.smul_mem
  apply Finsupp.single_mem_supported
  change createOccupation i n j ≤ twiceSpin
  rcases eq_or_ne j i with rfl | hji
  · rw [createOccupation_apply_same]
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hn ht)
  · rwa [createOccupation_apply_ne hji]

/-- The longitudinal spin component preserves the occupation cap at every site. -/
theorem spinZ_mem_physicalSubspace (hbar : ℝ) (twiceSpin : ℕ) (i j : Mode)
    (ψ : FockSpace Mode) (hψ : ψ ∈ physicalSubspace twiceSpin j) :
    spinZ hbar twiceSpin i ψ ∈ physicalSubspace twiceSpin j := by
  apply preserves_physicalSubspace twiceSpin j _ _ ψ hψ
  intro n hn
  rw [spinZ_basisState]
  exact Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℂ 1 hn)

-- Both directions across the edge n ↔ n+1 have the same HP matrix element.
private theorem ladder_weight_sq (hbar : ℝ) (twiceSpin n : ℕ) (hn : n ≤ twiceSpin) :
    ((hbar : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ) *
      (deviationWeight twiceSpin n : ℂ)) ^ 2 =
        (hbar : ℂ) ^ 2 * ((n : ℂ) + 1) * ((twiceSpin : ℂ) - n) := by
  have hd : 0 ≤ (twiceSpin : ℝ) - n := sub_nonneg.mpr (by exact_mod_cast hn)
  rw [deviationWeight_of_le hn, mul_pow, mul_pow, ← Complex.ofReal_pow (Real.sqrt _),
    ← Complex.ofReal_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt hd]
  push_cast
  rfl

/-- The exact local spin ladder commutator [S+, S-] = 2 hbar Sz on the physical sector.
The occupation cap is required; no unrestricted boson-spin equivalence is asserted. -/
theorem comm_spinPlus_spinMinus (hbar : ℝ) (twiceSpin : ℕ) (i : Mode)
    (ψ : FockSpace Mode) (hψ : ψ ∈ physicalSubspace twiceSpin i) :
    ScalarExchange.qCommutator (1 : ℂ) (spinPlus hbar twiceSpin i)
      (spinMinus hbar twiceSpin i) ψ =
        (2 * (hbar : ℂ)) • spinZ hbar twiceSpin i ψ := by
  rw [← LinearMap.smul_apply]
  apply LinearMap.eqOn_span
    (s := (fun n : Occupation Mode => basisState n) '' {n | n i ≤ twiceSpin})
    ?_ (by simpa only [physicalSubspace, Finsupp.supported_eq_span_single,
      basisState] using hψ)
  rintro _ ⟨n, hn, rfl⟩
  simp only [ScalarExchange.qCommutator_apply, spinMinus_basisState, spinPlus_basisState, map_smul,
    createOccupation_apply_same, removeOccupation_createOccupation, Nat.cast_add, Nat.cast_one,
    LinearMap.smul_apply, spinZ_basisState, smul_smul]
  rw [← sq, ladder_weight_sq hbar twiceSpin (n i) hn]
  by_cases hz : n i = 0
  · simp only [hz, Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, mul_zero, zero_mul,
      zero_smul, sub_zero]
    congr 1
    ring
  · have hc := congrArg (fun x : Occupation Mode => x i)
      (createOccupation_removeOccupation_of_pos hz)
    rw [createOccupation_apply_same] at hc
    have hcap : removeOccupation i n i ≤ twiceSpin :=
      (Nat.le_succ _).trans (hc.le.trans hn)
    have hpred : (removeOccupation i n i : ℝ) + 1 = (n i : ℝ) := by exact_mod_cast hc
    rw [createOccupation_removeOccupation_of_pos hz, ← hpred, ← sq,
      ladder_weight_sq hbar twiceSpin _ hcap, ← sub_smul]
    have hc' : (removeOccupation i n i : ℂ) + 1 = (n i : ℂ) := by exact_mod_cast hc
    rw [← hc']
    congr 1
    ring

/-- [Sz, S+] = hbar S+; the ambient algebraic operator identity also holds outside the cap. -/
theorem comm_spinZ_spinPlus (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (spinZ hbar twiceSpin i)
      (spinPlus hbar twiceSpin i) = (hbar : ℂ) • spinPlus hbar twiceSpin i := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  change ScalarExchange.qCommutator (1 : ℂ) (spinZ hbar twiceSpin i)
    (spinPlus hbar twiceSpin i) (basisState n) =
      (hbar : ℂ) • spinPlus hbar twiceSpin i (basisState n)
  by_cases hz : n i = 0
  · simp only [ScalarExchange.qCommutator_apply,
      spinPlus_basisState_of_zero hbar twiceSpin i n hz, map_zero,
      spinZ_basisState, map_smul, smul_zero, sub_zero]
  · simp only [ScalarExchange.qCommutator_apply, spinPlus_basisState,
      spinZ_basisState, map_smul, removeOccupation_apply_same, loweredOccupation_of_ne_zero hz,
      smul_smul]
    have hpred : ((n i - 1 : ℕ) : ℂ) = (n i : ℂ) - 1 :=
      Nat.cast_pred (Nat.pos_of_ne_zero hz)
    rw [hpred, ← sub_smul]
    congr 1
    ring

/-- [Sz, S-] = -hbar S-; the ambient algebraic operator identity also holds outside the cap. -/
theorem comm_spinZ_spinMinus (hbar : ℝ) (twiceSpin : ℕ) (i : Mode) :
    ScalarExchange.qCommutator (1 : ℂ) (spinZ hbar twiceSpin i)
      (spinMinus hbar twiceSpin i) = (-(hbar : ℂ)) • spinMinus hbar twiceSpin i := by
  refine Finsupp.basisSingleOne.ext fun n => ?_
  change ScalarExchange.qCommutator (1 : ℂ) (spinZ hbar twiceSpin i)
    (spinMinus hbar twiceSpin i) (basisState n) =
      (-(hbar : ℂ)) • spinMinus hbar twiceSpin i (basisState n)
  simp only [ScalarExchange.qCommutator_apply, spinMinus_basisState,
    spinZ_basisState, map_smul, createOccupation_apply_same,
    smul_smul, Nat.cast_add, Nat.cast_one]
  rw [← sub_smul]
  congr 1
  ring

end
end Models.HolsteinPrimakoff
