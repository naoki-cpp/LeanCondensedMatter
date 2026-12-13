import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Diagonal
import LeanCondensedMatter.SecondQuantization.Bosonic.CompletedSpace.Ladder

set_option linter.style.header false

/-!
# Product domains for completed bosonic ladder operators

For one bosonic mode `i`, both mixed ladder products are naturally defined on the maximal
single-mode number-operator domain. This file proves the required domain inclusions and packages

`aᵢ† aᵢ` and `aᵢ aᵢ†`

as honest linear maps with source `Dom(Nᵢ)`. Their coordinate actions recover `Nᵢ` and
`Nᵢ + 1`, respectively, so the equal-mode completed CCR is an identity of linear maps on this
explicit common domain.
-/

namespace SecondQuantization
namespace Bosonic

open scoped ENNReal

noncomputable section

variable {Mode : Type*}

private theorem norm_sqrt_natCast_add_one_le_norm_natCast_add_one (k : ℕ) :
    ‖(Real.sqrt ((k : ℝ) + 1) : ℂ)‖ ≤ ‖(k : ℂ) + 1‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hcast : (k : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) := by
    norm_num
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact Real.sqrt_le_self_iff.mpr (.inr (le_add_of_nonneg_left (Nat.cast_nonneg k)))

/-- A pointwise majorization of diagonal weights transfers the number-operator domain into
any weighted diagonal domain. Both bosonic ladder domains are special cases. -/
private theorem completedNumberOperatorDomain_le_weightDomain
    (i : Mode) (w : Occupation Mode → ℂ)
    (hw : ∀ n, ‖w n‖ ≤ ‖(n i : ℂ) + 1‖) :
    completedNumberOperatorDomain i ≤ Common.completedDiagonalDomain w := by
  intro ψ hψ
  rw [Common.mem_completedDiagonalDomain_iff]
  have hshift :=
    Common.mem_completedDiagonalDomain_add_const
      (fun n : Occupation Mode => (n i : ℂ)) 1 hψ
  rw [Common.mem_completedDiagonalDomain_iff] at hshift
  exact hshift.mono' fun n => by
    simp only [norm_mul]
    exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)

/-- The number-operator domain lies in the annihilation domain. -/
theorem completedNumberOperatorDomain_le_completedAnnihilateDomain (i : Mode) :
    completedNumberOperatorDomain i ≤ completedAnnihilateDomain i := by
  exact completedNumberOperatorDomain_le_weightDomain i
    (fun n : Occupation Mode => (Real.sqrt (n i : ℝ) : ℂ))
    (fun n => by
      refine le_trans ?_ (norm_sqrt_natCast_add_one_le_norm_natCast_add_one (n i))
      simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right zero_le_one))

/-- The number-operator domain lies in the creation domain. -/
theorem completedNumberOperatorDomain_le_completedCreateDomain (i : Mode) :
    completedNumberOperatorDomain i ≤ completedCreateDomain i := by
  exact completedNumberOperatorDomain_le_weightDomain i
    (fun n : Occupation Mode => (Real.sqrt (n i + 1 : ℝ) : ℂ))
    (fun n => norm_sqrt_natCast_add_one_le_norm_natCast_add_one (n i))

/-- On `Dom(Nᵢ)`, annihilation lands in the creation domain. -/
theorem completedAnnihilate_mem_completedCreateDomain_of_mem_completedNumberOperatorDomain
    (i : Mode) (ψ : completedNumberOperatorDomain i) :
    completedAnnihilate i
        ⟨(ψ : CompletedFockSpace Mode),
          completedNumberOperatorDomain_le_completedAnnihilateDomain i ψ.2⟩ ∈
      completedCreateDomain i := by
  rw [Common.mem_completedDiagonalDomain_iff]
  have hmem :=
    lp.memℓp
      (Common.completedCoordinatePullback
        (createOccupation i) (createOccupation_injective i)
        (completedNumberOperator i ψ))
  convert hmem using 1
  funext n
  rw [completedAnnihilate_apply, Common.completedCoordinatePullback_apply]
  change
    (Real.sqrt (n i + 1 : ℝ) : ℂ) *
        ((Real.sqrt (n i + 1 : ℝ) : ℂ) *
          (ψ : CompletedFockSpace Mode) (createOccupation i n)) =
      ((createOccupation i n i : ℂ) *
        (ψ : CompletedFockSpace Mode) (createOccupation i n))
  rw [← mul_assoc]
  have hsqrt := sqrt_natCast_mul_self (n i + 1)
  rw [show (Real.sqrt (n i + 1 : ℝ) : ℂ) *
      (Real.sqrt (n i + 1 : ℝ) : ℂ) = (n i + 1 : ℂ) by
        simpa [Nat.cast_add, Nat.cast_one] using hsqrt]
  rw [createOccupation_apply_same]
  norm_num

/-- On `Dom(Nᵢ)`, creation lands in the annihilation domain. -/
theorem completedCreate_mem_completedAnnihilateDomain_of_mem_completedNumberOperatorDomain
    (i : Mode) (ψ : completedNumberOperatorDomain i) :
    completedCreate i
        ⟨(ψ : CompletedFockSpace Mode),
          completedNumberOperatorDomain_le_completedCreateDomain i ψ.2⟩ ∈
      completedAnnihilateDomain i := by
  rw [Common.mem_completedDiagonalDomain_iff]
  have hshift :=
    Common.mem_completedDiagonalDomain_add_const
      (fun n : Occupation Mode => (n i : ℂ)) 1 ψ.2
  have hmem :=
    lp.memℓp
      (Common.completedCoordinateEmbedding
        (createOccupation i) (createOccupation_injective i)
        (Common.completedDiagonalOperator
          (fun n : Occupation Mode => (n i : ℂ) + 1)
          ⟨(ψ : CompletedFockSpace Mode), hshift⟩))
  convert hmem using 1
  funext n
  rw [Common.completedCoordinateEmbedding_apply]
  by_cases hni : n i = 0
  · rw [hni]
    simp only [Nat.cast_zero, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]
    rw [Function.extend_apply']
    · rfl
    · exact not_mem_range_createOccupation_of_zero hni
  · have hrepr := createOccupation_removeOccupation_of_pos hni
    have hcoord : (removeOccupation i n) i + 1 = n i := by
      rw [removeOccupation_apply_same]; omega
    conv_rhs => rw [← hrepr]
    rw [(createOccupation_injective i).extend_apply,
      completedCreate_apply, ite_eq_right hni,
      Common.completedDiagonalOperator_apply]
    change
      (Real.sqrt (n i : ℝ) : ℂ) *
          ((Real.sqrt (n i : ℝ) : ℂ) *
            (ψ : CompletedFockSpace Mode) (removeOccupation i n)) =
        (((removeOccupation i n) i : ℂ) + 1) *
          (ψ : CompletedFockSpace Mode) (removeOccupation i n)
    rw [← mul_assoc, sqrt_natCast_mul_self]
    exact congrArg
      (fun z : ℂ => z * (ψ : CompletedFockSpace Mode) (removeOccupation i n))
      (by exact_mod_cast hcoord.symm)

private theorem create_annihilate_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (hψ : ψ ∈ completedAnnihilateDomain i)
    (hout : completedAnnihilate i ⟨ψ, hψ⟩ ∈ completedCreateDomain i) (n : Occupation Mode) :
    completedCreate i ⟨completedAnnihilate i ⟨ψ, hψ⟩, hout⟩ n = (n i : ℂ) * ψ n := by
  rw [completedCreate_apply]
  by_cases hni : n i = 0
  · rw [ite_eq_left hni, hni]
    simp
  · rw [ite_eq_right hni, completedAnnihilate_apply]
    have hcoord : (removeOccupation i n) i + 1 = n i := by
      rw [removeOccupation_apply_same]; omega
    have hreal : ((removeOccupation i n) i : ℝ) + 1 = (n i : ℝ) := by
      exact_mod_cast hcoord
    rw [hreal, ← mul_assoc, sqrt_natCast_mul_self, createOccupation_removeOccupation_of_pos hni]

private theorem annihilate_create_apply (i : Mode) (ψ : CompletedFockSpace Mode)
    (hψ : ψ ∈ completedCreateDomain i)
    (hout : completedCreate i ⟨ψ, hψ⟩ ∈ completedAnnihilateDomain i) (n : Occupation Mode) :
    completedAnnihilate i ⟨completedCreate i ⟨ψ, hψ⟩, hout⟩ n = ((n i : ℂ) + 1) * ψ n := by
  rw [completedAnnihilate_apply, completedCreate_apply]
  have hpos : createOccupation i n i ≠ 0 := by
    rw [createOccupation_apply_same]
    omega
  rw [ite_eq_right hpos, removeOccupation_createOccupation, createOccupation_apply_same,
    ← mul_assoc]
  simpa [Nat.cast_add, Nat.cast_one] using
    congrArg (fun z : ℂ => z * ψ n) (sqrt_natCast_mul_self (n i + 1))

/-- The maximal domain of `aᵢ† aᵢ` is exactly the number-operator domain. -/
theorem mem_completedNumberOperatorDomain_iff_annihilate_mem_completedCreateDomain
    (i : Mode) (ψ : CompletedFockSpace Mode) :
    ψ ∈ completedNumberOperatorDomain i ↔
      ∃ hψ : ψ ∈ completedAnnihilateDomain i,
        completedAnnihilate i ⟨ψ, hψ⟩ ∈ completedCreateDomain i := by
  constructor
  · intro hψ
    let x : completedNumberOperatorDomain i := ⟨ψ, hψ⟩
    exact
      ⟨completedNumberOperatorDomain_le_completedAnnihilateDomain i hψ,
        completedAnnihilate_mem_completedCreateDomain_of_mem_completedNumberOperatorDomain i x⟩
  · rintro ⟨hψ, hout⟩
    rw [completedNumberOperatorDomain, Common.mem_completedDiagonalDomain_iff]
    convert lp.memℓp (completedCreate i ⟨completedAnnihilate i ⟨ψ, hψ⟩, hout⟩) using 1
    exact (funext (create_annihilate_apply i ψ hψ hout)).symm

/-- The maximal domain of `aᵢ aᵢ†` is exactly the number-operator domain. -/
theorem mem_completedNumberOperatorDomain_iff_create_mem_completedAnnihilateDomain
    (i : Mode) (ψ : CompletedFockSpace Mode) :
    ψ ∈ completedNumberOperatorDomain i ↔
      ∃ hψ : ψ ∈ completedCreateDomain i,
        completedCreate i ⟨ψ, hψ⟩ ∈ completedAnnihilateDomain i := by
  constructor
  · intro hψ
    let x : completedNumberOperatorDomain i := ⟨ψ, hψ⟩
    exact
      ⟨completedNumberOperatorDomain_le_completedCreateDomain i hψ,
        completedCreate_mem_completedAnnihilateDomain_of_mem_completedNumberOperatorDomain i x⟩
  · rintro ⟨hψ, hout⟩
    have hplus : ψ ∈ Common.completedDiagonalDomain
        (fun n : Occupation Mode => (n i : ℂ) + 1) := by
      rw [Common.mem_completedDiagonalDomain_iff]
      convert lp.memℓp (completedAnnihilate i ⟨completedCreate i ⟨ψ, hψ⟩, hout⟩) using 1
      exact (funext (annihilate_create_apply i ψ hψ hout)).symm
    simpa only [completedNumberOperatorDomain, add_neg_cancel_right] using
      Common.mem_completedDiagonalDomain_add_const
        (fun n : Occupation Mode => (n i : ℂ) + 1) (-1) hplus

private noncomputable def completedAnnihilateIntoCreateDomain (i : Mode) :
    completedNumberOperatorDomain i →ₗ[ℂ] (completedCreate i).domain :=
  LinearMap.codRestrict
    (completedCreate i).domain
    ((completedAnnihilate i).toFun.comp
      (Submodule.inclusion (completedNumberOperatorDomain_le_completedAnnihilateDomain i)))
    (fun ψ =>
      completedAnnihilate_mem_completedCreateDomain_of_mem_completedNumberOperatorDomain i ψ)

private noncomputable def completedCreateIntoAnnihilateDomain (i : Mode) :
    completedNumberOperatorDomain i →ₗ[ℂ] (completedAnnihilate i).domain :=
  LinearMap.codRestrict
    (completedAnnihilate i).domain
    ((completedCreate i).toFun.comp
      (Submodule.inclusion (completedNumberOperatorDomain_le_completedCreateDomain i)))
    (fun ψ =>
      completedCreate_mem_completedAnnihilateDomain_of_mem_completedNumberOperatorDomain i ψ)

/-- The product `aᵢ† aᵢ` as an honest linear map on `Dom(Nᵢ)`. -/
noncomputable def completedCreateAfterAnnihilate (i : Mode) :
    completedNumberOperatorDomain i →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedCreate i).toFun.comp (completedAnnihilateIntoCreateDomain i)

/-- The product `aᵢ aᵢ†` as an honest linear map on `Dom(Nᵢ)`. -/
noncomputable def completedAnnihilateAfterCreate (i : Mode) :
    completedNumberOperatorDomain i →ₗ[ℂ] CompletedFockSpace Mode :=
  (completedAnnihilate i).toFun.comp (completedCreateIntoAnnihilateDomain i)

/-- On its product domain, `aᵢ† aᵢ = Nᵢ`. -/
theorem completedCreateAfterAnnihilate_eq_numberOperator (i : Mode) :
    completedCreateAfterAnnihilate i = (completedNumberOperator i).toFun := by
  apply LinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  exact create_annihilate_apply i ψ
    (completedNumberOperatorDomain_le_completedAnnihilateDomain i ψ.2)
    (completedAnnihilate_mem_completedCreateDomain_of_mem_completedNumberOperatorDomain i ψ) n

/-- On the common product domain, `aᵢ aᵢ† = 1 + Nᵢ`. -/
theorem completedAnnihilateAfterCreate_eq_id_add_numberOperator (i : Mode) :
    completedAnnihilateAfterCreate i =
      (completedNumberOperatorDomain i).subtype +
        (show completedNumberOperatorDomain i →ₗ[ℂ] CompletedFockSpace Mode from
          (completedNumberOperator i).toFun) := by
  apply LinearMap.ext
  intro ψ
  apply lp.ext
  funext n
  change completedAnnihilate i
      ⟨completedCreate i
        ⟨(ψ : CompletedFockSpace Mode), completedNumberOperatorDomain_le_completedCreateDomain i ψ.2⟩,
        completedCreate_mem_completedAnnihilateDomain_of_mem_completedNumberOperatorDomain i ψ⟩ n =
    (ψ : CompletedFockSpace Mode) n + (n i : ℂ) * (ψ : CompletedFockSpace Mode) n
  rw [annihilate_create_apply, add_mul, one_mul, add_comm]

/-- Equal-mode completed bosonic CCR on the explicit common product domain `Dom(Nᵢ)`. -/
theorem completedComm_annihilate_create_self (i : Mode) :
    completedAnnihilateAfterCreate i - completedCreateAfterAnnihilate i =
      (completedNumberOperatorDomain i).subtype := by
  rw [completedAnnihilateAfterCreate_eq_id_add_numberOperator,
    completedCreateAfterAnnihilate_eq_numberOperator]
  exact add_sub_cancel_right _ _

end
end Bosonic
end SecondQuantization
