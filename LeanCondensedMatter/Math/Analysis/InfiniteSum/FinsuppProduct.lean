import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Fintype.BigOperators

set_option linter.style.header false

/-!
# Finite products of absolutely convergent series

Mathlib's empty/option induction and `Finsupp.optionEquiv` reduce the multi-series to
`HasSum.mul`. The induction also tracks summability of the product-of-norms majorant.
-/

namespace Finsupp

variable {M : Type*} [Zero M]

private theorem hasSum_prod_and_summable_normProd
    {ι : Type*} [Fintype ι] {R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R]
    (f : ι → M → R) (a : ι → R) (hf : ∀ i, HasSum (f i) (a i))
    (habs : ∀ i, Summable (fun k => ‖f i k‖)) :
    HasSum (fun n : ι →₀ M => ∏ i : ι, f i (n i)) (∏ i : ι, a i) ∧
      Summable (fun n : ι →₀ M => ∏ i : ι, ‖f i (n i)‖) := by
  let P (J : Type _) [Fintype J] : Prop :=
    ∀ (g : J → M → R) (b : J → R), (∀ i, HasSum (g i) (b i)) →
      (∀ i, Summable (fun k => ‖g i k‖)) →
      HasSum (fun n : J →₀ M => ∏ i : J, g i (n i)) (∏ i : J, b i) ∧
        Summable (fun n : J →₀ M => ∏ i : J, ‖g i (n i)‖)
  refine Fintype.induction_empty_option (P := @P) ?_ ?_ ?_ ι f a hf habs
  · intro α β _ e ih f a hf habs
    letI : Fintype α := Fintype.ofEquiv β e.symm
    obtain ⟨hsum, hnorm⟩ := ih (f ∘ e) (a ∘ e) (fun i => hf (e i)) (fun i => habs (e i))
    let E : (β →₀ M) ≃ (α →₀ M) := Finsupp.equivCongrLeft e.symm
    constructor
    · rw [← e.prod_comp a]
      convert (Equiv.hasSum_iff E).mpr hsum using 1
      · funext n
        simp only [Function.comp_apply, E, equivCongrLeft_apply, equivMapDomain_apply, Equiv.symm_symm]
        exact (e.prod_comp (fun i => f i (n i))).symm
      · rfl
    · convert (Equiv.summable_iff E).mpr hnorm using 1
      funext n
      simp only [Function.comp_apply, E, equivCongrLeft_apply, equivMapDomain_apply, Equiv.symm_symm]
      exact (e.prod_comp (fun i => ‖f i (n i)‖)).symm
  · intro f a _ _
    have hz (n : PEmpty →₀ M) : n = 0 := Finsupp.ext fun i => i.elim
    constructor <;> simp only [Fintype.prod_empty]
    · exact hasSum_single 0 (fun n hn => absurd (hz n) hn)
    · exact (hasSum_single (f := fun _ : PEmpty →₀ M => (1 : ℝ))
        0 (fun n hn => absurd (hz n) hn)).summable
  · intro α _ ih f a hf habs
    obtain ⟨htail, hnorm⟩ := ih (f ∘ Option.some) (a ∘ Option.some)
      (fun i => hf (Option.some i)) (fun i => habs (Option.some i))
    have habsTail : Summable (fun n : α →₀ M => ‖∏ i : α, f (Option.some i) (n i)‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => Finset.norm_prod_le _ _) hnorm
    have hnormTail : Summable (fun n : α →₀ M => ‖∏ i : α, ‖f (Option.some i) (n i)‖‖) :=
      hnorm.congr fun n => (Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _)).symm
    constructor
    · rw [Fintype.prod_option]
      convert (Equiv.hasSum_iff optionEquiv).mpr
        ((hf none).mul htail (summable_mul_of_summable_norm (habs none) habsTail)) using 1
      · funext n
        simp only [Function.comp_apply, optionEquiv_apply, Fintype.prod_option, some_apply]
      · rfl
    · have hnormHead : Summable (fun n : M => ‖‖f none n‖‖) :=
        (habs none).congr fun n => (Real.norm_of_nonneg (norm_nonneg _)).symm
      convert (Equiv.summable_iff optionEquiv).mpr
        (summable_mul_of_summable_norm hnormHead hnormTail) using 1
      funext n
      simp only [Function.comp_apply, optionEquiv_apply, Fintype.prod_option, some_apply]

/-- **A finite product of absolutely convergent series converges** as a `Finsupp`-indexed
multi-series. -/
theorem hasSum_prod {ι : Type*} {R : Type*} [NormedCommRing R] [NormOneClass R]
    [CompleteSpace R] [Fintype ι] (f : ι → M → R) (a : ι → R) (hf : ∀ i, HasSum (f i) (a i))
    (habs : ∀ i, Summable (fun k => ‖f i k‖)) :
    HasSum (fun n : ι →₀ M => ∏ i : ι, f i (n i)) (∏ i : ι, a i) :=
  (hasSum_prod_and_summable_normProd f a hf habs).1

end Finsupp
