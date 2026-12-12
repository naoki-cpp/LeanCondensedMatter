import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Annihilation
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

set_option linter.style.header false

/-!
# Occupation and exterior-algebra Fock-space equivalence

A linearly ordered basis `b : Module.Basis Mode ℂ 𝓗₁` identifies the occupation-subset Fock space
with the algebraic exterior Fock space. The occupation basis state indexed by a finite subset is
sent to the corresponding ordered exterior-basis vector.

The equivalence is algebraic and requires neither finite-dimensionality nor a Hilbert-space
completion. `occupationConjugate` transports exterior-Fock endomorphisms into the occupation
representation through this equivalence. Creation and coordinate contraction are intertwined
by the same equivalence, without invoking the occupation CAR. Compare Dereziński,
*Introduction to Representations of the Canonical Commutation and Anticommutation Relations*
(2006), §§5.7–5.8.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

variable {Mode 𝓗₁ : Type*} [LinearOrder Mode]
variable [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

/-- The basis-induced linear equivalence from occupation-subset Fock space to the exterior-algebra
finite-particle Fock space.

The map sends the occupation basis state indexed by `n : Finset Mode` to the corresponding exterior
basis vector `b.ExteriorAlgebra n`. -/
noncomputable def occupationEquiv (b : Module.Basis Mode ℂ 𝓗₁) :
    OccupationFock Mode ≃ₗ[ℂ] AlgebraicFock 𝓗₁ :=
  (b.ExteriorAlgebra).repr.symm

/-- Occupation basis vectors become the exterior-algebra basis vectors induced by `b`. -/
@[simp]
theorem occupationEquiv_basisState (b : Module.Basis Mode ℂ 𝓗₁) (n : Occupation Mode) :
    occupationEquiv b (basisState n) = b.ExteriorAlgebra n := by
  simpa [occupationEquiv, basisState] using
    (b.ExteriorAlgebra.repr_symm_single_one n)

/-- Exterior-algebra basis vectors return to the corresponding occupation basis vectors. -/
theorem occupationEquiv_symm_exteriorBasis
    (b : Module.Basis Mode ℂ 𝓗₁) (n : Occupation Mode) :
    (occupationEquiv b).symm (b.ExteriorAlgebra n) = basisState n := by
  rw [← occupationEquiv_basisState]
  exact (occupationEquiv b).symm_apply_apply (basisState n)

/-- Taking exterior-basis coordinates after transporting an occupation state recovers that state. -/
@[simp]
theorem exteriorBasis_repr_occupationEquiv
    (b : Module.Basis Mode ℂ 𝓗₁) (Ψ : OccupationFock Mode) :
    (b.ExteriorAlgebra).repr (occupationEquiv b Ψ) = Ψ := by
  exact (b.ExteriorAlgebra).repr.apply_symm_apply Ψ

/-- The inverse transport is exactly the coordinate map in the induced exterior basis. -/
@[simp]
theorem occupationEquiv_symm_apply
    (b : Module.Basis Mode ℂ 𝓗₁) (Ψ : AlgebraicFock 𝓗₁) :
    (occupationEquiv b).symm Ψ = (b.ExteriorAlgebra).repr Ψ :=
  rfl

/-- Conjugation of exterior-Fock endomorphisms into the occupation representation through a
chosen one-particle basis, bundled as the induced algebra equivalence. -/
noncomputable def occupationConjugate (b : Module.Basis Mode ℂ 𝓗₁) :
    (AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁) ≃ₐ[ℂ]
      (OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) :=
  (occupationEquiv b).symm.conjAlgEquiv ℂ

@[simp]
theorem occupationEquiv_occupationConjugate_apply
    (b : Module.Basis Mode ℂ 𝓗₁)
    (A : AlgebraicFock 𝓗₁ →ₗ[ℂ] AlgebraicFock 𝓗₁)
    (Ψ : OccupationFock Mode) :
    occupationEquiv b (occupationConjugate b A Ψ) = A (occupationEquiv b Ψ) := by
  change
    occupationEquiv b
        ((occupationEquiv b).symm (A (occupationEquiv b Ψ))) =
      A (occupationEquiv b Ψ)
  exact (occupationEquiv b).apply_symm_apply _

noncomputable section

private theorem exteriorBasis_eq_sort_prod
    (b : Module.Basis Mode ℂ 𝓗₁) (n : Finset Mode) :
    b.ExteriorAlgebra n =
      ((n.sort (· ≤ ·)).map fun i => oneParticle 𝓗₁ (b i)).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard (n := n.card) b rfl]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
    oneParticle, Set.powersetCard.ofFinEmbEquiv_symm_apply,
    List.ofFn_eq_map]
  let t : Set.powersetCard Mode n.card := Set.powersetCard.ofCard rfl
  change
    (List.map
        (fun i : Fin n.card =>
          ExteriorAlgebra.ι ℂ
            (b (((↑t : Finset Mode).orderEmbOfFin (Set.powersetCard.card_eq t)) i)))
        (List.finRange n.card)).prod =
      (List.map (fun x => ExteriorAlgebra.ι ℂ (b x))
        (n.sort (· ≤ ·))).prod
  calc
    _ =
        (List.map (fun x => ExteriorAlgebra.ι ℂ (b x))
          ((List.finRange n.card).map
            ((↑t : Finset Mode).orderEmbOfFin (Set.powersetCard.card_eq t)))).prod := by
      have hfun :
          (fun i : Fin n.card =>
            ExteriorAlgebra.ι ℂ
              (b (((↑t : Finset Mode).orderEmbOfFin (Set.powersetCard.card_eq t)) i))) =
            (fun x => ExteriorAlgebra.ι ℂ (b x)) ∘
              ((↑t : Finset Mode).orderEmbOfFin (Set.powersetCard.card_eq t)) := by
        funext i
        rfl
      rw [hfun, List.map_map]
    _ = _ := by
      rw [Finset.listMap_orderEmbOfFin_finRange]
      rfl

/-- A singleton exterior basis vector is the canonical degree-one embedding. -/
theorem exteriorBasis_singleton (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) :
    b.ExteriorAlgebra ({i} : Finset Mode) = oneParticle 𝓗₁ (b i) := by
  rw [exteriorBasis_eq_sort_prod]
  simp

/-- Exterior multiplication inserts a basis vector before all the occupied modes without a sign. -/
theorem create_exteriorBasis_of_lt
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) (n : Finset Mode)
    (hi : ∀ x ∈ n, i < x) :
    create 𝓗₁ (b i) (b.ExteriorAlgebra n) =
      b.ExteriorAlgebra (insert i n) := by
  have hin : i ∉ n := by
    intro h
    exact (lt_irrefl i) (hi i h)
  have hle : ∀ x ∈ n, i ≤ x := fun x hx => (hi x hx).le
  have hsort :
      (insert i n).sort (· ≤ ·) = i :: n.sort (· ≤ ·) :=
    Finset.sort_insert (r := fun x y : Mode => x ≤ y) hle hin
  rw [create_apply, exteriorBasis_eq_sort_prod b n,
    exteriorBasis_eq_sort_prod b (insert i n), hsort]
  simp only [List.map_cons, List.prod_cons]

private theorem create_exteriorBasis
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) (n : Finset Mode) :
    create 𝓗₁ (b i) (b.ExteriorAlgebra n) =
      if i ∈ n then 0
      else (fermionSign i n : ℂ) • b.ExteriorAlgebra (insertOccupation i n) := by
  induction n using Finset.induction_on_min generalizing i with
  | empty =>
      have h := create_exteriorBasis_of_lt b i (∅ : Finset Mode) (by simp)
      simpa [fermionSign, insertOccupation] using h
  | insert a s hmin ih =>
      have ha : a ∉ s := by
        intro ha
        exact (lt_irrefl a) (hmin a ha)
      have hbase :
          create 𝓗₁ (b a) (b.ExteriorAlgebra s) =
            b.ExteriorAlgebra (insert a s) :=
        create_exteriorBasis_of_lt b a s hmin
      rw [← hbase]
      by_cases hia : i = a
      · subst i
        rw [ite_eq_left (Finset.mem_insert_self a s)]
        change
          (create 𝓗₁ (b a) * create 𝓗₁ (b a))
              (b.ExteriorAlgebra s) = 0
        rw [create_comp_self, LinearMap.zero_apply]
      by_cases his : i ∈ s
      · rw [ite_eq_left (Finset.mem_insert_of_mem his)]
        have hcar := LinearMap.congr_fun
          (create_comp_add_swap 𝓗₁ (b i) (b a)) (b.ExteriorAlgebra s)
        have hiZero := ih i
        rw [ite_eq_left his] at hiZero
        simp only [Module.End.mul_eq_comp, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.zero_apply] at hcar
        rw [hiZero, map_zero, add_zero] at hcar
        exact hcar
      · have hiInsert : i ∉ insert a s := by
          simp [hia, his]
        rw [ite_eq_right hiInsert]
        rcases lt_or_gt_of_ne hia with hlt | hgt
        · rw [hbase]
          have hmin' : ∀ x ∈ insert a s, i < x := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hlt
            · exact lt_trans hlt (hmin x hx)
          have hnew := create_exteriorBasis_of_lt b i (insert a s) hmin'
          rw [hnew]
          have hfilter : (insert a s).filter (fun x => x < i) = ∅ := by
            ext x
            simp only [Finset.mem_filter]
            constructor
            · intro hx
              exact (lt_asymm hx.2 (hmin' x hx.1)).elim
            · intro hx
              have hfalse : False := by simpa using hx
              exact hfalse.elim
          simp [fermionSign, hfilter, insertOccupation]
        · have hcar := congrArg
            (fun z => z * b.ExteriorAlgebra s)
            (ExteriorAlgebra.ι_add_mul_swap (R := ℂ) (b i) (b a))
          have hswap :
              create 𝓗₁ (b i) (create 𝓗₁ (b a) (b.ExteriorAlgebra s)) =
                -create 𝓗₁ (b a) (create 𝓗₁ (b i) (b.ExteriorAlgebra s)) := by
            change
              oneParticle 𝓗₁ (b i) *
                  (oneParticle 𝓗₁ (b a) * b.ExteriorAlgebra s) =
                -(oneParticle 𝓗₁ (b a) *
                  (oneParticle 𝓗₁ (b i) * b.ExteriorAlgebra s))
            rw [add_mul, zero_mul, mul_assoc, mul_assoc] at hcar
            exact eq_neg_of_add_eq_zero_left hcar
          rw [hswap]
          have hiStep := ih i
          rw [ite_eq_right his] at hiStep
          rw [hiStep, map_smul]
          have hamin : ∀ x ∈ insert i s, a < x := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hgt
            · exact hmin x hx
          have haStep := create_exteriorBasis_of_lt b a (insert i s) hamin
          change
            -((fermionSign i s : ℂ) •
                create 𝓗₁ (b a) (b.ExteriorAlgebra (insert i s))) =
              (fermionSign i (insertOccupation a s) : ℂ) •
                b.ExteriorAlgebra
                  (insertOccupation i (insertOccupation a s))
          rw [haStep, fermionSign_insertOccupation_of_lt ha hgt]
          simp [insertOccupation, Finset.insert_comm]

private theorem occupationEquiv_create_basisState
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) (n : Occupation Mode) :
    occupationEquiv b (SecondQuantization.Fermionic.create i (basisState n)) =
      create 𝓗₁ (b i) (occupationEquiv b (basisState n)) := by
  rw [occupationEquiv_basisState]
  by_cases hi : i ∈ n
  · rw [SecondQuantization.Fermionic.create_basisState_of_mem hi, map_zero]
    simpa [hi] using (create_exteriorBasis b i n).symm
  · rw [SecondQuantization.Fermionic.create_basisState_of_not_mem hi, map_smul,
      occupationEquiv_basisState]
    simpa [hi] using (create_exteriorBasis b i n).symm

/-- The basis-induced equivalence intertwines occupation creation with exterior multiplication by
the matching basis vector. -/
theorem occupationEquiv_create
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) :
    (occupationEquiv b).toLinearMap.comp
        (SecondQuantization.Fermionic.create i) =
      (create 𝓗₁ (b i)).comp (occupationEquiv b).toLinearMap := by
  apply Common.linearMap_ext_basisState
  intro n
  change
    occupationEquiv b (SecondQuantization.Fermionic.create i (basisState n)) =
      create 𝓗₁ (b i) (occupationEquiv b (basisState n))
  exact occupationEquiv_create_basisState b i n

/-- Exterior creation by a basis vector conjugates to occupation creation in the corresponding
mode. -/
theorem occupationConjugate_create
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) :
    occupationConjugate b (create 𝓗₁ (b i)) =
      SecondQuantization.Fermionic.create i := by
  apply LinearMap.ext
  intro Ψ
  apply (occupationEquiv b).injective
  rw [occupationEquiv_occupationConjugate_apply]
  have h := LinearMap.congr_fun (occupationEquiv_create b i) Ψ
  simpa [LinearMap.comp_apply] using h.symm

private theorem annihilateDual_exteriorBasis
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) (n : Finset Mode) :
    annihilateDual 𝓗₁ (b.coord i) (b.ExteriorAlgebra n) =
      if i ∈ n then (fermionSign i n : ℂ) • b.ExteriorAlgebra (removeOccupation i n)
      else 0 := by
  induction n using Finset.induction_on_min with
  | empty =>
      rw [exteriorBasis_eq_sort_prod]
      simpa [vacuum] using annihilateDual_vacuum 𝓗₁ (b.coord i)
  | insert a s hmin ih =>
      have ha : a ∉ s := fun h => (lt_irrefl a) (hmin a h)
      rw [← create_exteriorBasis_of_lt b a s hmin, annihilateDual_create_apply, ih]
      by_cases hia : i = a
      · subst i
        have hf : s.filter (· < a) = ∅ := by
          ext x
          simp only [Finset.mem_filter]
          constructor
          · intro hx
            exact (lt_asymm hx.2 (hmin x hx.1)).elim
          · simp
        have hs : fermionSign a (insert a s) = 1 := by
          rw [show insert a s = insertOccupation a s from rfl,
            fermionSign_insertOccupation_of_not_lt (lt_irrefl a)]
          simp [fermionSign, hf]
        simp [ha, hs, removeOccupation, Module.Basis.coord_apply, Module.Basis.repr_self]
      · by_cases hi : i ∈ s
        · have hs : fermionSign i (insert a s) = -fermionSign i s :=
            fermionSign_insertOccupation_of_lt ha (hmin i hi)
          have hr : removeOccupation i (insert a s) = insert a (removeOccupation i s) := by
            ext x
            simp only [removeOccupation, Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxi, hxa | hx⟩
              · exact Or.inl hxa
              · exact Or.inr ⟨hxi, hx⟩
            · rintro (rfl | ⟨hxi, hx⟩)
              · exact ⟨Ne.symm hia, Or.inl rfl⟩
              · exact ⟨hxi, Or.inr hx⟩
          have hnew := create_exteriorBasis_of_lt b a (removeOccupation i s)
            (fun x hx => hmin x (Finset.mem_of_mem_erase hx))
          rw [ite_eq_left hi, map_smul, hnew]
          simp [hia, hi, hs, hr, Module.Basis.coord_apply, Module.Basis.repr_self]
        · simp [hia, hi, Module.Basis.coord_apply, Module.Basis.repr_self]

/-- Coordinate contraction by a basis covector conjugates to occupation annihilation.
The proof uses the contraction recursion, independently of occupation CAR. -/
theorem occupationConjugate_annihilateDual
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) :
    occupationConjugate b (annihilateDual 𝓗₁ (b.coord i)) =
      SecondQuantization.Fermionic.annihilate i := by
  apply Common.linearMap_ext_basisState
  intro n
  apply (occupationEquiv b).injective
  rw [occupationEquiv_occupationConjugate_apply, occupationEquiv_basisState,
    annihilateDual_exteriorBasis]
  by_cases hi : i ∈ n
  · rw [ite_eq_left hi, SecondQuantization.Fermionic.annihilate_basisState_of_mem hi,
      map_smul, occupationEquiv_basisState]
  · rw [ite_eq_right hi, SecondQuantization.Fermionic.annihilate_basisState_of_not_mem hi,
      map_zero]

end

end AlgebraicFock
end Fermionic
end SecondQuantization
