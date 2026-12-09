import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Annihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.RankOne
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CanonicalAnticommutationRelations
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.Hamiltonian
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

set_option linter.style.header false

/-!
# Field operators under the occupation/exterior equivalence

For a linearly ordered one-particle basis, the basis-induced equivalence between occupation Fock
space and exterior Fock space intertwines the corresponding creation and annihilation operators.
Creation is exterior multiplication by a basis vector, while annihilation is contraction by the
matching coordinate functional.
-/

namespace SecondQuantization
namespace Fermionic
namespace AlgebraicFock

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]
variable {𝓗₁ : Type*} [AddCommGroup 𝓗₁] [Module ℂ 𝓗₁]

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

private theorem create_exteriorBasis_of_lt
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

private theorem eq_annihilate_of_vacuum_of_mixedCAR
    (B : OccupationFock Mode →ₗ[ℂ] OccupationFock Mode) (i : Mode)
    (hVac : B (basisState (∅ : Occupation Mode)) = 0)
    (hCAR : ∀ (j : Mode) (n : Occupation Mode),
      B (SecondQuantization.Fermionic.create j (basisState n)) +
          SecondQuantization.Fermionic.create j (B (basisState n)) =
        if i = j then basisState n else 0) :
    B = SecondQuantization.Fermionic.annihilate i := by
  apply Common.linearMap_ext_basisState
  intro n
  change B (basisState n) = SecondQuantization.Fermionic.annihilate i (basisState n)
  induction n using Finset.induction with
  | empty =>
      simpa using hVac
  | @insert j n hj ih =>
      have hrecover :
          basisState (insert j n) =
            (fermionSign j n : ℂ) •
              SecondQuantization.Fermionic.create j (basisState n) := by
        rw [SecondQuantization.Fermionic.create_basisState_of_not_mem hj,
          smul_smul, fermionSign_sq_complex, one_smul]
        simp [insertOccupation]
      rw [hrecover, map_smul, map_smul]
      congr 1
      have hB := hCAR j n
      have hA := anticomm_annihilate_create_basisState i j n
      simp only [ScalarExchange.zetaCommutator_apply, neg_one_smul, sub_neg_eq_add] at hA
      calc
        B (SecondQuantization.Fermionic.create j (basisState n)) =
            (if i = j then basisState n else 0) -
              SecondQuantization.Fermionic.create j (B (basisState n)) := by
          exact eq_sub_of_add_eq hB
        _ = (if i = j then basisState n else 0) -
              SecondQuantization.Fermionic.create j
                (SecondQuantization.Fermionic.annihilate i (basisState n)) := by
          rw [ih]
        _ = SecondQuantization.Fermionic.annihilate i
              (SecondQuantization.Fermionic.create j (basisState n)) := by
          exact (eq_sub_of_add_eq hA).symm

/-- Coordinate contraction by a basis covector conjugates to occupation annihilation in the
corresponding mode. -/
theorem occupationConjugate_annihilateDual
    (b : Module.Basis Mode ℂ 𝓗₁) (i : Mode) :
    occupationConjugate b (annihilateDual 𝓗₁ (b.coord i)) =
      SecondQuantization.Fermionic.annihilate i := by
  apply eq_annihilate_of_vacuum_of_mixedCAR
  · apply (occupationEquiv b).injective
    change
      occupationEquiv b
          (occupationConjugate b (annihilateDual 𝓗₁ (b.coord i))
            (basisState (∅ : Occupation Mode))) =
        occupationEquiv b 0
    rw [occupationEquiv_occupationConjugate_apply, map_zero,
      occupationEquiv_basisState, exteriorBasis_eq_sort_prod]
    simpa [vacuum] using annihilateDual_vacuum 𝓗₁ (b.coord i)
  · intro j n
    apply (occupationEquiv b).injective
    rw [map_add]
    have hCreateBasis := occupationEquiv_create_basisState b j n
    have hCreateGeneral := LinearMap.congr_fun (occupationEquiv_create b j)
      (occupationConjugate b (annihilateDual 𝓗₁ (b.coord i)) (basisState n))
    simp only [LinearMap.comp_apply] at hCreateGeneral
    have hSecond :
        occupationEquiv b
            (SecondQuantization.Fermionic.create j
              (occupationConjugate b (annihilateDual 𝓗₁ (b.coord i))
                (basisState n))) =
          create 𝓗₁ (b j)
            (annihilateDual 𝓗₁ (b.coord i) (occupationEquiv b (basisState n))) := by
      calc
        _ = create 𝓗₁ (b j)
              (occupationEquiv b
                (occupationConjugate b (annihilateDual 𝓗₁ (b.coord i))
                  (basisState n))) := hCreateGeneral
        _ = _ := by rw [occupationEquiv_occupationConjugate_apply]
    rw [occupationEquiv_occupationConjugate_apply]
    rw [hCreateBasis]
    rw [hSecond]
    rw [annihilateDual_create_apply]
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]


/-- The rank-one map from a basis vector and a coordinate covector becomes the
corresponding occupation creation-annihilation bilinear, without finite-dimensionality. -/
theorem occupationConjugate_dGamma_dualRankOne
    (b : Module.Basis Mode ℂ 𝓗₁) (i j : Mode) :
    occupationConjugate b (dGamma 𝓗₁ ((b.coord j).smulRight (b i))) =
      (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  simp only [dGamma_dualRankOne, map_mul,
    occupationConjugate_create, occupationConjugate_annihilateDual]

/-- The canonical free-module matrix unit is the coordinate rank-one map. -/
theorem occupationConjugate_dGamma_matrixUnit (i j : Mode) :
    occupationConjugate (Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ))
      (dGamma (Mode →₀ ℂ) (Finsupp.matrixUnit i j)) =
      (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  have h : Finsupp.matrixUnit (R := ℂ) i j =
      ((Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ)).coord j).smulRight
        ((Finsupp.basisSingleOne : Module.Basis Mode ℂ (Mode →₀ ℂ)) i) := by
    apply LinearMap.ext
    intro ψ
    change Finsupp.single i (ψ j) = (ψ j) • Finsupp.single i 1
    exact (Finsupp.smul_single_one i (ψ j)).symm
  rw [h]
  exact occupationConjugate_dGamma_dualRankOne Finsupp.basisSingleOne i j

/-- In a finite ordered one-particle basis, second quantization has the
creation-annihilation expansion with the original operator's matrix entries. -/
theorem occupationConjugate_dGamma_eq_sum [Fintype Mode]
    (b : Module.Basis Mode ℂ 𝓗₁) (A : 𝓗₁ →ₗ[ℂ] 𝓗₁) :
    occupationConjugate b (dGamma 𝓗₁ A) =
      ∑ i : Mode, ∑ j : Mode, b.repr (A (b j)) i •
        (SecondQuantization.Fermionic.create i * SecondQuantization.Fermionic.annihilate j) := by
  classical
  have hA : A = ∑ i : Mode, ∑ j : Mode,
      b.repr (A (b j)) i • (b.coord j).smulRight (b i) := by
    apply b.ext
    intro k
    calc
      A (b k) = ∑ i : Mode, b.repr (A (b k)) i • b i := (b.sum_repr _).symm
      _ = _ := by
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single k]
        · simp [Module.Basis.coord_apply, Module.Basis.repr_self]
        · intro j _ hj
          simp [Module.Basis.coord_apply, Module.Basis.repr_self, hj]
        · simp
  conv_lhs => rw [hA]
  change occupationConjugate b (dGammaLinear 𝓗₁ _) = _
  simp only [map_sum, map_smul, dGammaLinear_apply,
    occupationConjugate_dGamma_dualRankOne]


/-- A diagonal one-particle operator lifts to the sum of its eigenvalues over the occupied modes. -/
theorem occupationConjugate_dGamma_eq_diagonalOperator [Finite Mode]
    (b : Module.Basis Mode ℂ 𝓗₁) (A : 𝓗₁ →ₗ[ℂ] 𝓗₁)
    (a : Mode → ℂ) (ha : ∀ i, A (b i) = a i • b i) :
    occupationConjugate b (dGamma 𝓗₁ A) =
      Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i) := by
  classical
  letI : Fintype Mode := Fintype.ofFinite Mode
  rw [occupationConjugate_dGamma_eq_sum]
  have hcoord (i j : Mode) :
      b.repr (A (b j)) i = if j = i then a j else 0 := by
    rw [ha, map_smul, Finsupp.smul_apply, b.repr_self_apply]
    split <;> simp_all
  calc
    _ = ∑ i : Mode, a i • numberOperator i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [hcoord, create_comp_annihilate_eq_numberOperator]
      · intro j _ hji
        simp [hcoord, hji]
      · simp
    _ = Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i) := by
      apply Common.linearMap_ext_basisState
      intro n
      change (∑ i : Mode, a i • numberOperator i)
          (Common.basisState n) =
        Finsupp.diagonalOperator (fun n : Occupation Mode => ∑ i ∈ n, a i)
          (Common.basisState n)
      rw [Finsupp.diagonalOperator_single]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, numberOperator_basisState,
        smul_ite, smul_zero]
      rw [← Finset.sum_filter]
      have hs : (Finset.univ : Finset Mode).filter (fun i => i ∈ n) = n := by
        ext i
        simp
      rw [hs, ← Finset.sum_smul]

end
end AlgebraicFock
end Fermionic
end SecondQuantization
