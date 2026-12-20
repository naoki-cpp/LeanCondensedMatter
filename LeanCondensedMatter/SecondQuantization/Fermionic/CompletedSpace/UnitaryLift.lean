import LeanCondensedMatter.SecondQuantization.Common.CompletedSpace.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.CreationAnnihilation
import LeanCondensedMatter.SecondQuantization.Fermionic.CompletedSpace.SmearedField
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.Annihilation
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Algebra.Module.Basic

set_option linter.style.header false

/-!
# Unitary one-particle maps on completed fermionic Fock space

The exterior algebra of the full one-particle ℓ² space acts by the bounded creation fields.
Evaluating this action on the vacuum gives a dense linear realization in completed occupation
Fock space. Its inner product is preserved by exterior transport along a one-particle isometry.
The Fock functor Γ carries a unitary between two one-particle spaces to a unitary between
their completed Fock spaces (Dereziński, §5.2). The ordered mode types may differ.
-/

namespace SecondQuantization.Fermionic

open Common (completedBasisState)

noncomputable section

variable {Mode : Type*} [LinearOrder Mode]

private def completedExteriorRepresentation :
    AlgebraicFock (Common.CompletedFock Mode) →ₐ[ℂ]
      (CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) :=
  ExteriorAlgebra.lift ℂ ⟨completedCreateField.toLinearMap, fun v => by
    have h := completedAnticomm_createField_createField v v
    have htwo : (2 : ℂ) • (completedCreateField v * completedCreateField v) = 0 := by
      simpa only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add,
        two_smul] using h
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)⟩

/-- Realization of finite exterior expressions in arbitrary ℓ² one-particle vectors by
successive completed creation fields acting on the vacuum. -/
def completedExterior :
    AlgebraicFock (Common.CompletedFock Mode) →ₗ[ℂ] CompletedFockSpace Mode where
  toFun x := completedExteriorRepresentation x (completedBasisState vacuum)
  map_add' x y := by simp
  map_smul' a x := by simp

/-- A scalar exterior expression is represented by the same multiple of the Fock vacuum. -/
theorem completedExterior_algebraMap (a : ℂ) :
    completedExterior (algebraMap ℂ (AlgebraicFock (Common.CompletedFock Mode)) a) =
      a • completedBasisState (vacuum : Occupation Mode) := by
  change completedExteriorRepresentation (algebraMap ℂ _ a) _ = _
  simp [Algebra.algebraMap_eq_smul_one]

/-- Exterior creation is represented by the bounded completed creation field. -/
theorem completedExterior_create (v : Common.CompletedFock Mode)
    (x : AlgebraicFock (Common.CompletedFock Mode)) :
    completedExterior (AlgebraicFock.create _ v x) =
      completedCreateField v (completedExterior x) := by
  change completedExteriorRepresentation (ExteriorAlgebra.ι ℂ v * x) _ = _
  rw [map_mul]
  change completedExteriorRepresentation (ExteriorAlgebra.ι ℂ v)
    (completedExterior x) = _
  rw [show completedExteriorRepresentation (ExteriorAlgebra.ι ℂ v) =
    completedCreateField v from ExteriorAlgebra.lift_ι_apply ℂ _ _ v]

private theorem completedExterior_annihilate (v : Common.CompletedFock Mode)
    (x : AlgebraicFock (Common.CompletedFock Mode)) :
    star (completedCreateField v) (completedExterior x) =
      completedExterior (AlgebraicFock.annihilate _ v x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap a =>
      rw [completedExterior_algebraMap, map_smul, adjoint_completedCreateField_vacuum,
        smul_zero, AlgebraicFock.annihilate_algebraMap, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | ι_mul x w hx =>
      change star (completedCreateField v)
        (completedExterior (AlgebraicFock.create _ w x)) =
          completedExterior (AlgebraicFock.annihilate _ v (AlgebraicFock.create _ w x))
      rw [completedExterior_create]
      have hc : AlgebraicFock.annihilate _ v (AlgebraicFock.create _ w x) =
          inner ℂ v w • x - AlgebraicFock.create _ w (AlgebraicFock.annihilate _ v x) :=
        AlgebraicFock.annihilateDual_create_apply _ (AlgebraicFock.innerDual _ v) w x
      rw [hc, map_sub, map_smul, completedExterior_create, ← hx]
      generalize completedExterior x = ψ
      have h := congrArg (fun T : CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode =>
        T ψ) (completedAnticomm_adjoint_createField v w)
      simp only [ScalarExchange.qCommutator_eq, neg_one_smul, sub_neg_eq_add, add_apply,
        mul_apply_eq_comp, smul_apply, ContinuousLinearMap.id_apply] at h
      exact eq_sub_of_add_eq h

private theorem inner_completedExterior_create (v : Common.CompletedFock Mode)
    (x y : AlgebraicFock (Common.CompletedFock Mode)) :
    inner ℂ (completedExterior (AlgebraicFock.create _ v x)) (completedExterior y) =
      inner ℂ (completedExterior x)
        (completedExterior (AlgebraicFock.annihilate _ v y)) := by
  rw [completedExterior_create, ← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint, completedExterior_annihilate]

private theorem completedExterior_denseRange :
    DenseRange (completedExterior (Mode := Mode)) := by
  classical
  change Dense (LinearMap.range (completedExterior (Mode := Mode)) : Set (CompletedFockSpace Mode))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  refine top_unique ((Common.completedHilbertBasis (Config := Occupation Mode)).dense_span.ge.trans
    (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)))
  rintro _ ⟨n, rfl⟩
  rw [Common.completedHilbertBasis_apply]
  change ∃ x, completedExterior x = completedBasisState n
  induction n using Finset.induction_on with
  | empty =>
      refine ⟨algebraMap ℂ _ 1, ?_⟩
      simp only [completedExterior_algebraMap, one_smul, vacuum]
  | @insert i n hi hn =>
      obtain ⟨x, hx⟩ := hn
      refine ⟨(fermionSign i n : ℂ) •
        AlgebraicFock.create _ (Common.completedBasisState i) x, ?_⟩
      rw [map_smul, completedExterior_create, hx, completedCreateField_basisState,
        completedCreate_basisState, ite_eq_right hi, smul_smul]
      simp only [← Int.cast_mul, fermionSign_sq, Int.cast_one, one_smul, insertOccupation]

variable {Target Last : Type*} [LinearOrder Target] [LinearOrder Last]

private def exteriorUnitary (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target) :
    AlgebraicFock (Common.CompletedFock Mode) ≃ₗ[ℂ]
      AlgebraicFock (Common.CompletedFock Target) :=
  (CliffordAlgebra.equivOfIsometry
    (show (0 : QuadraticForm ℂ (Common.CompletedFock Mode)).IsometryEquiv
      (0 : QuadraticForm ℂ (Common.CompletedFock Target)) from
      { e.toLinearEquiv with map_app' := fun _ => rfl })).toLinearEquiv

private theorem norm_completedExterior_one : ‖completedExterior (Mode := Mode) 1‖ = 1 := by
  rw [← (algebraMap ℂ (AlgebraicFock (Common.CompletedFock Mode))).map_one,
    completedExterior_algebraMap, one_smul, Common.norm_completedBasisState]

private theorem norm_completedExterior_map
    (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target)
    (x : AlgebraicFock (Common.CompletedFock Mode)) :
    ‖completedExterior (exteriorUnitary e x)‖ = ‖completedExterior x‖ := by
  have h := AlgebraicFock.inner_realization_map_eq completedExterior completedExterior
    e.toLinearIsometry inner_completedExterior_create inner_completedExterior_create
    (norm_completedExterior_one.trans norm_completedExterior_one.symm) x x
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) (completedExterior x)]
  exact congrArg (fun z : ℂ => Real.sqrt (RCLike.re z)) h

/-- The fermionic Fock lift of a one-particle unitary on ℓ² modes, extended isometrically from
finite exterior expressions. The mode type need not be finite or countable. -/
def completedFockUnitary
    (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target) :
    CompletedFockSpace Mode ≃ₗᵢ[ℂ] CompletedFockSpace Target :=
  (exteriorUnitary e).extendOfIsometry completedExterior completedExterior
    completedExterior_denseRange completedExterior_denseRange (norm_completedExterior_map e)

/-- The completed unitary agrees with exterior transport on its dense realization. -/
theorem completedFockUnitary_completedExterior
    (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target)
    (x : AlgebraicFock (Common.CompletedFock Mode)) :
    completedFockUnitary e (completedExterior x) =
      completedExterior (ExteriorAlgebra.map e.toLinearEquiv.toLinearMap x) := by
  exact LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ x

/-- The Fock lift fixes the vacuum. -/
theorem completedFockUnitary_vacuum
    (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target) :
    completedFockUnitary e (completedBasisState (vacuum : Occupation Mode)) =
      completedBasisState vacuum := by
  have h := completedFockUnitary_completedExterior e (algebraMap ℂ _ 1)
  simpa only [AlgHom.commutes, completedExterior_algebraMap, one_smul] using h

/-- A one-particle unitary intertwines arbitrary square-summable creation fields through its
Fock lift. -/
theorem completedFockUnitary_createField
    (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target)
    (v : Common.CompletedFock Mode) (x : CompletedFockSpace Mode) :
    completedFockUnitary e (completedCreateField v x) =
      completedCreateField (e v) (completedFockUnitary e x) := by
  refine completedExterior_denseRange.induction_on x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro y
    rw [← completedExterior_create, completedFockUnitary_completedExterior,
      completedFockUnitary_completedExterior, AlgebraicFock.map_create_apply,
      completedExterior_create]
    rfl

/-- The identity one-particle unitary lifts to the identity on completed Fock space. -/
theorem completedFockUnitary_refl (x : CompletedFockSpace Mode) :
    completedFockUnitary (LinearIsometryEquiv.refl ℂ (Common.CompletedFock Mode)) x = x := by
  refine completedExterior_denseRange.induction_on x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro y
    rw [completedFockUnitary_completedExterior]
    change completedExterior (ExteriorAlgebra.map LinearMap.id y) = completedExterior y
    simp only [ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- Composition of one-particle unitaries agrees with composition of their Fock lifts. -/
theorem completedFockUnitary_trans
    (e : Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target)
    (f : Common.CompletedFock Target ≃ₗᵢ[ℂ] Common.CompletedFock Last)
    (x : CompletedFockSpace Mode) :
    completedFockUnitary (e.trans f) x = completedFockUnitary f (completedFockUnitary e x) := by
  refine completedExterior_denseRange.induction_on x ?_ ?_
  · apply isClosed_eq <;> fun_prop
  · intro y
    rw [completedFockUnitary_completedExterior, completedFockUnitary_completedExterior,
      completedFockUnitary_completedExterior]
    exact congrArg completedExterior (AlgHom.congr_fun (ExteriorAlgebra.map_comp_map
      e.toLinearEquiv.toLinearMap f.toLinearEquiv.toLinearMap) y).symm

/-- Finite exterior expressions from a dense one-particle realization are dense in completed
Fock space. No boundedness or norm on the source vector space is required. -/
theorem completedExterior_map_denseRange {V : Type*} [AddCommGroup V] [Module ℂ V]
    (j : V →ₗ[ℂ] Common.CompletedFock Mode) (hj : DenseRange j) :
    DenseRange (fun x : AlgebraicFock V => completedExterior (ExteriorAlgebra.map j x)) := by
  let J := (completedExterior (Mode := Mode)).comp (ExteriorAlgebra.map j).toLinearMap
  let S := (LinearMap.range J).topologicalClosure
  have hclosed : IsClosed (S : Set (CompletedFockSpace Mode)) :=
    (LinearMap.range J).isClosed_topologicalClosure
  have hmem (x : AlgebraicFock (Common.CompletedFock Mode)) : completedExterior x ∈ S := by
    induction x using CliffordAlgebra.left_induction with
    | algebraMap a =>
        apply (LinearMap.range J).le_topologicalClosure
        refine ⟨algebraMap ℂ (AlgebraicFock V) a, ?_⟩
        simp only [J, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.commutes]
    | add x y hx hy =>
        rw [map_add]
        exact S.add_mem hx hy
    | ι_mul x v hx =>
        change completedExterior (AlgebraicFock.create _ v x) ∈ S
        rw [completedExterior_create]
        refine hj.induction_on v (hclosed.preimage
          (completedCreateField.continuous.clm_apply continuous_const)) ?_
        intro a
        refine closure_minimal (s := (LinearMap.range J : Set (CompletedFockSpace Mode)))
          (t := (completedCreateField (j a)) ⁻¹' (S : Set (CompletedFockSpace Mode)))
          ?_ (hclosed.preimage (completedCreateField (j a)).continuous) hx
        rintro _ ⟨y, rfl⟩
        apply (LinearMap.range J).le_topologicalClosure
        refine ⟨AlgebraicFock.create V a y, ?_⟩
        simp only [J, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
          AlgebraicFock.map_create_apply, completedExterior_create]
  intro x
  exact completedExterior_denseRange.induction_on x hclosed hmem

/-- Strongly continuous one-particle unitary families act jointly continuously on completed
Fock space. No operator-norm continuity of the one-particle or Fock family is assumed. -/
theorem completedFockUnitary_joint_continuous {X : Type*} [TopologicalSpace X]
    (e : X → (Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Target))
    (he : ∀ v, Continuous (fun t => e t v)) :
    Continuous (fun p : CompletedFockSpace Mode × X => completedFockUnitary (e p.2) p.1) := by
  have hcore (y : AlgebraicFock (Common.CompletedFock Mode)) :
      Continuous (fun t => completedFockUnitary (e t) (completedExterior y)) := by
    induction y using CliffordAlgebra.left_induction with
    | algebraMap a =>
        simp only [completedExterior_algebraMap, map_smul, completedFockUnitary_vacuum]
        exact continuous_const
    | add x y hx hy =>
        simp only [map_add]
        change Continuous
          ((fun t => completedFockUnitary (e t) (completedExterior x)) +
            (fun t => completedFockUnitary (e t) (completedExterior y)))
        exact hx.add hy
    | ι_mul x v hx =>
        change Continuous (fun t =>
          completedFockUnitary (e t) (completedExterior (AlgebraicFock.create _ v x)))
        simp only [completedExterior_create, completedFockUnitary_createField]
        exact (completedCreateField.continuous.comp (he v)).clm_apply hx
  apply continuous_prod_of_dense_continuous_lipschitzWith _ 1 completedExterior_denseRange
  · rintro _ ⟨y, rfl⟩
    exact hcore y
  · intro t
    exact (completedFockUnitary (e t)).isometry.lipschitzWith

/-- Lift a unitary group representation to completed fermionic Fock space.
The source group need not be abelian or parametrized by time. -/
def completedFockUnitaryGroup {G : Type*} [Group G]
    (U : G →* unitary (Common.CompletedFock Mode →L[ℂ] Common.CompletedFock Mode)) :
    G →* unitary (CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) :=
  let Γ : (Common.CompletedFock Mode ≃ₗᵢ[ℂ] Common.CompletedFock Mode) →*
      (CompletedFockSpace Mode ≃ₗᵢ[ℂ] CompletedFockSpace Mode) :=
    { toFun := completedFockUnitary
      map_one' := LinearIsometryEquiv.ext completedFockUnitary_refl
      map_mul' := fun e f => LinearIsometryEquiv.ext (completedFockUnitary_trans f e) }
  Unitary.linearIsometryEquiv.symm.toMonoidHom.comp
    (Γ.comp (Unitary.linearIsometryEquiv.toMonoidHom.comp U))

/-- Strong continuity passes to the Fock representation without operator-norm continuity. -/
theorem completedFockUnitaryGroup_apply_continuous {G : Type*} [Group G] [TopologicalSpace G]
    (U : G →* unitary (Common.CompletedFock Mode →L[ℂ] Common.CompletedFock Mode))
    (hU : ∀ v, Continuous (fun g => (U g : Common.CompletedFock Mode →L[ℂ]
      Common.CompletedFock Mode) v)) (x : CompletedFockSpace Mode) :
    Continuous (fun g => (completedFockUnitaryGroup U g :
      CompletedFockSpace Mode →L[ℂ] CompletedFockSpace Mode) x) := by
  let e (g : G) := Unitary.linearIsometryEquiv (U g)
  change Continuous (fun g => completedFockUnitary (e g) x)
  have hp : Continuous (fun g : G => (x, g)) := continuous_const.prodMk continuous_id
  have he : ∀ v, Continuous (fun g => e g v) := hU
  simpa only [Function.comp_def] using (completedFockUnitary_joint_continuous e he).comp hp

end
end SecondQuantization.Fermionic
