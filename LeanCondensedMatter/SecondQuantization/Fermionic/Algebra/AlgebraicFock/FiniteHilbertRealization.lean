import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import Mathlib.Analysis.Matrix.Hermitian
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.OccupationFieldEquivalence
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.AlgebraicFock.SecondQuantization
import LeanCondensedMatter.SecondQuantization.Fermionic.Algebra.FiniteHilbertCreationAnnihilation
import LeanCondensedMatter.Math.Analysis.Calculus.ExponentialConjugation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

set_option linter.style.header false

/-!
# Finite-Hilbert realization of exterior-Fock operators

A finite ordered one-particle basis identifies exterior Fock space with the finite occupation
Hilbert space. The induced operator transport is an algebra equivalence. For an orthonormal
one-particle basis it also realizes smeared creation and annihilation as Hilbert adjoints.
One-particle isometries preserve the occupation-Hilbert inner product through the exterior lift;
unitary one-particle maps induce unitary maps between arbitrary orthonormal coordinates.
No normed-space instance is imposed on the algebraic exterior algebra.
-/

namespace SecondQuantization.Fermionic.AlgebraicFock

open scoped BigOperators

noncomputable section

variable {Mode V : Type*} [LinearOrder Mode] [Fintype Mode]
variable [AddCommGroup V] [Module ℂ V]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Finite occupation-Hilbert coordinates on exterior Fock vectors, determined by a
one-particle basis. This is a linear equivalence, without an assertion of isometry. -/
def finiteHilbertEquiv (b : Module.Basis Mode ℂ V) :
    AlgebraicFock V ≃ₗ[ℂ] Common.FiniteHilbertFock (Occupation Mode) :=
  (occupationEquiv b).symm.trans Common.finiteHilbertFockEquiv

/-- The degree-one embedding of a basis vector is the singleton occupation state. -/
theorem finiteHilbertEquiv_oneParticle_basis (b : Module.Basis Mode ℂ V) (i : Mode) :
    finiteHilbertEquiv b (oneParticle V (b i)) =
      Common.finiteHilbertBasisState ({i} : Occupation Mode) := by
  rw [← exteriorBasis_singleton b i]
  change Common.finiteHilbertFockEquiv ((occupationEquiv b).symm
    (b.ExteriorAlgebra {i})) = _
  rw [occupationEquiv_symm_exteriorBasis]
  exact Common.finiteHilbertFockEquiv_basisState _

/-- Transport along a one-particle map carrying one indexed basis to another does
not change the occupation-Hilbert coordinates of an exterior vector. This
also applies to an algebraic one-particle space without an inner product. -/
theorem finiteHilbertEquiv_map_of_basis
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (b : Module.Basis Mode ℂ V) (c : Module.Basis Mode ℂ W)
    (j : V →ₗ[ℂ] W) (hj : ∀ i, j (b i) = c i) (x : AlgebraicFock V) :
    finiteHilbertEquiv c (ExteriorAlgebra.map j x) = finiteHilbertEquiv b x := by
  have h : (finiteHilbertEquiv c).toLinearMap.comp (ExteriorAlgebra.map j).toLinearMap =
      (finiteHilbertEquiv b).toLinearMap := by
    apply b.ExteriorAlgebra.ext
    intro n
    change finiteHilbertEquiv c (ExteriorAlgebra.map j (b.ExteriorAlgebra n)) =
      finiteHilbertEquiv b (b.ExteriorAlgebra n)
    have hn : ExteriorAlgebra.map j (b.ExteriorAlgebra n) = c.ExteriorAlgebra n := by
      rw [ExteriorAlgebra.basis_apply b n, ExteriorAlgebra.basis_apply c n,
        ExteriorAlgebra.map_apply_ιMulti]
      congr 1
      funext i
      exact hj _
    rw [hn]
    simp only [finiteHilbertEquiv, LinearEquiv.trans_apply, occupationEquiv_symm_exteriorBasis]
  exact DFunLike.congr_fun h x

/-- The operator realization in finite occupation-Hilbert coordinates determined by a
one-particle basis. No inner product on the one-particle space is needed for this transport. -/
def finiteHilbertOperatorAlgEquiv (b : Module.Basis Mode ℂ V) :
    (AlgebraicFock V →ₗ[ℂ] AlgebraicFock V) ≃ₐ[ℂ]
      (Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
        Common.FiniteHilbertFock (Occupation Mode)) :=
  ((finiteHilbertEquiv b).conjAlgEquiv ℂ).trans
    (Module.End.toContinuousLinearMap (Common.FiniteHilbertFock (Occupation Mode)))

/-- Second quantization in finite occupation-Hilbert coordinates, as a Lie homomorphism.
The one-particle vector space need not carry a Hilbert structure. -/
def finiteHilbertDgamma (b : Module.Basis Mode ℂ V) :
    (V →ₗ[ℂ] V) →ₗ⁅ℂ⁆
      (Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
        Common.FiniteHilbertFock (Occupation Mode)) where
  toLinearMap := (finiteHilbertOperatorAlgEquiv b).toLinearMap.comp
    (dGammaLieHom V).toLinearMap
  map_lie' := by
    intro S T
    change finiteHilbertOperatorAlgEquiv b (dGamma V ⁅S, T⁆) =
      ⁅finiteHilbertOperatorAlgEquiv b (dGamma V S),
        finiteHilbertOperatorAlgEquiv b (dGamma V T)⁆
    rw [← dGamma_lie]
    simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]

/-- The finite-Hilbert operator realization acts on the corresponding vector coordinates. -/
theorem finiteHilbertOperator_apply (b : Module.Basis Mode ℂ V)
    (A : AlgebraicFock V →ₗ[ℂ] AlgebraicFock V) (Ψ : AlgebraicFock V) :
    finiteHilbertOperatorAlgEquiv b A (finiteHilbertEquiv b Ψ) =
      finiteHilbertEquiv b (A Ψ) := by
  change finiteHilbertEquiv b (A ((finiteHilbertEquiv b).symm (finiteHilbertEquiv b Ψ))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The one-particle sector of the bounded exterior-Fock realization carries
the original one-body operator. This transports the existing algebraic
one-particle identity without assuming an independent matrix model. -/
theorem finiteHilbertOperator_dGamma_oneParticle
    (b : Module.Basis Mode ℂ V) (T : V →ₗ[ℂ] V) (v : V) :
    finiteHilbertOperatorAlgEquiv b (dGamma V T)
        (finiteHilbertEquiv b (oneParticle V v)) =
      finiteHilbertEquiv b (oneParticle V (T v)) := by
  rw [finiteHilbertOperator_apply, dGamma_oneParticle]

/-- Conjugate-transpose one-particle matrices give adjoint full-Fock realizations.
The coordinate space itself need not carry an inner product. -/
theorem star_finiteHilbertOperator_dGamma_of_matrix
    (b : Module.Basis Mode ℂ V) (A B : V →ₗ[ℂ] V)
    (h : ∀ i j, star (b.repr (A (b j)) i) = b.repr (B (b i)) j) :
    star (finiteHilbertOperatorAlgEquiv b (dGamma V A)) =
      finiteHilbertOperatorAlgEquiv b (dGamma V B) := by
  change star (Common.finiteHilbertOperatorAlgEquiv (occupationConjugate b (dGamma V A))) =
    Common.finiteHilbertOperatorAlgEquiv (occupationConjugate b (dGamma V B))
  simp only [occupationConjugate_dGamma_eq_sum, map_sum, map_smul, map_mul]
  change star (∑ i : Mode, ∑ j : Mode, b.repr (A (b j)) i •
      (finiteHilbertCreate i * finiteHilbertAnnihilate j)) =
    ∑ i : Mode, ∑ j : Mode, b.repr (B (b j)) i •
      (finiteHilbertCreate i * finiteHilbertAnnihilate j)
  simp only [star_sum, star_smul, star_mul, star_finiteHilbertAnnihilate,
    star_finiteHilbertCreate]
  rw [Finset.sum_comm]
  simp_rw [h]

/-- In orthonormal coordinates, finite-Hilbert second quantization preserves the
Hilbert-space adjoint of a one-particle operator. -/
theorem star_finiteHilbertOperator_dGamma
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : OrthonormalBasis Mode ℂ H) (A : H →L[ℂ] H) :
    star (finiteHilbertOperatorAlgEquiv b.toBasis (dGamma H A.toLinearMap)) =
      finiteHilbertOperatorAlgEquiv b.toBasis (dGamma H (star A).toLinearMap) := by
  apply star_finiteHilbertOperator_dGamma_of_matrix
  intro i j
  simp only [OrthonormalBasis.coe_toBasis, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.star_eq_adjoint]
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm _ _

/-- An orthonormal one-particle basis makes the finite-Hilbert realizations of smeared
creation and annihilation mutual adjoints. -/
theorem star_finiteHilbertOperator_create
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b : OrthonormalBasis Mode ℂ H) (v : H) :
    star (finiteHilbertOperatorAlgEquiv b.toBasis (create H v)) =
      finiteHilbertOperatorAlgEquiv b.toBasis (annihilate H v) := by
  have hb (i : Mode) :
      star (finiteHilbertOperatorAlgEquiv b.toBasis (create H (b i))) =
        finiteHilbertOperatorAlgEquiv b.toBasis (annihilate H (b i)) := by
    have hdual : innerDual H (b i) = b.toBasis.coord i := by
      ext w
      change inner ℂ (b i) w = b.toBasis.repr w i
      rw [b.coe_toBasis_repr_apply, b.repr_apply_apply]
    have hann : annihilate H (b i) = annihilateDual H (b.toBasis.coord i) := by
      change annihilateDual H (innerDual H (b i)) = _
      rw [hdual]
    change star (Common.finiteHilbertOperatorAlgEquiv
      (occupationConjugate b.toBasis (create H (b i)))) =
      Common.finiteHilbertOperatorAlgEquiv (occupationConjugate b.toBasis (annihilate H (b i)))
    have hcreate := occupationConjugate_create b.toBasis i
    simp only [OrthonormalBasis.coe_toBasis] at hcreate
    rw [hcreate, hann, occupationConjugate_annihilateDual]
    exact SecondQuantization.Fermionic.star_finiteHilbertCreate i
  rw [← b.sum_repr v]
  simp only [map_sum, map_smul, (annihilate H).map_smulₛₗ, star_sum, star_smul,
    starRingEnd_apply, hb]

end

/-! ## Isometric exterior transport -/

noncomputable section

variable {Mode : Type*} [LinearOrder Mode] [Fintype Mode]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem finiteHilbertEquiv_one (b : Module.Basis Mode ℂ H) :
    finiteHilbertEquiv b 1 = Common.finiteHilbertBasisState (∅ : Occupation Mode) := by
  have hempty : b.ExteriorAlgebra (∅ : Occupation Mode) = (1 : AlgebraicFock H) := by
    rw [ExteriorAlgebra.basis_apply_ofCard (n := 0) b rfl]
    simp [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  rw [← hempty, ← occupationEquiv_basisState]
  change Common.finiteHilbertFockEquiv
    ((occupationEquiv b).symm (occupationEquiv b
      (Common.basisState (∅ : Occupation Mode)))) = _
  rw [LinearEquiv.symm_apply_apply]
  exact Common.finiteHilbertFockEquiv_basisState (∅ : Occupation Mode)

private theorem norm_finiteHilbertEquiv_one (b : Module.Basis Mode ℂ H) :
    ‖finiteHilbertEquiv b 1‖ = 1 := by
  rw [finiteHilbertEquiv_one]
  simpa only [Common.finiteHilbertOrthonormalBasis_apply] using
    (Common.finiteHilbertOrthonormalBasis (Config := Occupation Mode)).orthonormal.1
      (∅ : Occupation Mode)

private theorem inner_finiteHilbert_create (b : OrthonormalBasis Mode ℂ H)
    (v : H) (x y : AlgebraicFock H) :
    inner ℂ (finiteHilbertEquiv b.toBasis (create H v x)) (finiteHilbertEquiv b.toBasis y) =
      inner ℂ (finiteHilbertEquiv b.toBasis x)
        (finiteHilbertEquiv b.toBasis (annihilate H v y)) := by
  have h := (ContinuousLinearMap.adjoint_inner_right
    (finiteHilbertOperatorAlgEquiv b.toBasis (create H v))
    (finiteHilbertEquiv b.toBasis x) (finiteHilbertEquiv b.toBasis y)).symm
  change inner ℂ
      (finiteHilbertOperatorAlgEquiv b.toBasis (create H v) (finiteHilbertEquiv b.toBasis x))
      (finiteHilbertEquiv b.toBasis y) =
    inner ℂ (finiteHilbertEquiv b.toBasis x)
      (star (finiteHilbertOperatorAlgEquiv b.toBasis (create H v))
        (finiteHilbertEquiv b.toBasis y)) at h
  rw [star_finiteHilbertOperator_create, finiteHilbertOperator_apply,
    finiteHilbertOperator_apply] at h
  exact h

/-- The degree-one exterior embedding preserves the original Hilbert inner
product in any orthonormal coordinate basis. The proof is the vacuum
creation/annihilation identity, not a coordinate expansion. -/
theorem inner_finiteHilbertEquiv_oneParticle (b : OrthonormalBasis Mode ℂ H)
    (v w : H) :
    inner ℂ (finiteHilbertEquiv b.toBasis (oneParticle H v))
        (finiteHilbertEquiv b.toBasis (oneParticle H w)) = inner ℂ v w := by
  have hc : create H v (1 : AlgebraicFock H) = oneParticle H v := by
    rw [create_apply, mul_one]
  have hs : algebraMap ℂ (AlgebraicFock H) (inner ℂ v w) =
      inner ℂ v w • (1 : AlgebraicFock H) := by
    rw [Algebra.smul_def, mul_one]
  rw [← hc, inner_finiteHilbert_create, annihilate_oneParticle, hs,
    map_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_finiteHilbertEquiv_one]
  simp

/-- Canonical isometric realization of the one-particle sector in finite Fock
space, expressed using an orthonormal basis of the one-particle Hilbert space. -/
def finiteHilbertOneParticleEmbedding (b : OrthonormalBasis Mode ℂ H) :
    H →ₗᵢ[ℂ] Common.FiniteHilbertFock (Occupation Mode) :=
  ((finiteHilbertEquiv b.toBasis).toLinearMap.comp (oneParticle H)).isometryOfInner
    (inner_finiteHilbertEquiv_oneParticle b)

@[simp]
theorem finiteHilbertOneParticleEmbedding_apply (b : OrthonormalBasis Mode ℂ H)
    (v : H) :
    finiteHilbertOneParticleEmbedding b v =
      finiteHilbertEquiv b.toBasis (oneParticle H v) := rfl

/-! ## Continuous second quantization -/

section ContinuousSecondQuantization

attribute [local instance 100] LieRing.ofAssociativeRing

variable [FiniteDimensional ℂ H]

/-- Continuous second quantization on all occupation sectors of a finite one-particle
Hilbert space, in an arbitrary orthonormal basis. -/
def finiteHilbertSecondQuantization (b : OrthonormalBasis Mode ℂ H) :
    (H →L[ℂ] H) →L[ℂ] (Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
      Common.FiniteHilbertFock (Occupation Mode)) :=
  ((finiteHilbertDgamma b.toBasis).toLinearMap.comp
    (Module.End.toContinuousLinearMap H).symm.toLinearMap).toContinuousLinearMap

/-- The bounded lift preserves commutators, not products. -/
theorem finiteSecondQuantization_lie {b : OrthonormalBasis Mode ℂ H}
    (A B : H →L[ℂ] H) :
    finiteHilbertSecondQuantization b ⁅A, B⁆ =
      ⁅finiteHilbertSecondQuantization b A, finiteHilbertSecondQuantization b B⁆ := by
  let e : (H →ₗ[ℂ] H) ≃ₐ[ℂ] (H →L[ℂ] H) := Module.End.toContinuousLinearMap H
  change finiteHilbertDgamma b.toBasis (e.symm (A * B - B * A)) =
    ⁅finiteHilbertDgamma b.toBasis (e.symm A), finiteHilbertDgamma b.toBasis (e.symm B)⁆
  rw [map_sub, map_mul, map_mul]
  exact (finiteHilbertDgamma b.toBasis).map_lie (e.symm A) (e.symm B)

/-- The degree-one restriction is the original one-particle operator. -/
theorem finiteSecondQuantization_apply_oneParticle {b : OrthonormalBasis Mode ℂ H}
    (A : H →L[ℂ] H) (v : H) :
    finiteHilbertSecondQuantization b A (finiteHilbertOneParticleEmbedding b v) =
      finiteHilbertOneParticleEmbedding b (A v) := by
  change finiteHilbertOperatorAlgEquiv b.toBasis (dGamma H A.toLinearMap)
      (finiteHilbertEquiv b.toBasis (oneParticle H v)) = _
  exact finiteHilbertOperator_dGamma_oneParticle b.toBasis A.toLinearMap v

/-- Matrix elements on the isometric degree-one sector are the original ones. -/
theorem inner_finiteSecondQuantization_oneParticle {b : OrthonormalBasis Mode ℂ H}
    (A : H →L[ℂ] H) (v w : H) :
    inner ℂ (finiteHilbertOneParticleEmbedding b v)
      (finiteHilbertSecondQuantization b A (finiteHilbertOneParticleEmbedding b w)) =
        inner ℂ v (A w) := by
  rw [finiteSecondQuantization_apply_oneParticle]
  exact (finiteHilbertOneParticleEmbedding b).inner_map_map v (A w)

/-- Exponential conjugation is intertwined because the bounded lift preserves commutators. -/
theorem finiteSecondQuantization_exp_conjugate {b : OrthonormalBasis Mode ℂ H}
    (generator observable : H →L[ℂ] H) (t : ℝ) :
    finiteHilbertSecondQuantization b
        (NormedSpace.exp (t • generator) * observable * NormedSpace.exp (-(t • generator))) =
      NormedSpace.exp (t • finiteHilbertSecondQuantization b generator) *
        finiteHilbertSecondQuantization b observable *
          NormedSpace.exp (-(t • finiteHilbertSecondQuantization b generator)) := by
  letI : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  apply ContinuousLinearMap.map_exp_conjugate_of_commutator
    ((finiteHilbertSecondQuantization b).restrictScalars ℝ) generator
    (finiteHilbertSecondQuantization b generator) ?_ observable t
  intro x
  exact finiteSecondQuantization_lie generator x

end ContinuousSecondQuantization

/-- The canonical coordinate specialization on Euclidean one-particle space. -/
abbrev finiteSecondQuantization :
    (EuclideanSpace ℂ Mode →L[ℂ] EuclideanSpace ℂ Mode) →L[ℂ]
      (Common.FiniteHilbertFock (Occupation Mode) →L[ℂ]
        Common.FiniteHilbertFock (Occupation Mode)) :=
  finiteHilbertSecondQuantization (Common.finiteHilbertOrthonormalBasis (Config := Mode))

/-- Algebraic coordinate transport commutes with the canonical bounded second quantization. -/
theorem finiteSecondQuantization_ofAlgebraic
    (A : (Mode →₀ ℂ) →ₗ[ℂ] (Mode →₀ ℂ)) :
    finiteSecondQuantization (Common.finiteHilbertOperatorAlgEquiv A) =
      finiteHilbertOperatorAlgEquiv Finsupp.basisSingleOne (dGamma (Mode →₀ ℂ) A) := by
  let b₀ : Module.Basis Mode ℂ (Mode →₀ ℂ) := Finsupp.basisSingleOne
  let b := Common.finiteHilbertOrthonormalBasis (Config := Mode)
  let j : (Mode →₀ ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ Mode := Common.finiteHilbertFockEquiv
  let T := (Common.finiteHilbertOperatorAlgEquiv A).toLinearMap
  have hj (i : Mode) : j (b₀ i) = b.toBasis i :=
    Common.finiteHilbertFockEquiv_basisState i
  have hT (v : Mode →₀ ℂ) : j (A v) = T (j v) := by
    change j (A v) = j (A (j.symm (j v)))
    rw [j.symm_apply_apply]
  change finiteHilbertOperatorAlgEquiv b.toBasis (dGamma _ T) =
    finiteHilbertOperatorAlgEquiv b₀ (dGamma _ A)
  apply ContinuousLinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := (finiteHilbertEquiv b₀).surjective x
  calc
    _ = finiteHilbertOperatorAlgEquiv b.toBasis (dGamma _ T)
        (finiteHilbertEquiv b.toBasis (ExteriorAlgebra.map j.toLinearMap v)) := by
          rw [finiteHilbertEquiv_map_of_basis b₀ b.toBasis j.toLinearMap hj v]
    _ = finiteHilbertEquiv b.toBasis
        (ExteriorAlgebra.map j.toLinearMap (dGamma _ A v)) := by
          rw [finiteHilbertOperator_apply, map_dGamma j.toLinearMap A T hT]
    _ = finiteHilbertEquiv b₀ (dGamma _ A v) :=
      finiteHilbertEquiv_map_of_basis b₀ b.toBasis j.toLinearMap hj _
    _ = _ := (finiteHilbertOperator_apply b₀ (dGamma _ A) v).symm

variable {N : Type*} [LinearOrder N] [Fintype N]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- The exterior lift of a one-particle isometry preserves the occupation-Hilbert inner product
in arbitrary finite orthonormal coordinate bases, which need not be carried into each other. -/
theorem inner_finiteHilbertEquiv_map (b : OrthonormalBasis Mode ℂ H)
    (c : OrthonormalBasis N ℂ K) (e : H →ₗᵢ[ℂ] K) (x y : AlgebraicFock H) :
    inner ℂ (finiteHilbertEquiv c.toBasis (ExteriorAlgebra.map e.toLinearMap x))
        (finiteHilbertEquiv c.toBasis (ExteriorAlgebra.map e.toLinearMap y)) =
      inner ℂ (finiteHilbertEquiv b.toBasis x) (finiteHilbertEquiv b.toBasis y) := by
  apply inner_realization_map_eq (finiteHilbertEquiv b.toBasis).toLinearMap
    (finiteHilbertEquiv c.toBasis).toLinearMap e
    (inner_finiteHilbert_create b) (inner_finiteHilbert_create c)
  change ‖finiteHilbertEquiv c.toBasis 1‖ = ‖finiteHilbertEquiv b.toBasis 1‖
  rw [norm_finiteHilbertEquiv_one, norm_finiteHilbertEquiv_one]

/-- The unitary exterior lift of a one-particle unitary, expressed in finite occupation-Hilbert
coordinates. The source and target orthonormal bases are arbitrary. -/
def finiteHilbertMap (b : OrthonormalBasis Mode ℂ H) (c : OrthonormalBasis N ℂ K)
    (e : H ≃ₗᵢ[ℂ] K) :
    Common.FiniteHilbertFock (Occupation Mode) ≃ₗᵢ[ℂ] Common.FiniteHilbertFock (Occupation N) := by
  let q : (0 : QuadraticForm ℂ H).IsometryEquiv (0 : QuadraticForm ℂ K) :=
    { e.toLinearEquiv with map_app' := fun _ => rfl }
  let E := (CliffordAlgebra.equivOfIsometry q).toLinearEquiv
  let F := (finiteHilbertEquiv b.toBasis).symm.trans (E.trans (finiteHilbertEquiv c.toBasis))
  refine F.isometryOfInner ?_
  intro x y
  change inner ℂ
      (finiteHilbertEquiv c.toBasis
        (ExteriorAlgebra.map e.toLinearIsometry.toLinearMap ((finiteHilbertEquiv b.toBasis).symm x)))
      (finiteHilbertEquiv c.toBasis
        (ExteriorAlgebra.map e.toLinearIsometry.toLinearMap ((finiteHilbertEquiv b.toBasis).symm y))) = _
  rw [inner_finiteHilbertEquiv_map b c e.toLinearIsometry]
  simp only [LinearEquiv.apply_symm_apply]

/-- The finite-Hilbert unitary is the exterior lift expressed in the chosen coordinates. -/
theorem finiteHilbertMap_apply (b : OrthonormalBasis Mode ℂ H)
    (c : OrthonormalBasis N ℂ K) (e : H ≃ₗᵢ[ℂ] K) (x : AlgebraicFock H) :
    finiteHilbertMap b c e (finiteHilbertEquiv b.toBasis x) =
      finiteHilbertEquiv c.toBasis (ExteriorAlgebra.map e.toLinearEquiv.toLinearMap x) := by
  change finiteHilbertEquiv c.toBasis
    (ExteriorAlgebra.map e.toLinearEquiv.toLinearMap
      ((finiteHilbertEquiv b.toBasis).symm (finiteHilbertEquiv b.toBasis x))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The existing unitary exterior lift acts on arbitrary algebraic coordinates
when their one-particle embedding intertwines the supplied maps. No Hilbert
space structure on the algebraic coordinate space is required. -/
theorem finiteHilbertMap_apply_of_basis
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b₀ : Module.Basis Mode ℂ V) (b : OrthonormalBasis Mode ℂ H)
    (j : V →ₗ[ℂ] H) (hj : ∀ i, j (b₀ i) = b i)
    (e : H ≃ₗᵢ[ℂ] H) (f : V →ₗ[ℂ] V)
    (hf : e.toLinearEquiv.toLinearMap.comp j = j.comp f) (x : AlgebraicFock V) :
    finiteHilbertMap b b e (finiteHilbertEquiv b₀ x) =
      finiteHilbertEquiv b₀ (ExteriorAlgebra.map f x) := by
  calc
    _ = finiteHilbertMap b b e
        (finiteHilbertEquiv b.toBasis (ExteriorAlgebra.map j x)) := by
          rw [finiteHilbertEquiv_map_of_basis b₀ b.toBasis j hj]
    _ = finiteHilbertEquiv b.toBasis
        (ExteriorAlgebra.map e.toLinearEquiv.toLinearMap (ExteriorAlgebra.map j x)) :=
          finiteHilbertMap_apply b b e _
    _ = finiteHilbertEquiv b.toBasis
        (ExteriorAlgebra.map j (ExteriorAlgebra.map f x)) := by
          have h := congrArg
            (fun L : V →ₗ[ℂ] H => finiteHilbertEquiv b.toBasis (ExteriorAlgebra.map L x)) hf
          rw [← ExteriorAlgebra.map_comp_map j e.toLinearEquiv.toLinearMap,
            ← ExteriorAlgebra.map_comp_map f j] at h
          simpa only [AlgHom.comp_apply] using h
    _ = _ := finiteHilbertEquiv_map_of_basis b₀ b.toBasis j hj _

/-- Conjugating a finite-Hilbert second quantization by the exterior unitary
implements the corresponding one-particle intertwiner in algebraic coordinates.
This keeps all Hilbert-space transports at the generic basis level. -/
theorem finiteHilbertMap_conj_dGamma_of_basis
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b₀ : Module.Basis Mode ℂ V) (b : OrthonormalBasis Mode ℂ H)
    (j : V →ₗ[ℂ] H) (hj : ∀ i, j (b₀ i) = b i)
    (e : H ≃ₗᵢ[ℂ] H) (f : V →ₗ[ℂ] V)
    (hf : e.toLinearEquiv.toLinearMap.comp j = j.comp f)
    (T S : V →ₗ[ℂ] V) (hTS : ∀ v, f (T v) = S (f v)) :
    (finiteHilbertMap b b e).conjStarAlgEquiv
        (finiteHilbertOperatorAlgEquiv b₀ (dGamma V T)) =
      finiteHilbertOperatorAlgEquiv b₀ (dGamma V S) := by
  let W := finiteHilbertMap b b e
  change W.conjStarAlgEquiv (finiteHilbertOperatorAlgEquiv b₀ (dGamma V T)) =
    finiteHilbertOperatorAlgEquiv b₀ (dGamma V S)
  have hMap (v : AlgebraicFock V) :
      W (finiteHilbertEquiv b₀ v) = finiteHilbertEquiv b₀ (ExteriorAlgebra.map f v) :=
    finiteHilbertMap_apply_of_basis b₀ b j hj e f hf v
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨z, hz⟩ := (finiteHilbertEquiv b₀).surjective (W.symm v)
  have hv : v = W (finiteHilbertEquiv b₀ z) := by
    rw [hz, W.apply_symm_apply]
  rw [hv, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, W.symm_apply_apply,
    finiteHilbertOperator_apply, hMap, hMap, finiteHilbertOperator_apply]
  exact congrArg (finiteHilbertEquiv b₀) (map_dGamma f T S hTS z)

end
end SecondQuantization.Fermionic.AlgebraicFock

namespace SecondQuantization.Fermionic

open scoped BigOperators

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Site : Type*} [LinearOrder Site] [Fintype Site]

/-- Bounded second quantization in canonical free-module coordinates.
The labels are arbitrary modes, not necessarily spatial sites. -/
abbrev boundedOneBodyOperator :
    ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) →ₗ⁅ℂ⁆
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ]
        Common.FiniteHilbertFock (Occupation Site)) :=
  AlgebraicFock.finiteHilbertDgamma Finsupp.basisSingleOne

/-! ## Matrix units and adjoints -/

/-- The bounded matrix-unit realization is the finite-Hilbert creation-annihilation bilinear. -/
private theorem boundedOneBodyMatrixUnit_eq_create_comp_annihilate (x y : Site) :
    boundedOneBodyOperator (Finsupp.matrixUnit x y) =
      finiteHilbertCreate x * finiteHilbertAnnihilate y := by
  change Common.finiteHilbertOperatorAlgEquiv
      (AlgebraicFock.occupationConjugate (Finsupp.basisSingleOne : Module.Basis Site ℂ (Site →₀ ℂ))
        (AlgebraicFock.dGamma ((Site →₀ ℂ)) (Finsupp.matrixUnit x y))) = _
  rw [AlgebraicFock.occupationConjugate_dGamma_matrixUnit,
    finiteHilbertCreate, finiteHilbertAnnihilate]
  exact map_mul (Common.finiteHilbertOperatorAlgEquiv (Config := Occupation Site))
      (create x) (annihilate y)

/-- On the one-particle occupation basis, the bounded second-quantized matrix unit sends the
singleton state at `y` to the singleton state at `x`. -/
@[simp]
theorem boundedOneBodyMatrixUnit_apply_singleton (x y : Site) :
    boundedOneBodyOperator (Finsupp.matrixUnit x y)
        (Common.finiteHilbertBasisState ({y} : Occupation Site)) =
      Common.finiteHilbertBasisState ({x} : Occupation Site) := by
  let b : Module.Basis Site ℂ (Site →₀ ℂ) := Finsupp.basisSingleOne
  rw [← AlgebraicFock.finiteHilbertEquiv_oneParticle_basis b y,
    ← AlgebraicFock.finiteHilbertEquiv_oneParticle_basis b x]
  change AlgebraicFock.finiteHilbertOperatorAlgEquiv b
    (AlgebraicFock.dGamma _ (Finsupp.matrixUnit x y))
    (AlgebraicFock.finiteHilbertEquiv b (AlgebraicFock.oneParticle _ (b y))) = _
  rw [AlgebraicFock.finiteHilbertOperator_dGamma_oneParticle]
  congr 2
  change Finsupp.single x (Finsupp.single y (1 : ℂ) y) = Finsupp.single x 1
  rw [Finsupp.single_eq_same]

/-- A bounded second-quantized matrix unit kills a one-particle singleton state whose occupied site
is not its source site. -/
@[simp]
theorem boundedOneBodyMatrixUnit_apply_singleton_of_ne (x y z : Site) (h : z ≠ y) :
    boundedOneBodyOperator (Finsupp.matrixUnit x y)
        (Common.finiteHilbertBasisState ({z} : Occupation Site)) = 0 := by
  let b : Module.Basis Site ℂ (Site →₀ ℂ) := Finsupp.basisSingleOne
  rw [← AlgebraicFock.finiteHilbertEquiv_oneParticle_basis b z]
  change AlgebraicFock.finiteHilbertOperatorAlgEquiv b
    (AlgebraicFock.dGamma _ (Finsupp.matrixUnit x y))
    (AlgebraicFock.finiteHilbertEquiv b (AlgebraicFock.oneParticle _ (b z))) = 0
  rw [AlgebraicFock.finiteHilbertOperator_dGamma_oneParticle]
  have hzero : Finsupp.matrixUnit (R := ℂ) x y (b z) = 0 := by
    change Finsupp.single x (Finsupp.single z (1 : ℂ) y) = 0
    rw [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_zero]
  rw [hzero, map_zero, map_zero]

/-- Taking the Hilbert-space adjoint reverses the oriented one-particle matrix unit. -/
@[simp]
theorem star_boundedOneBodyMatrixUnit (x y : Site) :
    star (boundedOneBodyOperator (Finsupp.matrixUnit x y)) = boundedOneBodyOperator (Finsupp.matrixUnit y x) := by
  rw [boundedOneBodyMatrixUnit_eq_create_comp_annihilate,
    boundedOneBodyMatrixUnit_eq_create_comp_annihilate]
  rw [star_mul, star_finiteHilbertAnnihilate, star_finiteHilbertCreate]

/-- A Hermitian coefficient matrix yields a self-adjoint Fock observable for any
assignment of its labels to modes. No injectivity of the assignment is needed. -/
theorem isSelfAdjoint_sum_boundedOneBodyMatrixUnit
    {Label : Type*} [Fintype Label] (site : Label → Site)
    (A : Matrix Label Label ℂ) (hA : A.IsHermitian) :
    IsSelfAdjoint
      (∑ i : Label, ∑ j : Label, A i j • boundedOneBodyOperator (Finsupp.matrixUnit (site i) (site j))) := by
  have hentry (i j : Label) : star (A j i) = A i j := by
    have h := congrArg (fun B : Matrix Label Label ℂ => B i j) hA.star_eq
    simpa [Matrix.conjTranspose_apply] using h
  rw [isSelfAdjoint_iff]
  simp only [star_sum, star_smul, star_boundedOneBodyMatrixUnit]
  rw [Finset.sum_comm]
  simp_rw [hentry]

end

end SecondQuantization.Fermionic
