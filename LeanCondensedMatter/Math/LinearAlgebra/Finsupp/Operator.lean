import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Coordinate operators on free modules

Matrix units are coordinate insertion composed with coordinate evaluation; diagonal
endomorphisms act by pointwise multiplication. Both constructions apply to arbitrary
index types, with finite-index expansions where available. The matrix-entry and bond
identities use ordinary free-module endomorphisms; local continuity on infinite
indices requires a finite incident set only at the selected site.
-/

namespace Finsupp

/-- A linear operator acts coordinatewise by its matrix coefficients on any finite set
containing the input vector's support. -/
theorem linearMap_apply_eq_finsetSum_of_support_subset
    {R ι κ : Type*} [CommSemiring R]
    (A : (ι →₀ R) →ₗ[R] (κ →₀ R))
    (x : ι →₀ R) (S : Finset ι) (hx : x.support ⊆ S) (m : κ) :
    A x m = ∑ k ∈ S, A (Finsupp.single k 1) m * x k := by
  have h : x = ∑ k ∈ S, x k • Finsupp.single k (1 : R) :=
    (Finsupp.basisSingleOne.linearCombination_repr x).symm.trans
      (linearCombination_apply_of_mem_supported R (s := S) (l := x) hx)
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, mul_comm]

variable {R ι : Type*} [CommSemiring R]

/-- Send the coordinate at `j` to the coordinate at `i`, annihilating the others. -/
noncomputable abbrev matrixUnit (i j : ι) : (ι →₀ R) →ₗ[R] (ι →₀ R) :=
  (Finsupp.lsingle i).comp (Finsupp.lapply j)

/-- Block-diagonal action on an arbitrary family of finite internal spaces.
The equivalence identifies each mode with its block and internal label.
Only the internal index is finite: every basis vector is sent to a finite sum
inside its own block, so no finiteness or geometry of the block index is needed. -/
noncomputable def blockDiagonalLinear
    {Block Internal : Type*} [Fintype Internal]
    (label : Block × Internal ≃ ι) :
    (Block → Matrix Internal Internal R) →ₗ[R] ((ι →₀ R) →ₗ[R] (ι →₀ R)) :=
  (Finsupp.llift (ι →₀ R) R R ι).toLinearMap.comp
    (LinearMap.pi fun p : ι => ∑ a : Internal,
      (Finsupp.lsingle (R := R) (label ((label.symm p).1, a))).comp
        ((Matrix.entryLinearMap R R a (label.symm p).2).comp
          (LinearMap.proj (R := R) (label.symm p).1)))

/-- A coordinate vector is acted on by its own internal block. -/
theorem blockDiagonalLinear_single
    {Block Internal : Type*} [Fintype Internal]
    (label : Block × Internal ≃ ι) (S : Block → Matrix Internal Internal R)
    (x : Block) (b : Internal) (r : R) :
    blockDiagonalLinear label S (Finsupp.single (label (x, b)) r) =
      ∑ a : Internal, Finsupp.single (label (x, a)) (S x a b * r) := by
  simp [blockDiagonalLinear, Finsupp.sum_single_index, LinearMap.sum_apply,
    Finset.smul_sum, smul_single, -single_mul, mul_comm r]

/-- The block action preserves composition, without any finiteness condition
on the block labels. -/
theorem blockDiagonalLinear_mul
    {Block Internal : Type*} [Fintype Internal]
    (label : Block × Internal ≃ ι) (A B : Block → Matrix Internal Internal R) :
    blockDiagonalLinear label (A * B) =
      blockDiagonalLinear label A * blockDiagonalLinear label B := by
  apply Finsupp.basisSingleOne.ext
  intro i
  obtain ⟨⟨x, b⟩, rfl⟩ := label.surjective i
  simp only [coe_basisSingleOne, mul_apply_eq_comp, blockDiagonalLinear_single,
    map_sum, mul_one, Pi.mul_apply, Matrix.mul_apply, single_finsetSum]
  rw [Finset.sum_comm]

/-- Operators acting on separate factors of a finite product commute. -/
theorem blockDiagonalLinear_commute_swap
    {Block Internal : Type*} [Fintype Block] [Fintype Internal]
    (label : Block × Internal ≃ ι) (A : Matrix Block Block R) (B : Matrix Internal Internal R) :
    Commute (blockDiagonalLinear ((Equiv.prodComm _ _).trans label) (fun _ => A))
      (blockDiagonalLinear label (fun _ => B)) := by
  let swap := (Equiv.prodComm _ _).trans label
  let T := blockDiagonalLinear swap (fun _ => A)
  let S := blockDiagonalLinear label (fun _ => B)
  change T * S = S * T
  apply Finsupp.basisSingleOne.ext
  intro i
  obtain ⟨⟨x, b⟩, rfl⟩ := label.surjective i
  change T (S (single (label (x, b)) 1)) = S (T (single (label (x, b)) 1))
  have ht (a : Internal) (r : R) :
      T (single (label (x, a)) r) = ∑ y, single (label (y, a)) (A y x * r) :=
    blockDiagonalLinear_single swap (fun _ => A) a x r
  simp only [S, blockDiagonalLinear_single, map_sum, ht, mul_one]
  rw [Finset.sum_comm]
  simp only [mul_comm (A _ x)]

/-- Matrix entries of the block-diagonal action, also for infinitely many blocks. -/
theorem blockDiagonalLinear_entry
    {Block Internal : Type*} [Fintype Internal] [DecidableEq Block]
    (label : Block × Internal ≃ ι) (S : Block → Matrix Internal Internal R)
    (x y : Block) (a b : Internal) :
    blockDiagonalLinear label S (Finsupp.single (label (y, b)) 1) (label (x, a)) =
      if x = y then S y a b else 0 := by
  classical
  simp only [blockDiagonalLinear_single, mul_one, Finsupp.finsetSum_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl, Finset.sum_eq_single a]
    · simp
    · intro c _ hca
      apply Finsupp.single_eq_of_ne
      intro he
      exact hca (congrArg Prod.snd (label.injective he)).symm
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro c _
    apply Finsupp.single_eq_of_ne
    intro he
    exact h (congrArg Prod.fst (label.injective he))

/-- Every endomorphism of a finite free module is the sum of its matrix units
weighted by its coordinate entries. -/
theorem eq_sum_matrixUnit [Fintype ι] (A : (ι →₀ R) →ₗ[R] (ι →₀ R)) :
    A = ∑ i : ι, ∑ j : ι, A (Finsupp.single j 1) i • matrixUnit i j := by
  classical
  apply Finsupp.basisSingleOne.ext
  intro j
  simp only [Finsupp.coe_basisSingleOne]
  ext i
  simp [LinearMap.sum_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

/-- The matrix-unit expansion with both orientations of every pair retained.
This is an ordinary finite sum identity, including the diagonal terms. -/
theorem eq_half_sum_matrixUnit_add_swap {S : Type*} [Field S] [NeZero (2 : S)]
    [Fintype ι] (A : (ι →₀ S) →ₗ[S] (ι →₀ S)) :
    A = (2 : S)⁻¹ • ∑ x : ι, ∑ y : ι,
      (A (Finsupp.single y 1) x • matrixUnit x y +
        A (Finsupp.single x 1) y • matrixUnit y x) := by
  let B (x y : ι) : (ι →₀ S) →ₗ[S] (ι →₀ S) :=
    A (Finsupp.single y 1) x • matrixUnit x y
  change A = (2 : S)⁻¹ • ∑ x : ι, ∑ y : ι, (B x y + B y x)
  simp only [Finset.sum_add_distrib]
  rw [show (∑ x : ι, ∑ y : ι, B y x) = ∑ x : ι, ∑ y : ι, B x y
    from Finset.sum_comm, ← two_smul S, smul_smul,
    inv_mul_cancel₀ (NeZero.ne (2 : S)), one_smul]
  exact eq_sum_matrixUnit A

end Finsupp

namespace Finsupp

variable {R Config : Type*} [CommSemiring R]

/-- Pointwise scalar multiplication defines an algebra representation on a free module. -/
noncomputable def diagonalOperator :
    (Config → R) →ₐ[R] ((Config →₀ R) →ₗ[R] (Config →₀ R)) := by
  letI : SMulCommClass (Config → R) R (Config →₀ R) :=
    ⟨fun a r x => Finsupp.ext fun i => by
      change a i * (r * x i) = r * (a i * x i)
      exact mul_left_comm _ _ _⟩
  exact Algebra.lsmul R R (Config →₀ R)

/-- Diagonal endomorphisms multiply each coordinate by its specified scalar. -/
theorem diagonalOperator_apply (a : Config → R) (x : Config →₀ R) (c : Config) :
    diagonalOperator a x c = a c * x c :=
  rfl

@[simp]
theorem diagonalOperator_single (a : Config → R) (c : Config) :
    diagonalOperator a (Finsupp.single c 1) = a c • Finsupp.single c 1 := by
  classical
  ext i
  rw [diagonalOperator_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : i = c
  · subst i
    rfl
  · rw [Finsupp.single_eq_of_ne h, mul_zero, mul_zero]

/-- Left and right diagonal multiplication rescale the target and source
coordinates, respectively. No finite-index or invertibility assumption is needed. -/
theorem diagonalOperator_mul_mul_diagonalOperator_single_apply
    (a b : Config → R) (K : (Config →₀ R) →ₗ[R] (Config →₀ R)) (x y : Config) :
    (diagonalOperator a * (K * diagonalOperator b)) (Finsupp.single y 1) x =
      (a x * b y) * K (Finsupp.single y 1) x := by
  rw [Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp,
    LinearMap.comp_apply, diagonalOperator_single, map_smul,
    diagonalOperator_apply, Finsupp.smul_apply, smul_eq_mul, mul_assoc]

/-- The representation recovers the scalar family from its action on basis vectors. -/
theorem diagonalOperator_injective :
    Function.Injective (diagonalOperator (R := R) (Config := Config)) := by
  intro a b h
  funext c
  have hc := congrArg (fun A : (Config →₀ R) →ₗ[R] (Config →₀ R) =>
    A (Finsupp.single c 1) c) h
  simpa [diagonalOperator_apply] using hc

/-- Project onto the modes belonging to one fiber of a site-label map.
The mode type and the number of modes at each site need not be finite. -/
noncomputable def fiberProjection {Site : Type*} [DecidableEq Site]
    (siteOf : Config → Site) (x : Site) : (Config →₀ R) →ₗ[R] (Config →₀ R) :=
  diagonalOperator (fun i => if siteOf i = x then 1 else 0)

/-- A finite partition of the modes resolves the identity, even when the
mode type itself is infinite. -/
theorem sum_fiberProjection {Site : Type*} [Fintype Site] [DecidableEq Site]
    (siteOf : Config → Site) :
    (∑ x : Site, fiberProjection (R := R) siteOf x) = 1 := by
  unfold fiberProjection
  rw [← map_sum]
  have h : (∑ x : Site, (fun i : Config => if siteOf i = x then (1 : R) else 0)) = 1 := by
    funext i
    simp [Finset.sum_apply]
  rw [h, map_one]

/-- A diagonal endomorphism of a finite free module is the weighted sum of its
diagonal matrix units. -/
theorem diagonalOperator_eq_sum_matrixUnit [Fintype Config] (a : Config → R) :
    diagonalOperator a = ∑ i : Config, a i • matrixUnit i i := by
  classical
  apply LinearMap.ext
  intro v
  apply Finsupp.ext
  intro i
  simp [diagonalOperator_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
    Finsupp.single_apply, mul_ite]

/-- For an injectively labelled diagonal operator, the eigenspace at a label is the range
of the corresponding coordinate projection. No finite-index hypothesis is needed. -/
theorem eigenspace_diagonalOperator_eq_range_fiberProjection
    {K Grade : Type*} [Field K] [DecidableEq Grade]
    (g : Config → Grade) (a : Grade → K) (ha : Function.Injective a) (n : Grade) :
    Module.End.eigenspace (diagonalOperator (a ∘ g)) (a n) =
      LinearMap.range (fiberProjection (R := K) g n) := by
  classical
  ext x
  rw [Module.End.mem_eigenspace_iff, LinearMap.mem_range]
  constructor
  · intro hx
    refine ⟨x, ?_⟩
    ext i
    have hc : a (g i) * x i = a n * x i := congrArg (fun y : Config →₀ K => y i) hx
    rcases mul_eq_mul_right_iff.mp hc with he | hz
    · simp [fiberProjection, diagonalOperator_apply, ha he]
    · simp [fiberProjection, diagonalOperator_apply, hz]
  · rintro ⟨y, rfl⟩
    ext i
    by_cases hi : g i = n <;>
      simp [fiberProjection, diagonalOperator_apply, Finsupp.smul_apply, hi]

section CommRing

variable {S ι : Type*} [CommRing S]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the coordinate basis, the commutator with a diagonal endomorphism is
entrywise multiplication by the difference of the diagonal coefficients.
No finiteness or locality hypothesis on the endomorphism is needed. -/
theorem lie_diagonalOperator_single_apply
    (A : (ι →₀ S) →ₗ[S] (ι →₀ S)) (d : ι → S) (i j : ι) :
    ⁅A, diagonalOperator d⁆ (Finsupp.single j 1) i =
      (d j - d i) * A (Finsupp.single j 1) i := by
  change (A (diagonalOperator d (Finsupp.single j 1)) -
    diagonalOperator d (A (Finsupp.single j 1))) i = _
  rw [Finsupp.sub_apply, diagonalOperator_single, map_smul, Finsupp.smul_apply,
    diagonalOperator_apply, smul_eq_mul, sub_mul]

/-- A diagonal test commutator is the weighted sum of oriented matrix-entry pairs.
Only the finite coordinate index is required, not a chosen incident set. -/
theorem lie_diagonalOperator_eq_bondSum {S : Type*} [Field S] [NeZero (2 : S)]
    [Fintype ι] (A : (ι →₀ S) →ₗ[S] (ι →₀ S)) (f : ι → S) :
    ⁅A, diagonalOperator f⁆ =
      (2 : S)⁻¹ • ∑ x : ι, ∑ y : ι, (f y - f x) •
        (A (Finsupp.single y 1) x • matrixUnit x y -
          A (Finsupp.single x 1) y • matrixUnit y x) := by
  rw [eq_half_sum_matrixUnit_add_swap ⁅A, diagonalOperator f⁆]
  simp only [lie_diagonalOperator_single_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  module

end CommRing

end Finsupp

open scoped BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

namespace LinearMap

section Semiring

variable {R Site : Type*} [CommSemiring R]

/-- Matrix entry in the canonical coordinate basis (target x, source y). -/
noncomputable abbrev amplitude (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) : R :=
  K (Finsupp.single y 1) x

/-- The ordinary linear endomorphism determined by a finite matrix. -/
noncomputable def ofFiniteAmplitudes [Fintype Site] (A : Site → Site → R) :
    (Site →₀ R) →ₗ[R] (Site →₀ R) :=
  (Finsupp.lift (Site →₀ R) R Site)
    (fun y => Finsupp.equivFunOnFinite.symm (fun x => A x y))

@[simp]
theorem ofFiniteAmplitudes_apply [Fintype Site] (A : Site → Site → R) (x y : Site) :
    (ofFiniteAmplitudes A).amplitude x y = A x y := by
  classical
  simp [amplitude, ofFiniteAmplitudes, Finsupp.lift_apply]

/-- Hermiticity of the coefficient matrix. -/
def HasHermitianAmplitudes [Star R] (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) : Prop :=
  ∀ x y : Site, star (K.amplitude x y) = K.amplitude y x

end Semiring

section Ring

variable {R Site : Type*} [CommRing R]

/-- The antisymmetric pair of matrix elements at indices `x` and `y`:

`h_xy |x⟩⟨y| - h_yx |y⟩⟨x|`.
-/
noncomputable def bondOperator (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) :
    (Site →₀ R) →ₗ[R] (Site →₀ R) :=
  K.amplitude x y • Finsupp.matrixUnit x y - K.amplitude y x • Finsupp.matrixUnit y x

/-- The coordinate bond operator is the antisymmetric pair of site-projected
Hamiltonian terms. No finite-site or locality assumption is needed. -/
theorem bondOperator_eq_projected (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) :
    K.bondOperator x y =
      Finsupp.matrixUnit x x * K * Finsupp.matrixUnit y y -
        Finsupp.matrixUnit y y * K * Finsupp.matrixUnit x x := by
  classical
  have h (a b : Site) :
      (Finsupp.matrixUnit a a : (Site →₀ R) →ₗ[R] (Site →₀ R)) * K *
        Finsupp.matrixUnit b b = K.amplitude a b • Finsupp.matrixUnit a b := by
    apply LinearMap.ext
    intro v
    change Finsupp.single a (K (Finsupp.single b (v b)) a) =
      K.amplitude a b • Finsupp.single a (v b)
    have hs : Finsupp.single b (v b) = (v b) • Finsupp.single b (1 : R) := by
      ext z
      by_cases hz : b = z <;> simp [hz]
    rw [hs, map_smul]
    ext z
    by_cases hz : a = z <;>
      simp [Finsupp.smul_apply, smul_eq_mul, hz, mul_comm]
  simp only [bondOperator, h]

/-- Reversing the bond orientation negates the one-particle bond operator. -/
theorem bondOperator_swap (K : (Site →₀ R) →ₗ[R] (Site →₀ R)) (x y : Site) :
    K.bondOperator y x = -K.bondOperator x y := by
  simp [bondOperator]

/-- The commutator with a diagonal matrix unit is the negative finite sum of antisymmetric pairs. -/
theorem lie_matrixUnit_self (K : (Site →₀ R) →ₗ[R] (Site →₀ R))
    (x : Site) (incident : Finset Site)
    (hincident : ∀ y ∉ incident, K.amplitude x y = 0 ∧ K.amplitude y x = 0) :
    ⁅K, (Finsupp.matrixUnit (R := R) x x)⁆ =
      -∑ y ∈ incident, K.bondOperator x y := by
  classical
  let column (y : Site) := K (Finsupp.single y 1)
  have hsingle (y : Site) (c : R) :
      K (Finsupp.single y c) = c • column y := by
    change K (Finsupp.single y c) = c • K (Finsupp.single y 1)
    rw [← map_smul]
    congr 1
    ext z
    simp [Finsupp.single_apply]
  simp only [LieRing.of_associative_ring_bracket, Module.End.mul_eq_comp,
    bondOperator, amplitude, Finset.sum_sub_distrib, neg_sub]
  apply Finsupp.basisSingleOne.ext
  intro z
  simp only [Finsupp.coe_basisSingleOne]
  ext i
  simp only [LinearMap.sub_apply, Finsupp.sub_apply]
  congr 1
  · by_cases hz : z = x
    · subst z
      by_cases hi : i ∈ incident
      · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi]
      · have hzero : column x i = 0 := (hincident i hi).2
        simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, hi, hzero]
    · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Ne.symm hz]
  · by_cases hi : x = i
    · subst i
      by_cases hz : z ∈ incident
      · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz]
      · have hzero : column z x = 0 := (hincident z hz).1
        simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
          Finsupp.single_apply, mul_ite, hz, hzero]
    · simp [hsingle, LinearMap.comp_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
        Finsupp.single_apply, hi]


end Ring

end LinearMap
