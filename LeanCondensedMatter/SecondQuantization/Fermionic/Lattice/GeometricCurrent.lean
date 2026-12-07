import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.PeierlsContact
import LeanCondensedMatter.Math.Geometry.Lattice.Discrete

set_option linter.style.header false

/-!
# Geometric currents and Peierls families on finite lattices

A bond current becomes a spatial current component only after assigning positions to lattice sites
and selecting a measurement direction. For a real vector space `E`, site positions `rₓ : E`, and a
real linear functional `direction : E →ₗ[ℝ] ℝ`, the oriented bond coordinate is

```text
w_xy = direction (r_y - r_x).
```

It is antisymmetric under orientation reversal. The position-commutator definition equals the
half-sum over directed site pairs

```text
J_direction = 1/2 ∑ₓ ∑ᵧ w_xy J_xy.
```

For a uniform source in that direction, the chain rule gives one additional factor of `w_xy` in
the explicit current derivative, so the geometric contact operator is

```text
C_direction = 1/2 ∑ₓ ∑ᵧ w_xy² C_xy.
```

The mixed contact is defined by the double position commutator. Its bond-sum identity
supports the Peierls derivative and geometric covariance proofs. No frequency, adiabatic,
thermodynamic, or DC limits are taken.
-/

namespace SecondQuantization
namespace Fermionic
namespace Lattice

open scoped BigOperators

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable {Site E : Type*}
variable [AddCommGroup E] [Module ℝ E]

/-- Under affine site relabeling the translation cancels from each displacement.
The transformed directional functional is a pullback by the linear part. -/
private theorem bondCoordinate_comp_sitePermutation
    (geometry : LatticeGeometry Site E) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry.position (e x) = L (geometry.position x) + a)
    (direction : E →ₗ[ℝ] ℝ) (x y : Site) :
    geometry.bondCoordinate (direction.comp L) x y =
      geometry.bondCoordinate direction (e x) (e y) := by
  simp [LatticeGeometry.bondCoordinate, LatticeGeometry.bondDisplacement,
    LinearMap.comp_apply, hposition, map_sub]

variable [LinearOrder Site] [Fintype Site]

/-- Spatial charge current as a real-linear map of the measurement direction. -/
noncomputable def boundedDirectionalCurrent
    (geometry : LatticeGeometry Site E) (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) :=
  ((QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q •
    (boundedOneBodyOperator (Site := Site)).toLinearMap).restrictScalars ℝ).comp
    ((LieAlgebra.ad ℝ _ K.operator).comp geometry.directionalPosition)

/-- The position-derived current agrees with the geometric bond sum,
including the half factor for opposite orientations. -/
theorem boundedDirectionalCurrent_eq_bondSum
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    boundedDirectionalCurrent geometry ℏ q K direction =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (geometry.bondCoordinate direction x y : ℂ) • boundedBondCurrent ℏ q K x y := by
  symm
  change _ = QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q •
    boundedOneBodyOperator ⁅K.operator, geometry.directionalPosition direction⁆
  rw [geometry.lie_directionalPosition_eq_bondSum direction K]
  let D := (boundedOneBodyOperator (Site := Site)).toLinearMap
  change (2 : ℂ)⁻¹ •
      (∑ x : Site, ∑ y : Site,
        (geometry.bondCoordinate direction x y : ℂ) • boundedBondCurrent ℏ q K x y) =
    QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q •
      D ((2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (geometry.bondCoordinate direction x y : ℂ) • K.bondOperator x y)
  rw [map_smul, smul_comm (QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q)]
  congr 1
  simp only [map_sum, map_smul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_comm (QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q)]
  congr 1
  change boundedBondCurrent ℏ q K x y =
    QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q •
      boundedOneBodyOperator (K.bondOperator x y)
  rw [← boundedOneBodyOperator_oneParticleBondCurrent K ℏ q x y]
  change D (QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q • K.bondOperator x y) = _
  exact D.map_smul _ _

/-- Mixed geometric contact as a real-bilinear map of measured and source
directions, obtained from the double position commutator. -/
noncomputable def boundedMixedDirectionalContact
    (geometry : LatticeGeometry Site E) (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) →ₗ[ℝ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) :=
  let ad := (LieAlgebra.ad ℝ ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))).toLinearMap
  ((ad.compl₁₂ ((ad K.operator).comp geometry.directionalPosition)
    geometry.directionalPosition).flip).compr₂
    (((-(QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q) ^ 2) •
      (boundedOneBodyOperator (Site := Site)).toLinearMap).restrictScalars ℝ)

/-- The double-commutator contact agrees with the mixed geometric bond sum,
including both bond orientations. -/
theorem boundedMixedDirectionalContact_eq_bondSum
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    boundedMixedDirectionalContact geometry ℏ q K measured source =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        ((geometry.bondCoordinate measured x y : ℂ) *
          (geometry.bondCoordinate source x y : ℂ)) • boundedBondContact K ℏ q x y := by
  symm
  let X := geometry.directionalPosition measured
  let Y := geometry.directionalPosition source
  let w (x y : Site) := (geometry.bondCoordinate measured x y : ℂ)
  let u (x y : Site) := (geometry.bondCoordinate source x y : ℂ)
  let c := QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q
  let A (x y : Site) := (w x y * u x y) •
    boundedOneBodyOperator (K.amplitude x y • Finsupp.matrixUnit x y)
  have hentry (x y : Site) :
      ⁅⁅K.operator, Y⁆, X⁆ (Finsupp.single y 1) x =
        w x y * (u x y * K.amplitude x y) := by
    calc
      _ = w x y * ⁅K.operator, Y⁆ (Finsupp.single y 1) x := by
        simpa only [X, w, LatticeGeometry.directionalPosition, LinearMap.coe_mk, AddHom.coe_mk,
          LatticeGeometry.bondCoordinate, LatticeGeometry.bondDisplacement,
          map_sub, Complex.ofReal_sub] using
          Finsupp.lie_diagonalOperator_single_apply (⁅K.operator, Y⁆)
            (fun i => (measured (geometry.position i) : ℂ)) x y
      _ = _ := by
        change w x y * ⁅K.operator, geometry.directionalPosition source⁆
          (latticeKet y) x = _
        rw [geometry.lie_directionalPosition_latticeKet source K x y]
  have hcomm : boundedOneBodyOperator ⁅⁅K.operator, Y⁆, X⁆ =
      ∑ x : Site, ∑ y : Site, A x y := by
    rw [Finsupp.eq_sum_matrixUnit (⁅⁅K.operator, Y⁆, X⁆)]
    simp only [map_sum, map_smul, hentry, A, smul_smul, mul_assoc]
  have hpair (x y : Site) :
      (w x y * u x y) • boundedBondContact K ℏ q x y =
        (-c ^ 2) • (A x y + A y x) := by
    have hw : w y x = -w x y := by
      simp [w, LatticeGeometry.bondCoordinate, LatticeGeometry.bondDisplacement,
        map_sub, Complex.ofReal_sub, neg_sub]
    have hu : u y x = -u x y := by
      simp [u, LatticeGeometry.bondCoordinate, LatticeGeometry.bondDisplacement,
        map_sub, Complex.ofReal_sub, neg_sub]
    rw [boundedBondContact_eq_neg_sq_smul_peierlsBondHamiltonian_zero]
    simp only [boundedPeierlsBondHamiltonian, LocallyFiniteOperator.peierlsBondHamiltonian_zero,
      map_add, A, hw, hu, neg_mul_neg]
    change (w x y * u x y) • ((-c ^ 2) •
      (boundedOneBodyOperator (K.amplitude x y • Finsupp.matrixUnit x y) +
        boundedOneBodyOperator (K.amplitude y x • Finsupp.matrixUnit y x))) =
      (-c ^ 2) • ((w x y * u x y) •
        boundedOneBodyOperator (K.amplitude x y • Finsupp.matrixUnit x y) +
        (w x y * u x y) •
          boundedOneBodyOperator (K.amplitude y x • Finsupp.matrixUnit y x))
    module
  change (2 : ℂ)⁻¹ • (∑ x : Site, ∑ y : Site,
    (w x y * u x y) • boundedBondContact K ℏ q x y) =
      (-c ^ 2) • boundedOneBodyOperator ⁅⁅K.operator, Y⁆, X⁆
  rw [hcomm]
  simp only [hpair, ← Finset.smul_sum, Finset.sum_add_distrib]
  rw [show (∑ x : Site, ∑ y : Site, A y x) =
    ∑ x : Site, ∑ y : Site, A x y from Finset.sum_comm]
  module

/-- Mixed Peierls contacts are symmetric in their geometric directions. -/
theorem boundedMixedDirectionalContact_swap
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    boundedMixedDirectionalContact geometry ℏ q K measured source =
      boundedMixedDirectionalContact geometry ℏ q K source measured := by
  simp only [boundedMixedDirectionalContact_eq_bondSum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm]


/-- A hopping-preserving affine permutation transports the physical directional
current by the pullback of the measurement direction. The only operator-level
assumption is the implementation of site relabeling on bounded matrix units. -/
theorem boundedDirectionalCurrent_siteCovariance
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry.position (e x) = L (geometry.position x) + a)
    (Φ : (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) →ₗ[ℂ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site))
    (hK : ∀ x y, K.amplitude (e x) (e y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y))) :
    Φ (boundedDirectionalCurrent geometry ℏ q K (direction.comp L)) =
      boundedDirectionalCurrent geometry ℏ q K direction := by
  simp only [boundedDirectionalCurrent_eq_bondSum]
  simp only [map_smul, map_sum, boundedBondCurrent_siteCovariance K ℏ q e Φ hK hUnit]
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  refine Fintype.sum_equiv e _ _ ?_
  intro y
  rw [bondCoordinate_comp_sitePermutation geometry e L a hposition direction x y]

/-- The mixed Peierls contact transforms by the pullback in both directions.
Both geometric weights are transported by the same site permutation, while
the bond contact covariance follows from the hopping amplitudes and matrix units. -/
theorem boundedMixedDirectionalContact_siteCovariance
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry.position (e x) = L (geometry.position x) + a)
    (Φ : (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) →ₗ[ℂ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site))
    (hK : ∀ x y, K.amplitude (e x) (e y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y))) :
    Φ (boundedMixedDirectionalContact geometry ℏ q K (measured.comp L) (source.comp L)) =
      boundedMixedDirectionalContact geometry ℏ q K measured source := by
  simp only [boundedMixedDirectionalContact_eq_bondSum]
  simp only [map_smul, map_sum, boundedBondContact_siteCovariance K ℏ q e Φ hK hUnit]
  congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  refine Fintype.sum_equiv e _ _ ?_
  intro y
  rw [bondCoordinate_comp_sitePermutation geometry e L a hposition measured x y,
    bondCoordinate_comp_sitePermutation geometry e L a hposition source x y]

/-- Hermitian hopping and real physical parameters make every geometric current component
self-adjoint. -/
theorem isSelfAdjoint_boundedDirectionalCurrent
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (K : LocallyFiniteOperator ℂ Site) (hK : K.HasHermitianAmplitudes)
    (ℏ q : ℝ) :
    IsSelfAdjoint
      (boundedDirectionalCurrent geometry (ℏ : ℂ) (q : ℂ) K direction) := by
  have hJ : ∀ x y : Site,
      star (boundedBondCurrent (ℏ : ℂ) (q : ℂ) K x y) =
        boundedBondCurrent (ℏ : ℂ) (q : ℂ) K x y :=
    fun x y => (isSelfAdjoint_boundedBondCurrent_ofReal K hK ℏ q x y).star_eq
  rw [isSelfAdjoint_iff, boundedDirectionalCurrent_eq_bondSum]
  rw [star_smul]
  have hhalf : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
  rw [hhalf]
  congr 1
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [star_smul, hJ x y]
  have hw :
      star (geometry.bondCoordinate direction x y : ℂ) =
        (geometry.bondCoordinate direction x y : ℂ) := by
    simp
  rw [hw]


/-! ## Uniform geometric Peierls families

Each oriented bond sees the scaled source `A_xy = w_xy A`. The zero-source
Hamiltonian is the hopping operator, and the source derivatives are minus the
measured current and the mixed contact, respectively.
-/

/-- Uniform-direction Peierls Hamiltonian. Each bond sees the scaled source
`A_xy = w_xy A`; the factor `1/2` removes duplicate orientations. -/
noncomputable def boundedDirectionalPeierlsHamiltonian
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (A : ℂ) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  (2 : ℂ)⁻¹ •
    ∑ x : Site, ∑ y : Site,
      boundedPeierlsBondHamiltonian K ℏ q x y
        ((geometry.bondCoordinate direction x y : ℂ) * A)

/-- The zero-source geometric Peierls family is exactly the original hopping
Hamiltonian, including onsite contributions. -/
@[simp]
theorem boundedDirectionalPeierlsHamiltonian_zero
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    boundedDirectionalPeierlsHamiltonian geometry direction ℏ q K 0 =
      boundedHoppingHamiltonian K := by
  let D := (boundedOneBodyOperator (Site := Site)).toLinearMap
  let A := fun x y : Site => D (K.amplitude x y • Finsupp.matrixUnit x y)
  have hswap : (∑ x : Site, ∑ y : Site, A y x) =
      ∑ x : Site, ∑ y : Site, A x y := Finset.sum_comm
  have hH : boundedHoppingHamiltonian K = ∑ x : Site, ∑ y : Site, A x y := by
    change D K.operator = _
    rw [Finsupp.eq_sum_matrixUnit K.operator]
    simp only [LocallyFiniteOperator.operator_single, one_smul,
      LocallyFiniteOperator.amplitude, map_sum, A]
  unfold boundedDirectionalPeierlsHamiltonian
  simp only [mul_zero, boundedPeierlsBondHamiltonian, LocallyFiniteOperator.peierlsBondHamiltonian_zero,
    map_add]
  change (2 : ℂ)⁻¹ • (∑ x : Site, ∑ y : Site, (A x y + A y x)) = _
  rw [hH]
  simp only [Finset.sum_add_distrib, hswap]
  rw [← two_smul ℂ, smul_smul]
  norm_num

/-- Source-dependent current measured in one direction while the uniform Peierls
source couples along another direction. -/
noncomputable def boundedMixedDirectionalPeierlsCurrent
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (A : ℂ) :
    FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site :=
  (2 : ℂ)⁻¹ •
    ∑ x : Site, ∑ y : Site,
      (geometry.bondCoordinate measured x y : ℂ) •
        boundedPeierlsBondCurrent K ℏ q x y
          ((geometry.bondCoordinate source x y : ℂ) * A)

/-- At zero source the measured current is independent of the source direction. -/
@[simp]
theorem boundedMixedDirectionalPeierlsCurrent_zero
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    boundedMixedDirectionalPeierlsCurrent geometry measured source ℏ q K 0 =
      boundedDirectionalCurrent geometry ℏ q K measured := by
  simp [boundedMixedDirectionalPeierlsCurrent, boundedDirectionalCurrent_eq_bondSum]

/-- The global geometric Peierls Hamiltonian differentiates to minus the directional current. -/
theorem hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_zero
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    HasAlgebraicDerivAt
      (boundedDirectionalPeierlsHamiltonian geometry direction ℏ q K)
      (-boundedDirectionalCurrent geometry ℏ q K direction) 0 := by
  have hsum := HasAlgebraicDerivAt.sum (Finset.univ : Finset Site)
    (fun x _ => HasAlgebraicDerivAt.sum (Finset.univ : Finset Site) (fun y _ =>
      (hasAlgebraicDerivAt_boundedPeierlsBondHamiltonian_zero K ℏ q x y).comp_const_mul_zero
        (geometry.bondCoordinate direction x y : ℂ)))
  have hscaled := hsum.const_smul ((2 : ℂ)⁻¹)
  unfold boundedDirectionalPeierlsHamiltonian
  rw [boundedDirectionalCurrent_eq_bondSum]
  simpa [smul_neg, Finset.sum_neg_distrib] using hscaled

/-- The Heisenberg derivative of a source-independent bounded observable has
an explicit Peierls-source variation given by the same commutator with the
negative charge-current source. This holds for spin displacement and any
other fixed observable. -/
theorem hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_commutator_zero
    (geometry : LatticeGeometry Site E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) (c : ℂ)
    (D : FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) :
    HasAlgebraicDerivAt
      (fun A => c • ⁅boundedDirectionalPeierlsHamiltonian geometry direction ℏ q K A, D⁆)
      (c • ⁅-boundedDirectionalCurrent geometry ℏ q K direction, D⁆) 0 := by
  let L : (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) →ₗ[ℂ]
      (FiniteLatticeHilbertFock Site →L[ℂ] FiniteLatticeHilbertFock Site) :=
    c • ((LinearMap.mul ℂ _).flip D - LinearMap.mul ℂ _ D)
  change HasAlgebraicDerivAt
    (fun A => L (boundedDirectionalPeierlsHamiltonian geometry direction ℏ q K A))
    (L (-boundedDirectionalCurrent geometry ℏ q K direction)) 0
  exact (hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_zero
    geometry direction ℏ q K).map L

/-- Differentiating a measured current along an independent Peierls source gives the mixed contact. -/
theorem hasAlgebraicDerivAt_boundedMixedDirectionalPeierlsCurrent_zero
    (geometry : LatticeGeometry Site E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : LocallyFiniteOperator ℂ Site) :
    HasAlgebraicDerivAt
      (boundedMixedDirectionalPeierlsCurrent geometry measured source ℏ q K)
      (boundedMixedDirectionalContact geometry ℏ q K measured source) 0 := by
  have hsum := HasAlgebraicDerivAt.sum (Finset.univ : Finset Site)
    (fun x _ => HasAlgebraicDerivAt.sum (Finset.univ : Finset Site) (fun y _ =>
      ((hasAlgebraicDerivAt_boundedPeierlsBondCurrent_zero K ℏ q x y).comp_const_mul_zero
        (geometry.bondCoordinate source x y : ℂ)).const_smul
        (geometry.bondCoordinate measured x y : ℂ)))
  have hscaled := hsum.const_smul ((2 : ℂ)⁻¹)
  unfold boundedMixedDirectionalPeierlsCurrent
  rw [boundedMixedDirectionalContact_eq_bondSum]
  simpa only [smul_smul] using hscaled

end
end Lattice
end Fermionic
end SecondQuantization
