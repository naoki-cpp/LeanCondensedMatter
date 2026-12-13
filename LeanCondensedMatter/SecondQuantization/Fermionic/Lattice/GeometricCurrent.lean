import LeanCondensedMatter.Math.LinearAlgebra.Finsupp.Operator
import LeanCondensedMatter.SecondQuantization.Fermionic.Lattice.PeierlsContact
import LeanCondensedMatter.Math.Geometry.Lattice.Discrete
import LeanCondensedMatter.Math.Analysis.ConservationLaw.FluxBalanceLaw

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
    (geometry : Site → E) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry (e x) = L (geometry x) + a)
    (direction : E →ₗ[ℝ] ℝ) (x y : Site) :
    SiteGeometry.bondCoordinate geometry (direction.comp L) x y =
      SiteGeometry.bondCoordinate geometry direction (e x) (e y) := by
  simp [SiteGeometry.bondCoordinate,
    LinearMap.comp_apply, hposition, map_sub]

variable [LinearOrder Site] [Fintype Site]

/-- Spatial charge current as a real-linear map of the measurement direction. -/
noncomputable def boundedDirectionalCurrent
    (geometry : Site → E) (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) :=
  ((QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q •
    (boundedOneBodyOperator (Site := Site)).toLinearMap).restrictScalars ℝ).comp
    ((LieAlgebra.ad ℝ _ K).comp (SiteGeometry.directionalPosition geometry))

/-- The position-derived current agrees with the geometric bond sum,
including the half factor for opposite orientations. -/
theorem boundedDirectionalCurrent_eq_bondSum
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    boundedDirectionalCurrent geometry ℏ q K direction =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (SiteGeometry.bondCoordinate geometry direction x y : ℂ) • boundedBondCurrent ℏ q K x y := by
  let f : Site → ℂ := fun x => (direction (geometry x) : ℂ)
  let B := K.oneParticleChargeFluxBalance ℏ q
  let D := (boundedOneBodyOperator (Site := Site)).toLinearMap
  have hbal : (Complex.I / ℏ) • ⁅K, q • Finsupp.diagonalOperator f⁆ =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (f y - f x) • K.oneParticleBondCurrent ℏ q x y := by
    calc
      _ = B.transport f + B.source f :=
        congrArg (fun L : (Site → ℂ) →ₗ[ℂ] ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) =>
          L f) B.balance
      _ = _ := by
        change ConservationLaw.pairFlux (K.oneParticleBondCurrent ℏ q)
          (ConservationLaw.pairDifference f) + 0 = _
        simp only [add_zero, ConservationLaw.pairFlux_apply, ConservationLaw.pairDifference,
          LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.proj_apply]
  have h := congrArg D hbal
  simp only [lie_smul, smul_smul, map_smul, map_sum] at h
  have hc : (Complex.I / ℏ) * q = QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q := by
    unfold QuantumTheory.PeierlsPhase.peierlsCoupling
    ring
  rw [hc] at h
  change QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q •
    D ⁅K, Finsupp.diagonalOperator f⁆ = _
  simpa only [f, ← Complex.ofReal_sub, SiteGeometry.bondCoordinate, map_sub, D, LieHom.coe_toLinearMap,
    boundedBondCurrent] using h

/-- Mixed geometric contact as a real-bilinear map of measured and source
directions, obtained from the double position commutator. -/
noncomputable def boundedMixedDirectionalContact
    (geometry : Site → E) (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (E →ₗ[ℝ] ℝ) →ₗ[ℝ]
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) :=
  let ad := (LieAlgebra.ad ℝ ((Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ))).toLinearMap
  ((ad.compl₁₂ ((ad K).comp (SiteGeometry.directionalPosition geometry))
    (SiteGeometry.directionalPosition geometry)).flip).compr₂
    (((-(QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q) ^ 2) •
      (boundedOneBodyOperator (Site := Site)).toLinearMap).restrictScalars ℝ)

/-- The double-commutator contact agrees with the mixed geometric bond sum,
including both bond orientations. -/
theorem boundedMixedDirectionalContact_eq_bondSum
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    boundedMixedDirectionalContact geometry ℏ q K measured source =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        ((SiteGeometry.bondCoordinate geometry measured x y : ℂ) *
          (SiteGeometry.bondCoordinate geometry source x y : ℂ)) • boundedBondContact K ℏ q x y := by
  let D := (boundedOneBodyOperator (Site := Site)).toLinearMap
  have h := congrArg D (K.oneParticleMixedTestContact_eq_bondSum
    (fun x => (measured (geometry x) : ℂ))
    (fun x => (source (geometry x) : ℂ)) ℏ q)
  simp only [map_smul, map_sum, ← Complex.ofReal_sub] at h
  change (-(QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q) ^ 2) •
    D ⁅⁅K, Finsupp.diagonalOperator
      (fun x => (source (geometry x) : ℂ))⁆,
      Finsupp.diagonalOperator (fun x => (measured (geometry x) : ℂ))⁆ = _
  simpa only [SiteGeometry.bondCoordinate,
    map_sub, D, LieHom.coe_toLinearMap, boundedBondContact] using h

/-- Mixed Peierls contacts are symmetric in their geometric directions. -/
theorem boundedMixedDirectionalContact_swap
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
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
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry (e x) = L (geometry x) + a)
    (Φ : (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) →ₗ[ℂ]
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)))
    (hK : ∀ x y, K.amplitude (e x) (e y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y))) :
    Φ (boundedDirectionalCurrent geometry ℏ q K (direction.comp L)) =
      boundedDirectionalCurrent geometry ℏ q K direction := by
  simp only [boundedDirectionalCurrent_eq_bondSum]
  simpa only [ConservationLaw.pairFlux_apply] using
    ConservationLaw.map_pairFlux_of_equiv e Φ
    (boundedBondCurrent ℏ q K) (boundedBondCurrent ℏ q K)
    (fun x y => (SiteGeometry.bondCoordinate geometry (direction.comp L) x y : ℂ))
    (fun x y => (SiteGeometry.bondCoordinate geometry direction x y : ℂ))
    (boundedBondCurrent_siteCovariance K ℏ q e Φ hK hUnit)
    (fun x y => congrArg (fun r : ℝ => (r : ℂ))
      (bondCoordinate_comp_sitePermutation geometry e L a hposition direction x y))

/-- The mixed Peierls contact transforms by the pullback in both directions.
Both geometric weights are transported by the same site permutation, while
the bond contact covariance follows from the hopping amplitudes and matrix units. -/
theorem boundedMixedDirectionalContact_siteCovariance
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (e : Equiv.Perm Site)
    (L : E →ₗ[ℝ] E) (a : E)
    (hposition : ∀ x, geometry (e x) = L (geometry x) + a)
    (Φ : (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)) →ₗ[ℂ]
      (Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site)))
    (hK : ∀ x y, K.amplitude (e x) (e y) = K.amplitude x y)
    (hUnit : ∀ x y, Φ (boundedOneBodyOperator (Finsupp.matrixUnit x y)) =
      boundedOneBodyOperator (Finsupp.matrixUnit (e x) (e y))) :
    Φ (boundedMixedDirectionalContact geometry ℏ q K (measured.comp L) (source.comp L)) =
      boundedMixedDirectionalContact geometry ℏ q K measured source := by
  simp only [boundedMixedDirectionalContact_eq_bondSum]
  simpa only [ConservationLaw.pairFlux_apply] using
    ConservationLaw.map_pairFlux_of_equiv e Φ
    (boundedBondContact K ℏ q) (boundedBondContact K ℏ q)
    (fun x y => (SiteGeometry.bondCoordinate geometry (measured.comp L) x y : ℂ) *
      (SiteGeometry.bondCoordinate geometry (source.comp L) x y : ℂ))
    (fun x y => (SiteGeometry.bondCoordinate geometry measured x y : ℂ) *
      (SiteGeometry.bondCoordinate geometry source x y : ℂ))
    (boundedBondContact_siteCovariance K ℏ q e Φ hK hUnit)
    (fun x y => by rw [bondCoordinate_comp_sitePermutation geometry e L a hposition measured x y,
      bondCoordinate_comp_sitePermutation geometry e L a hposition source x y])

/-- Hermitian hopping and real physical parameters make every geometric current component
self-adjoint. -/
theorem isSelfAdjoint_boundedDirectionalCurrent
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (hK : K.HasHermitianAmplitudes)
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
      star (SiteGeometry.bondCoordinate geometry direction x y : ℂ) =
        (SiteGeometry.bondCoordinate geometry direction x y : ℂ) := by
    simp
  rw [hw]


/-! ## Uniform geometric Peierls families

Each oriented bond sees the scaled source `A_xy = w_xy A`. The zero-source
Hamiltonian is the hopping operator, and the source derivatives are minus the
measured current and the mixed contact, respectively.
-/

/-- Uniform-direction Peierls Hamiltonian, obtained by diagonal conjugation
before the bounded one-body realization. The source is an exact coordinate difference. -/
noncomputable def boundedDirectionalPeierlsHamiltonian
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (A : ℂ) :
    Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site) :=
  boundedOneBodyOperator
    (K.peierlsDiagonalHamiltonian (fun x => (direction (geometry x) : ℂ)) ℏ q A)

/-- The zero-source geometric Peierls family is exactly the original hopping
Hamiltonian, including onsite contributions. -/
@[simp]
theorem boundedDirectionalPeierlsHamiltonian_zero
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    boundedDirectionalPeierlsHamiltonian geometry direction ℏ q K 0 =
      boundedHoppingHamiltonian K := by
  simp only [boundedDirectionalPeierlsHamiltonian, LinearMap.peierlsDiagonalHamiltonian_zero,
    boundedHoppingHamiltonian]

/-- Source-dependent current measured in one direction while the uniform Peierls
source couples along another direction. -/
noncomputable def boundedMixedDirectionalPeierlsCurrent
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (A : ℂ) :
    Common.FiniteHilbertFock (Occupation Site) →L[ℂ] Common.FiniteHilbertFock (Occupation Site) :=
  boundedDirectionalCurrent geometry ℏ q
    (K.peierlsDiagonalHamiltonian (fun x => (source (geometry x) : ℂ)) ℏ q A) measured

/-- The commutator current of the conjugated hopping retains the original
geometrically weighted Peierls bond-current formula. -/
theorem boundedMixedDirectionalPeierlsCurrent_eq_bondSum
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) (A : ℂ) :
    boundedMixedDirectionalPeierlsCurrent geometry measured source ℏ q K A =
      (2 : ℂ)⁻¹ • ∑ x : Site, ∑ y : Site,
        (SiteGeometry.bondCoordinate geometry measured x y : ℂ) •
          boundedPeierlsBondCurrent K ℏ q x y
            ((SiteGeometry.bondCoordinate geometry source x y : ℂ) * A) := by
  simp only [boundedMixedDirectionalPeierlsCurrent, boundedDirectionalCurrent_eq_bondSum,
    boundedBondCurrent, LinearMap.peierlsDiagonalHamiltonian_bondCurrent,
    boundedPeierlsBondCurrent, SiteGeometry.bondCoordinate, map_sub, Complex.ofReal_sub]

/-- At zero source the measured current is independent of the source direction. -/
@[simp]
theorem boundedMixedDirectionalPeierlsCurrent_zero
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    boundedMixedDirectionalPeierlsCurrent geometry measured source ℏ q K 0 =
      boundedDirectionalCurrent geometry ℏ q K measured := by
  simp only [boundedMixedDirectionalPeierlsCurrent, LinearMap.peierlsDiagonalHamiltonian_zero]

/-- The global geometric Peierls Hamiltonian differentiates to minus the directional current. -/
theorem hasAlgebraicDerivAt_boundedDirectionalPeierlsHamiltonian_zero
    (geometry : Site → E) (direction : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    HasAlgebraicDerivAt
      (boundedDirectionalPeierlsHamiltonian geometry direction ℏ q K)
      (-boundedDirectionalCurrent geometry ℏ q K direction) 0 := by
  let D := (boundedOneBodyOperator (Site := Site)).toLinearMap
  let f : Site → ℂ := fun x => (direction (geometry x) : ℂ)
  have h := (K.hasAlgebraicDerivAt_peierlsDiagonalHamiltonian_zero f ℏ q).map D
  change HasAlgebraicDerivAt (fun A => D (K.peierlsDiagonalHamiltonian f ℏ q A))
    (-(QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q • D ⁅K, Finsupp.diagonalOperator f⁆)) 0
  simpa only [map_smul, neg_smul, map_neg] using h

/-- Differentiating a measured current along an independent Peierls source gives the mixed contact. -/
theorem hasAlgebraicDerivAt_boundedMixedDirectionalPeierlsCurrent_zero
    (geometry : Site → E) (measured source : E →ₗ[ℝ] ℝ)
    (ℏ q : ℂ) (K : (Site →₀ ℂ) →ₗ[ℂ] (Site →₀ ℂ)) :
    HasAlgebraicDerivAt
      (boundedMixedDirectionalPeierlsCurrent geometry measured source ℏ q K)
      (boundedMixedDirectionalContact geometry ℏ q K measured source) 0 := by
  let D := (boundedOneBodyOperator (Site := Site)).toLinearMap
  let f : Site → ℂ := fun x => (source (geometry x) : ℂ)
  let X := SiteGeometry.directionalPosition geometry measured
  let c := QuantumTheory.PeierlsPhase.peierlsCoupling ℏ q
  have h := (((K.hasAlgebraicDerivAt_peierlsDiagonalHamiltonian_zero f ℏ q).lie_const X).map D).const_smul c
  change HasAlgebraicDerivAt (fun A => c • D ⁅K.peierlsDiagonalHamiltonian f ℏ q A, X⁆)
    ((-c ^ 2) • D ⁅⁅K, Finsupp.diagonalOperator f⁆, X⁆) 0
  simpa only [smul_lie, map_smul, smul_smul, mul_neg, pow_two] using h

end
end Lattice
end Fermionic
end SecondQuantization
