import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

set_option linter.style.header false

/-!
# Flux balance laws and current representations

A representation-independent local balance is an equality of linear maps
`δ.comp Q = Φ + S`, with `Function.FactorsThrough Φ d`. Here `d : Test →ₗ[𝕜] OneForm`
is the differential test map; no full current extension is part of the balance data.

A differential current is a chosen linear map `J` satisfying `Φ = J.comp d`.
A local current-density representation additionally chooses a density `j` with
`Φ = (pairing j).comp d`, where the bilinear pairing is supplied by the model.
Both representations are subtype fibers, not alternative balance-law structures.
Factorization alone makes no claim of locality or uniqueness.

Currents agreeing on exact differential data may differ by an invisible extension
`K.comp d = 0`, in the kernel of `(LinearMap.llcomp 𝕜 Test OneForm Obs).flip d`.
The existing `LinearMap.sub_comp` and `LinearMap.sub_mem_ker_iff` express this ambiguity;
injectivity of the paired differential-test map gives density uniqueness.

The word *flux* refers to a balance term, not an intrinsic Berry-curvature
or disorder-independent transport mechanism.
-/

namespace ConservationLaw

variable {𝕜 Test OneForm Obs : Type*}
variable [CommSemiring 𝕜]
variable [AddCommMonoid Test] [Module 𝕜 Test]
variable [AddCommMonoid OneForm] [Module 𝕜 OneForm]
variable [AddCommMonoid Obs] [Module 𝕜 Obs]

/-- Representation-independent local balance data.

`transport` is defined on test objects themselves and is required only to depend on their
differentials.  A full `OneForm → Obs` current is deliberately not part of this structure. -/
structure FluxBalanceLaw
    (δ : Obs →ₗ[𝕜] Obs)
    (Q : Test →ₗ[𝕜] Obs)
    (d : Test →ₗ[𝕜] OneForm) where
  /-- Flux defined on test data, without choosing a full one-form current. -/
  transport : Test →ₗ[𝕜] Obs
  /-- Transport is insensitive to changes of a test object that leave its differential fixed. -/
  transport_depends : Function.FactorsThrough transport d
  /-- Local source, sink, or torque functional. -/
  source : Test →ₗ[𝕜] Obs
  /-- The local balance identity as an equality of linear maps on tests. -/
  balance : δ.comp Q = transport + source

namespace FluxBalanceLaw

/-- If the differential test vanishes, only the source can change the localized quantity. -/
theorem evolution_eq_source_of_differential_eq_zero
    {δ : Obs →ₗ[𝕜] Obs}
    {Q : Test →ₗ[𝕜] Obs}
    {d : Test →ₗ[𝕜] OneForm}
    (B : FluxBalanceLaw δ Q d) {f : Test} (hf : d f = 0) :
    δ (Q f) = B.source f := by
  have hz : B.transport f = 0 := by
    calc
      B.transport f = B.transport 0 :=
        B.transport_depends (by simpa only [map_zero] using hf)
      _ = 0 := map_zero B.transport
  simpa only [LinearMap.comp_apply, LinearMap.add_apply, hz, zero_add] using
    congrArg (fun L : Test →ₗ[𝕜] Obs => L f) B.balance

/-- A test object in the kernel of `d` gives a conserved quantity when its source also vanishes. -/
theorem evolution_eq_zero_of_differential_eq_zero_of_source_eq_zero
    {δ : Obs →ₗ[𝕜] Obs}
    {Q : Test →ₗ[𝕜] Obs}
    {d : Test →ₗ[𝕜] OneForm}
    (B : FluxBalanceLaw δ Q d) {f : Test}
    (hf : d f = 0) (hsource : B.source f = 0) :
    δ (Q f) = 0 := by
  rw [B.evolution_eq_source_of_differential_eq_zero hf, hsource]

/-- A source that depends only on differential test data can be absorbed into transport.
The resulting source-free balance is intrinsic: no extension to all one-forms is chosen. -/
def absorbSource
    {δ : Obs →ₗ[𝕜] Obs} {Q : Test →ₗ[𝕜] Obs}
    {d : Test →ₗ[𝕜] OneForm}
    (B : FluxBalanceLaw δ Q d)
    (hsource : Function.FactorsThrough B.source d) : FluxBalanceLaw δ Q d where
  transport := δ.comp Q
  transport_depends := by
    rw [B.balance]
    exact fun f g hfg => congrArg₂ (· + ·) (B.transport_depends hfg) (hsource hfg)
  source := 0
  balance := by rw [add_zero]

/-- Source-free transport is unique as a linear map for fixed evolution and localized quantity,
even when the differential test spaces and maps differ. -/
theorem sourceFreeFlux_unique
    {OtherForm : Type*} [AddCommMonoid OtherForm] [Module 𝕜 OtherForm]
    {δ : Obs →ₗ[𝕜] Obs} {Q : Test →ₗ[𝕜] Obs}
    {d₁ : Test →ₗ[𝕜] OneForm} {d₂ : Test →ₗ[𝕜] OtherForm}
    (B₁ : FluxBalanceLaw δ Q d₁) (B₂ : FluxBalanceLaw δ Q d₂)
    (hsource₁ : B₁.source = 0) (hsource₂ : B₂.source = 0) :
    B₁.transport = B₂.transport := by
  have h₁ : δ.comp Q = B₁.transport := by
    simpa only [hsource₁, add_zero] using B₁.balance
  have h₂ : δ.comp Q = B₂.transport := by
    simpa only [hsource₂, add_zero] using B₂.balance
  exact h₁.symm.trans h₂

section TransportSourceAmbiguity

variable {R T F O : Type*} [CommSemiring R]
variable [AddCommMonoid T] [Module R T]
variable [AddCommMonoid F] [Module R F]
variable [AddCommGroup O] [Module R O]
variable {δ : O →ₗ[R] O} {Q : T →ₗ[R] O} {d : T →ₗ[R] F}

/-- The source can be absorbed into intrinsic flux exactly when the total evolution
depends only on differential tests. This does not imply existence of a local density. -/
theorem source_factorsThrough_iff_evolution
    (B : FluxBalanceLaw δ Q d) :
    Function.FactorsThrough B.source d ↔ Function.FactorsThrough (δ.comp Q) d := by
  constructor
  · intro hs
    exact (B.absorbSource hs).transport_depends
  · intro he f g hfg
    have h := he hfg
    rw [B.balance] at h
    change B.transport f + B.source f = B.transport g + B.source g at h
    rw [B.transport_depends hfg] at h
    exact add_left_cancel h

/-- Redistribute a differential-dependent functional from source to transport without changing
the localized evolution. A shift of a full current by `J` is the special case
`K = J.comp d`; no full current extension is required. Subtraction in the observable
module suffices; the scalar semiring need not have negatives. -/
noncomputable def shiftTransportSource
    (B : FluxBalanceLaw δ Q d) (K : T →ₗ[R] O)
    (hK : Function.FactorsThrough K d) : FluxBalanceLaw δ Q d where
  transport := B.transport + K
  transport_depends := fun _ _ hfg =>
    congrArg₂ (· + ·) (B.transport_depends hfg) (hK hfg)
  source := B.source - K
  balance := by
    rw [B.balance]
    abel

end TransportSourceAmbiguity

end FluxBalanceLaw

section CurrentRepresentation

variable {CurrentDensity : Type*}
variable [AddCommMonoid CurrentDensity] [Module 𝕜 CurrentDensity]

/-- Data of one chosen flux functional representing `Φ` through `d`.

No locality or uniqueness claim is bundled into this structure. -/
abbrev DifferentialCurrentRepresentation
    (d : Test →ₗ[𝕜] OneForm) (Φ : Test →ₗ[𝕜] Obs) :=
  {J : OneForm →ₗ[𝕜] Obs // Φ = J.comp d}

/-- Combining transport and source representations gives a representation of the total
evolution, i.e. a source-free current on exact differential data. -/
def FluxBalanceLaw.totalCurrentRepresentation
    {δ : Obs →ₗ[𝕜] Obs} {Q : Test →ₗ[𝕜] Obs}
    {d : Test →ₗ[𝕜] OneForm}
    (B : FluxBalanceLaw δ Q d)
    (J : DifferentialCurrentRepresentation d B.transport)
    (P : DifferentialCurrentRepresentation d B.source) :
    DifferentialCurrentRepresentation d (δ.comp Q) :=
  ⟨J.val + P.val, by
    calc
      δ.comp Q = B.transport + B.source := B.balance
      _ = J.val.comp d + P.val.comp d := congrArg₂ (· + ·) J.property P.property
      _ = (J.val + P.val).comp d := (LinearMap.add_comp _ _ _).symm⟩

/-- A transport functional has a local current-density representation relative to a supplied
bilinear pairing when one density `j` represents `Φ` through `d`. The concrete model
supplies the interpretation of this pairing as local or zeroth-order. -/
abbrev LocalCurrentDensityRepresentation
    (d : Test →ₗ[𝕜] OneForm)
    (Φ : Test →ₗ[𝕜] Obs)
    (pairing : CurrentDensity →ₗ[𝕜] OneForm →ₗ[𝕜] Obs) :=
  {j : CurrentDensity // Φ = (pairing j).comp d}

/-- A local current density is unique if the paired exact-differential tests separate densities. -/
theorem localCurrentDensity_unique_of_separates
    {d : Test →ₗ[𝕜] OneForm}
    {Φ : Test →ₗ[𝕜] Obs}
    {pairing : CurrentDensity →ₗ[𝕜] OneForm →ₗ[𝕜] Obs}
    (hsep : Function.Injective (fun j : CurrentDensity => (pairing j).comp d))
    (R₁ R₂ : LocalCurrentDensityRepresentation d Φ pairing) :
    R₁.val = R₂.val :=
  hsep (R₁.property.symm.trans R₂.property)

end CurrentRepresentation


section FinitePairFlux

variable {R I V : Type*} [Field R] [AddCommGroup V] [Module R V]

/-- Exact differential on ordered pairs of labels: the oriented incidence map
`f ↦ (f y - f x)`, with both orientations retained. -/
def pairDifference : (I → R) →ₗ[R] (I → I → R) :=
  LinearMap.pi (R := R) (φ := fun _ : I => I → R) fun x =>
    LinearMap.pi (R := R) (φ := fun _ : I => R) fun y =>
      (LinearMap.proj y : (I → R) →ₗ[R] R) - LinearMap.proj x

/-- A finite oriented-pair flux evaluated on arbitrary pair data.
The half factor accounts for the two orientations of antisymmetric fluxes. -/
noncomputable def pairFlux [Fintype I] (B : I → I → V) :
    (I → I → R) →ₗ[R] V :=
  (2 : R)⁻¹ • ∑ x : I, ∑ y : I,
    ((LinearMap.proj y : (I → R) →ₗ[R] R).comp
      (LinearMap.proj x : (I → I → R) →ₗ[R] (I → R))).smulRight (B x y)

theorem pairFlux_apply [Fintype I] (B : I → I → V) (a : I → I → R) :
    pairFlux B a = (2 : R)⁻¹ • ∑ x : I, ∑ y : I, a x y • B x y := by
  simp only [pairFlux, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- A relabeling of both pair arguments transports the weighted flux.
The target module and linear realization need not carry operator or spatial structure. -/
theorem map_pairFlux_of_equiv {W : Type*} [AddCommGroup W] [Module R W]
    [Fintype I] (e : Equiv.Perm I) (T : V →ₗ[R] W)
    (B : I → I → V) (C : I → I → W) (a b : I → I → R)
    (hB : ∀ x y, T (B x y) = C (e x) (e y))
    (ha : ∀ x y, a x y = b (e x) (e y)) :
    T (pairFlux B a) = pairFlux C b := by
  simp only [pairFlux_apply, map_smul, map_sum, hB, ha]
  apply congrArg ((2 : R)⁻¹ • ·)
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  refine Fintype.sum_equiv e _ _ ?_
  intro y
  rfl

end FinitePairFlux

end ConservationLaw
