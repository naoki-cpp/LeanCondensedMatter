import LeanCondensedMatter.Models.MassiveDirac.Model.Basic
import LeanCondensedMatter.SecondQuantization.Fermionic.Transport.QuadraticResponse
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Data.Matrix.Block

set_option linter.style.header false

/-!
# Finite quadratic-Fock response of the massive-Dirac model

The clean momentum multiplier and a supplied self-adjoint *static sample*
potential act on the same finite spinor space. The two charge-current
vertices are those of the clean linear Hamiltonian; the coupling here
treats the static potential as source independent. A contact is supplied
separately, not inferred from the two vertices. The grand-canonical
reduction holds before any sample average, with Fermi occupations rather
than normalized one-electron probabilities.

This is a discrete finite-grid identity at positive switching rate. It is
not a quadrature limit, nor a Born, SCBA, or ladder approximation.
-/

namespace QuantumTheory.Models.MassiveDirac

open QuantumTheory.LinearResponse QuantumTheory.Transport
open SecondQuantization.Fermionic (finiteGrandCanonicalGibbsDensityOperator)
open SecondQuantization.Fermionic.Transport
open SecondQuantization.Fermionic.AlgebraicFock (finiteSecondQuantization)
open scoped BigOperators

noncomputable section

variable {Grid : Type*} [Fintype Grid]

local notation "Spinor" => EuclideanSpace ℂ (Fin 2 × Grid)
local notation "Operator" => Spinor →L[ℂ] Spinor

/-- The finite momentum-grid realization of the clean model plus a static
one-body sample potential, with the clean symbol from
[Ado et al., Eq. (1a)](https://arxiv.org/pdf/1504.03658#page=2).
The potential need not be momentum diagonal. -/
def finiteGridHamiltonian (px py : Grid → ℝ) (v m : ℝ)
    (V : Operator) : Operator := by
  classical
  exact Matrix.toEuclideanCLM (n := Fin 2 × Grid) (𝕜 := ℂ)
    (Matrix.blockDiagonal (fun k => hamiltonian v m (px k) (py k))) + V

/-- The measured or source current, repeated at each sampled momentum. -/
def finiteGridCurrent (direction : Fin 2) (e v : ℝ) : Operator := by
  classical
  exact Matrix.toEuclideanCLM (n := Fin 2 × Grid) (𝕜 := ℂ)
    (Matrix.blockDiagonal (fun _ : Grid => current direction e v))

theorem finiteGridHamiltonian_isSelfAdjoint (px py : Grid → ℝ) (v m : ℝ)
    (V : Operator) (hV : IsSelfAdjoint V) :
    IsSelfAdjoint (finiteGridHamiltonian px py v m V) := by
  classical
  apply IsSelfAdjoint.add _ hV
  let op := Matrix.toEuclideanCLM (n := Fin 2 × Grid) (𝕜 := ℂ)
  change star (op (Matrix.blockDiagonal (fun k => hamiltonian v m (px k) (py k)))) =
    op (Matrix.blockDiagonal (fun k => hamiltonian v m (px k) (py k)))
  rw [← map_star]
  apply congrArg op
  change (Matrix.blockDiagonal (fun k => hamiltonian v m (px k) (py k))).conjTranspose = _
  rw [Matrix.blockDiagonal_conjTranspose]
  exact congrArg Matrix.blockDiagonal (funext fun k => hamiltonian_isHermitian v m (px k) (py k))

variable {Mode : Type*} [Fintype Mode] [LinearOrder Mode]

local notation "One" => EuclideanSpace ℂ Mode
local notation "Fock" =>
  SecondQuantization.Common.FiniteHilbertFock (SecondQuantization.Fermionic.Occupation Mode)
local notation "coordBasis" =>
  (EuclideanSpace.basisFun Mode ℂ)

/-- Finite spectral data always exist for the very same disordered
Hamiltonian, including repeated eigenvalues; there is no band gauge
assumption on its eigenvectors. -/
theorem finiteGridHamiltonian_hasEigenbasis (px py : Grid → ℝ) (v m : ℝ)
    (V : Operator) (hV : IsSelfAdjoint V) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ Spinor)) ℂ Spinor)
        (ε : Fin (Module.finrank ℂ Spinor) → ℝ),
      ∀ i, finiteGridHamiltonian px py v m V (b i) = (ε i : ℂ) • b i := by
  let s := (finiteGridHamiltonian_isSelfAdjoint px py v m V hV).isSymmetric
  exact ⟨s.eigenvectorBasis rfl, s.eigenvalues rfl, s.apply_eigenvectorBasis rfl⟩

/-- The original model currents and explicit contact evaluated in the
energy eigenbasis of one particular sample. -/
def finiteGridConductivityTable (b : OrthonormalBasis Mode ℂ Spinor) (ε : Mode → ℝ)
    (measured source : Fin 2) (e v β μ : ℝ) (C : Operator) :
    FiniteConductivityTable Mode :=
  let f := SecondQuantization.Common.thermalOccupation .fermion (fun j => ε j - μ) β
  ⟨⟨ε, f, (fun i j => inner ℂ (b i) (finiteGridCurrent measured e v (b j))),
          (fun i j => inner ℂ (b i) (finiteGridCurrent source e v (b j)))⟩,
    ∑ i, inner ℂ (b i) (C (b i)) * (f i : ℂ)⟩

private theorem star_finiteSecondQuantization (A : One →L[ℂ] One) :
    star (finiteSecondQuantization A) = finiteSecondQuantization (star A) := by
  exact SecondQuantization.Fermionic.AlgebraicFock.star_finiteHilbertOperator_dGamma coordBasis A

private def energySystem (b : OrthonormalBasis Mode ℂ Spinor)
    (H : Operator) (hH : IsSelfAdjoint H) (hbar : ℝ) (hhbar : 0 < hbar) :
    BoundedFreeSystem One where
  hamiltonian := ⟨b.repr.conjStarAlgEquiv H, hH.map b.repr.conjStarAlgEquiv⟩
  hbar := hbar
  hbar_pos := hhbar

private def quadraticSystem (one : BoundedFreeSystem One) : BoundedFreeSystem Fock where
  hamiltonian := ⟨finiteSecondQuantization one.hamiltonian.1, by
    rw [IsSelfAdjoint, star_finiteSecondQuantization, one.hamiltonian.2.star_eq]⟩
  hbar := one.hbar
  hbar_pos := one.hbar_pos

private theorem repr_apply_basis (b : OrthonormalBasis Mode ℂ Spinor) (i : Mode) :
    b.repr (b i) = coordBasis i := by
  rw [b.repr_self, EuclideanSpace.basisFun_apply]

private theorem energySystem_apply (b : OrthonormalBasis Mode ℂ Spinor) (H : Operator)
    (hH : IsSelfAdjoint H) (hbar : ℝ) (hhbar : 0 < hbar)
    (ε : Mode → ℝ) (hε : ∀ i, H (b i) = (ε i : ℂ) • b i) (i : Mode) :
    (energySystem b H hH hbar hhbar).hamiltonian.1 (coordBasis i) =
      (ε i : ℂ) • coordBasis i := by
  change b.repr.conjStarAlgEquiv H (coordBasis i) = _
  rw [← repr_apply_basis b i, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, hε, map_smul]

private theorem inner_energyCoordinates (b : OrthonormalBasis Mode ℂ Spinor)
    (A : Operator) (i j : Mode) :
    inner ℂ (coordBasis i) (b.repr.conjStarAlgEquiv A (coordBasis j)) =
      inner ℂ (b i) (A (b j)) := by
  rw [← repr_apply_basis b i, ← repr_apply_basis b j,
    LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]

/-- At positive switching rate, the actual Fock conductivity of the
chosen disordered sample, its two independent current vertices, and a
supplied contact. Dynamics use the unshifted sample Hamiltonian; chemical
potential enters only the normalized Fock Gibbs state. -/
def finiteGridFockConductivity (vol : PositiveVolume) (b : OrthonormalBasis Mode ℂ Spinor)
    (ε : Mode → ℝ) (px py : Grid → ℝ) (e v m β μ : ℝ)
    (V C : Operator) (hV : IsSelfAdjoint V) (measured source : Fin 2)
    (hbar : ℝ) (hhbar : 0 < hbar) (ω η : ℝ) (hη : 0 < η) : ℂ :=
  let one := energySystem b (finiteGridHamiltonian px py v m V)
    (finiteGridHamiltonian_isSelfAdjoint px py v m V hV) hbar hhbar
  let many := quadraticSystem one
  let Q := fun A : Operator => finiteSecondQuantization (b.repr.conjStarAlgEquiv A)
  let channel : ResponseChannel Fock :=
    ⟨Q (finiteGridCurrent measured e v), Q (finiteGridCurrent source e v), Q C⟩
  finiteVolumeConductivityFromVectorPotential vol ω η (Or.inr hη.ne')
    (channel.infiniteTimeAdiabaticResponse (freePropagatorGroup many) many.hbar
      (finiteGrandCanonicalGibbsDensityOperator ε β μ).expectation ω η
      (adiabaticIntegrable_of_bounded_pos many _ _ _ ω η hη).lag)

/-- The finite massive-Dirac quadratic-Fock current response reduces sample
by sample to the existing physical conductivity table. This keeps the
contact and the distinct ordered current factors, without invoking Ward
or disorder-averaging factorization. -/
theorem finiteGridFockConductivity_eq_finiteTable
    (vol : PositiveVolume) (b : OrthonormalBasis Mode ℂ Spinor) (ε : Mode → ℝ)
    (px py : Grid → ℝ) (e v m β μ : ℝ)
    (V C : Operator) (hV : IsSelfAdjoint V)
    (hε : ∀ i, finiteGridHamiltonian px py v m V (b i) = (ε i : ℂ) • b i)
    (measured source : Fin 2) (hbar : ℝ) (hhbar : 0 < hbar)
    (ω η : ℝ) (hη : 0 < η) :
    finiteGridFockConductivity vol b ε px py e v m β μ V C hV measured source hbar hhbar ω η hη =
      finiteConductivityTableValue vol hbar (hscale := ⟨hhbar.ne'⟩) ω η (Or.inr hη.ne')
        (finiteGridConductivityTable b ε measured source e v β μ C) := by
  let H := finiteGridHamiltonian px py v m V
  let hH := finiteGridHamiltonian_isSelfAdjoint px py v m V hV
  let one := energySystem b H hH hbar hhbar
  let U := b.repr.conjStarAlgEquiv
  let A := U (finiteGridCurrent measured e v)
  let B := U (finiteGridCurrent source e v)
  let D := U C
  let f := SecondQuantization.Common.thermalOccupation .fermion (fun j => ε j - μ) β
  calc
    _ = finiteConductivityTableValue vol one.hbar ω η (Or.inr hη.ne')
        ⟨oneBodyLehmannTable ε f A B, ∑ i, inner ℂ (coordBasis i) (D (coordBasis i)) * (f i : ℂ)⟩ :=
      finiteVolumeConductivity_finiteGrandCanonicalGibbs_eq_finiteTable
        vol one (quadraticSystem one) rfl rfl ε (energySystem_apply b H hH hbar hhbar ε hε)
        β μ A B D ω η hη
    _ = _ := by
      change finiteConductivityTableValue vol hbar (hscale := ⟨hhbar.ne'⟩) ω η (Or.inr hη.ne') _ = _
      congr 1
      simp only [oneBodyLehmannTable, finiteGridConductivityTable, A, B, D, U, f,
        inner_energyCoordinates]

/-- A finite quenched average preserves the equality, using the same sample
measure on both sides. The weight normalization and nonnegativity are data
of the probability ensemble, not needed to exchange two finite sums. -/
theorem finiteGridFockConductivity_quenched_eq_finiteTable
    {Sample : Type*} [Fintype Sample]
    (vol : PositiveVolume) (w : Sample → ℝ)
    (b : Sample → OrthonormalBasis Mode ℂ Spinor) (ε : Sample → Mode → ℝ)
    (px py : Grid → ℝ) (e v m β μ : ℝ)
    (V C : Sample → Operator) (hV : ∀ s, IsSelfAdjoint (V s))
    (hε : ∀ s i, finiteGridHamiltonian px py v m (V s) (b s i) = (ε s i : ℂ) • b s i)
    (measured source : Fin 2) (hbar : ℝ) (hhbar : 0 < hbar)
    (ω η : ℝ) (hη : 0 < η) :
    (∑ s, (w s : ℂ) * finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
      (V s) (C s) (hV s) measured source hbar hhbar ω η hη) =
      ∑ s, (w s : ℂ) * finiteConductivityTableValue vol hbar (hscale := ⟨hhbar.ne'⟩) ω η (Or.inr hη.ne')
        (finiteGridConductivityTable (b s) (ε s) measured source e v β μ (C s)) := by
  apply Finset.sum_congr rfl
  intro s _
  rw [finiteGridFockConductivity_eq_finiteTable vol (b s) (ε s) px py e v m β μ
    (V s) (C s) (hV s) (hε s) measured source hbar hhbar ω η hη]

open Filter in
open scoped Topology in
/-- Conditional finite static comparison to the canonical total Bastin
trace. The displayed operators are the same sample Hamiltonian/currents
in energy coordinates. Equal-energy measured-current blocks and the
static response plus contact vanish by the *explicit* hypotheses. The
switching and spectral widths are independent; nothing identifies the
exact sample average with a Born or ladder trace. -/
theorem tendsto_finiteGridFockConductivity_quenched_sub_bastin
    {Sample α : Type*} [Fintype Sample] (L : Filter α) (η Γ : α → ℝ)
    (hpos : ∀ x, 0 < η x) (hη : Tendsto η L (nhdsWithin 0 (Set.Ioi 0)))
    (hΓpos : ∀ x, 0 < Γ x) (hΓ : Tendsto Γ L (nhdsWithin 0 (Set.Ioi 0)))
    (vol : PositiveVolume) (w : Sample → ℝ)
    (b : Sample → OrthonormalBasis Mode ℂ Spinor) (ε : Sample → Mode → ℝ)
    (px py : Grid → ℝ) (e v m β μ : ℝ)
    (V C : Sample → Operator) (hV : ∀ s, IsSelfAdjoint (V s))
    (hε : ∀ s i, finiteGridHamiltonian px py v m (V s) (b s i) = (ε s i : ℂ) • b s i)
    (measured source : Fin 2) (hbar : ℝ) (hhbar : 0 < hbar)
    (lower upper radius : ℝ) (hr : 0 < radius)
    (hgap : ∀ s i j, ε s i ≠ ε s j → 2 * radius < |ε s i - ε s j|)
    (hl : ∀ s i, lower ≤ ε s i - radius) (hu : ∀ s i, ε s i + radius ≤ upper)
    (hblock : ∀ s i j, ε s i = ε s j →
      inner ℂ (b s i) (finiteGridCurrent measured e v (b s j)) = 0)
    (hstatic : ∀ s, let T := finiteGridConductivityTable (b s) (ε s) measured source e v β μ (C s)
      finiteLehmannTableResponse hbar (hscale := ⟨hhbar.ne'⟩) 0 0 T.lehmann + T.contact = 0) :
    Tendsto (fun x => ∑ s, w s *
      ((finiteGridFockConductivity vol (b s) (ε s) px py e v m β μ
        (V s) (C s) (hV s) measured source hbar hhbar 0 (η x) (hpos x)).re -
        bastinStredaTraceConductivityPrefactor hbar / vol.volume *
          (regularizedTracedBastinEnergyIntegral
            ((b s).repr.conjStarAlgEquiv (finiteGridHamiltonian px py v m (V s)))
            ((b s).repr.conjStarAlgEquiv (finiteGridCurrent measured e v))
            ((b s).repr.conjStarAlgEquiv (finiteGridCurrent source e v))
            (Γ x) lower upper (fun E =>
              (SecondQuantization.Common.thermalOccupation .fermion (fun u : ℝ => u - μ) β E : ℂ))
            ((finiteGridHamiltonian_isSelfAdjoint px py v m (V s) (hV s)).map
              (b s).repr.conjStarAlgEquiv) (hΓpos x) (intervalIntegrable_fermiWeight β μ lower upper)).re))
      L (nhds 0) := by
  let H := fun s => finiteGridHamiltonian px py v m (V s)
  let hH := fun s => finiteGridHamiltonian_isSelfAdjoint px py v m (V s) (hV s)
  let one := fun s => energySystem (b s) (H s) (hH s) hbar hhbar
  let U := fun s => (b s).repr.conjStarAlgEquiv
  let A := fun s => U s (finiteGridCurrent measured e v)
  let B := fun s => U s (finiteGridCurrent source e v)
  let D := fun s => U s (C s)
  have hdiag s i := energySystem_apply (b s) (H s) (hH s) hbar hhbar (ε s) (hε s) i
  have hb : ∀ s i j, ε s i = ε s j → inner ℂ (coordBasis i) (A s (coordBasis j)) = 0 := by
    intro s i j hij
    rw [show A s = (b s).repr.conjStarAlgEquiv (finiteGridCurrent measured e v) by rfl,
      inner_energyCoordinates]
    exact hblock s i j hij
  refine tendsto_finiteWeightedSum_quadraticConductivity_sub_bastin L η Γ hpos hη hΓpos hΓ vol w
    β μ lower upper radius one (fun s => quadraticSystem (one s))
    (fun _ => rfl) (fun _ => rfl) ε hdiag A B D hb hr hgap hl hu ?_
  intro s
  simpa only [A, B, D, U, one, energySystem, oneBodyLehmannTable, finiteGridConductivityTable,
    inner_energyCoordinates] using hstatic s

end

end QuantumTheory.Models.MassiveDirac
