import LeanCondensedMatter.Math.Analysis.PolarDisk
import LeanCondensedMatter.Math.LinearAlgebra.Matrix.Pauli
import LeanCondensedMatter.Math.OperatorAlgebra.Pauli
import LeanCondensedMatter.Models.RashbaExchange.Model
import LeanCondensedMatter.Models.RashbaExchange.Operator
import LeanCondensedMatter.Models.RashbaExchange.TMatrix
import LeanCondensedMatter.Transport.Analysis.ContinuumMeasure
import LeanCondensedMatter.QuantumTheory.Scattering.TMatrix
import LeanCondensedMatter.Transport.Disorder.TMatrix
import LeanCondensedMatter.Transport.Keldysh
import LeanCondensedMatter.QuantumTheory.GreenFunction.Resolvent
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.style.header false

/-!
# Electric field response of the Rashba-exchange model

[Onoda, Sugimoto and Nagaosa, Eqs. (5), (10)–(15)](https://arxiv.org/pdf/cond-mat/0605580#page=2).
The same disk and impurity parameters enter equilibrium and its linear response.
We take solutions of the integral equations as input, without assuming convergence
of an iteration. Energy includes the chemical potential and retains the mean potential.
-/

namespace QuantumTheory.Models.RashbaExchange.Keldysh

noncomputable section

open InternalSpace (PauliMatrix PauliOperator pauliZ)
open MeasureTheory

open QuantumTheory.Transport.Keldysh
open QuantumTheory.Transport

local notation "toOp" => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))

/-- Real band and disorder parameters with one retarded axial trial and the
charge-weighted surface and spectral field self-energies. -/
structure FieldResponse where
  /-- Parameters of the clean Rashba-exchange Hamiltonian. -/
  params : HamiltonianParameters
  /-- Signed carrier charge q in the current J = q v. -/
  charge : ℝ
  /-- Impurity number per unit area. -/
  density : ℝ
  /-- Real strength of the scalar impurity potential. -/
  strength : ℝ
  /-- Reduced Planck constant in the physical momentum measure. -/
  hbar : ℝ
  /-- The physical momentum measure requires nonzero ℏ. -/
  hbar_ne_zero : hbar ≠ 0
  /-- Radius of the disk used by both the equilibrium and field equations. -/
  cutoff : ℝ
  /-- Common spectral half-width η in E ± iη. -/
  broadening : ℝ
  /-- Retarded identity coefficient s₀(E), including the mean scalar potential. -/
  scalar : ℝ → ℂ
  /-- Retarded coefficient of σ_z at each energy. -/
  axial : ℝ → ℂ
  /-- Charge-weighted local lesser coefficient U(j, E) for the RA insertion. -/
  surfaceSelfEnergy : Fin 2 → ℝ → PauliOperator
  /-- Charge-weighted field coefficient F(side, j, E) for the same-side insertion. -/
  fieldSelfEnergy : SpectralSide → Fin 2 → ℝ → PauliOperator

namespace FieldResponse

variable (D : FieldResponse)

instance : NeZero D.hbar := ⟨D.hbar_ne_zero⟩

/-- Select the adjoint branch of the supplied trial. -/
def selfEnergy (s : SpectralSide) (E : ℝ) : PauliMatrix :=
  match s with
  | .retarded => D.scalar E • (1 : PauliMatrix) + D.axial E • pauliZ
  | .advanced => star (D.scalar E) • (1 : PauliMatrix) + star (D.axial E) • pauliZ

/-- Momentum-dependent inverse propagator with the full quadratic dispersion. -/
def shift (s : SpectralSide) (x y E : ℝ) : PauliMatrix :=
  spectralParameter s E D.broadening • (1 : PauliMatrix) -
    hamiltonian D.params x y - D.selfEnergy s E

open scoped Classical in
/-- The signed charge enters each current once. Extend the Green function by
zero at singular shifts. Only the regular points satisfy the inverse laws. -/
def response : LinearField (EuclideanSpace ℂ (Fin 2)) (ℝ × ℝ) (Fin 2) where
  green s p E := if IsUnit (D.shift s p.1 p.2 E) then
    toOp ((D.shift s p.1 p.2 E)⁻¹) else 0
  current j p := (D.charge : ℂ) •
    velocityBoundedOperator D.params j p.1 p.2
  surfaceSelfEnergy := D.surfaceSelfEnergy
  fieldSelfEnergy := D.fieldSelfEnergy

/-- Two-sided Green identities on the resolvent set. -/
theorem green_inverse {s : SpectralSide} {x y E : ℝ} (h : IsUnit (D.shift s x y E)) :
    toOp (D.shift s x y E) * D.response.green s (x, y) E = 1 ∧
    D.response.green s (x, y) E * toOp (D.shift s x y E) = 1 := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp h
  simp only [response, ite_eq_left h, ← map_mul, Matrix.mul_nonsing_inv _ hd,
    Matrix.nonsing_inv_mul _ hd, map_one, and_self]

/-- Retarded solution of the two scalar equations at the energy in question. -/
def SolvesAt (E : ℝ) : Prop :=
  IsAxialTMatrixSolution D.params D.density D.strength D.hbar D.cutoff
    (spectralParameter .retarded E D.broadening) (D.scalar E) (D.axial E)

/-- The angular propagator has an inverse throughout the physical radial interval. -/
def LoopRegular (s : SpectralSide) (E : ℝ) : Prop :=
  ∀ p ∈ Set.uIcc 0 D.cutoff, ∀ θ : ℝ,
    IsUnit (D.shift s (p * Real.cos θ) (p * Real.sin θ) E)

/-- Momentum integral in the self-consistent impurity denominator. -/
def loop (s : SpectralSide) (E : ℝ) (h : D.LoopRegular s E) : PauliMatrix :=
  localGreenMatrix D.params (spectralParameter s E D.broadening)
    (D.selfEnergy s E) D.hbar D.cutoff h

private theorem loop_equation {E : ℝ} (sol : D.SolvesAt E) (s : SpectralSide) :
    ∃ hr : D.LoopRegular s E,
    let G := D.loop s E hr
    ∃ h : IsUnit (1 - (D.strength : ℂ) • G),
      D.selfEnergy s E = scalarImpuritySelfEnergy D.density D.strength G h := by
  unfold SolvesAt at sol
  cases s
  · exact (selfConsistentTMatrix_iff _ _ _ _ _ _ _ _).mpr sol
  · exact (selfConsistentTMatrix_iff _ _ _ _ _ _ _ _).mpr sol.opposite

/-- Either spectral side is regular at a solution of the retarded equations. -/
theorem loopRegular {E : ℝ} (sol : D.SolvesAt E) (s : SpectralSide) : D.LoopRegular s E :=
  (D.loop_equation sol s).choose

/-- Inverse conditions and self-energy equation on either spectral side. -/
theorem equilibrium {E : ℝ} (sol : D.SolvesAt E) (s : SpectralSide) :
    let G := D.loop s E (D.loopRegular sol s)
    (∀ p ∈ Set.uIcc 0 D.cutoff, ∀ θ : ℝ,
      IsUnit (D.shift s (p * Real.cos θ) (p * Real.sin θ) E)) ∧
    ∃ h : IsUnit (1 - (D.strength : ℂ) • G),
      D.selfEnergy s E = scalarImpuritySelfEnergy D.density D.strength G h :=
  ⟨D.loopRegular sol s, (D.loop_equation sol s).choose_spec⟩

open scoped Matrix.Norms.L2Operator in
/-- On either spectral side, the equilibrium self-energy differs from its mean
and quadratic terms by a cubic bound at the solution's own loop. This gives
no uniform bound on that loop as the strength varies. -/
theorem norm_equilibrium_sub_mean_sub_quadratic_le {E : ℝ} (sol : D.SolvesAt E) (s : SpectralSide) :
    let G := D.loop s E (D.loopRegular sol s)
    |D.strength| * ‖G‖ ≤ 1 / 2 →
    ‖D.selfEnergy s E - ((D.density * D.strength : ℝ) : ℂ) • (1 : PauliMatrix) -
      ((D.density * D.strength ^ 2 : ℝ) : ℂ) • G‖ ≤
      2 * |D.density| * ‖G‖ ^ 2 * |D.strength| ^ 3 := by
  intro G hsmall
  obtain ⟨_, he⟩ := (D.equilibrium sol s).2
  obtain ⟨_, hb⟩ := norm_scalarImpuritySelfEnergy_sub_mean_sub_quadratic_le D.density D.strength G hsmall
  rw [he]
  exact hb

/-- Single-impurity amplitude on either side with its inverse supplied by
the retarded solution and adjoint transport. -/
def amplitude {E : ℝ} (sol : D.SolvesAt E) (s : SpectralSide) : PauliOperator :=
  toOp (scalarImpurityTMatrix (D.strength : ℂ) (D.loop s E (D.loopRegular sol s)) (by
    obtain ⟨h, _⟩ := (D.equilibrium sol s).2
    exact h))

/-- The same density relates the amplitude and self-energy on both sides. -/
theorem density_smul_amplitude {E : ℝ} (sol : D.SolvesAt E) (s : SpectralSide) :
    (D.density : ℂ) • D.amplitude sol s = toOp (D.selfEnergy s E) := by
  obtain ⟨h, he⟩ := (D.equilibrium sol s).2
  rw [he, scalarImpuritySelfEnergy, map_smul]
  rfl

/-- Ordered field insertion n T₁ (∫ δG) T₂ with one physical disk measure. -/
def insertion {E : ℝ} (sol : D.SolvesAt E) (s t : SpectralSide) (g : ℝ → ℝ → PauliOperator)
    (hg : DiskIntegrable D.cutoff g) : PauliOperator :=
  (D.density : ℂ) • (D.amplitude sol s *
    ((momentumMeasurePrefactor D.hbar : ℂ) • diskIntegral D.cutoff g hg) *
    D.amplitude sol t)

/-- Supplied vertex equations (14)–(15). No equality of conductivities or
kinetic equation is required as input. -/
structure IsResponseAt {E : ℝ} (sol : D.SolvesAt E) (j : Fin 2) : Prop where
  density_nonneg : 0 ≤ D.density
  hbar_pos : 0 < D.hbar
  cutoff_pos : 0 < D.cutoff
  broadening_pos : 0 < D.broadening
  differentiable : ∀ s p, p ∈ Set.uIcc 0 D.cutoff → ∀ θ : ℝ,
    DifferentiableAt ℝ (D.response.green s (p * Real.cos θ, p * Real.sin θ)) E
  surface_integrable : DiskIntegrable D.cutoff (fun x y => D.response.lesserI j (x, y) E)
  surface : D.surfaceSelfEnergy j E = D.insertion sol .retarded .advanced
    (fun x y => D.response.lesserI j (x, y) E) surface_integrable
  /-- The field correction is fixed only on the integration disk. The same integrable
  representative enters the self-energy equation. -/
  spectral : ∀ s, ∃ G : ℝ → ℝ → PauliOperator,
    (∀ p (hp : p ∈ Set.uIcc 0 D.cutoff) (θ : ℝ),
      G (p * Real.cos θ) (p * Real.sin θ) =
        D.response.field s j (p * Real.cos θ, p * Real.sin θ) E (differentiable s p hp θ)) ∧
    ∃ hG : DiskIntegrable D.cutoff G, D.fieldSelfEnergy s j E = D.insertion sol s s G hG

/-- The regulated quantum kinetic equation with the RA impurity integral
inserted explicitly. Both inverse identities follow from the same axial solution. -/
theorem kinetic {E : ℝ} {sol : D.SolvesAt E} {j : Fin 2} (h : D.IsResponseAt sol j)
    {p : ℝ} (hp : p ∈ Set.uIcc 0 D.cutoff) (θ : ℝ) :
    let x := p * Real.cos θ
    let y := p * Real.sin θ
    let K := toOp (D.shift .retarded x y E)
    let L := toOp (D.shift .advanced x y E)
    let R := D.response.green .retarded (x, y) E
    let A := D.response.green .advanced (x, y) E
    let J := D.response.current j (x, y)
    let U := D.insertion sol .retarded .advanced (fun a b => D.response.lesserI j (a, b) E) h.surface_integrable
    K * D.response.lesserI j (x, y) E - D.response.lesserI j (x, y) E * L =
      U * A - R * U + (Complex.I / 2) •
        ((K - L) * (A * J * A) + (R * J * R) * (K - L) -
          (J * (A - R) + (A - R) * J)) := by
  intro x y K L R A J U
  have inv (s : SpectralSide) :
      toOp (D.shift s x y E) * D.response.green s (x, y) E = 1 ∧
      D.response.green s (x, y) E * toOp (D.shift s x y E) = 1 := by
    exact D.green_inverse ((D.equilibrium sol s).1 p hp θ)
  have hu : U = D.response.surfaceSelfEnergy j E := h.surface.symm
  rw [hu]
  exact surfaceGreen_kinetic K L R A J (D.response.surfaceSelfEnergy j E)
    (inv .retarded).1 (inv .retarded).2 (inv .advanced).1 (inv .advanced).2

end FieldResponse
end
end QuantumTheory.Models.RashbaExchange.Keldysh
