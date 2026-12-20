import LeanCondensedMatter.Math.Geometry.AngularKernel
import LeanCondensedMatter.Models.OrbitalRelaxation.Finite
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

set_option linter.style.header false

/-!
# Angular moments of the finite matrix kinetic equation

The prescribed Eq. (3) of Sohn, Lee & Lee (PRL 132, 246301) is discretized
on a fixed-radius shell with real symmetric gain-minus-loss weights.
Testing the complex density matrices against orbital observables transfers
the collision term to the test field and reverses the commutator by trace
cyclicity. This does not impose a closed two-mode equation, identify the
finite grid with a continuous sphere, or derive the collision kernel.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open AngularKernel
open scoped BigOperators

/-- Complex orbital matrices in the Cartesian three-orbital basis. -/
abbrev ComplexOrbitalMatrix := Matrix (Fin 3) (Fin 3) ℂ

variable {Ω : Type*} [Fintype Ω]

/-- The repository's orbital-momentum Hamiltonian on a finite direction
grid of fixed radius. The scalar orbital-independent energy is omitted. -/
def fixedRadiusOrbitalHamiltonian (data : AngularKernelMoments Ω)
    (c₁ c₂ r : ℝ) (p : Ω) : ComplexOrbitalMatrix :=
  (orbitalHamiltonian c₁ c₂ (fun i => r * data.direction p i)).map Complex.ofReal

/-- The ordered Hamiltonian part of the density equation, (iℏ)⁻¹[H,X]. -/
noncomputable def orbitalPrecession (ℏ : ℝ) (H X : ComplexOrbitalMatrix) :
    ComplexOrbitalMatrix :=
  (Complex.I * (ℏ : ℂ))⁻¹ • (H * X - X * H)

/-- The real gain-minus-loss collision kernel acts on each matrix entry,
without rotating the orbital state during a collision. -/
noncomputable def matrixAngularCollision (data : AngularKernelMoments Ω)
    (X : Ω → ComplexOrbitalMatrix) (p : Ω) : ComplexOrbitalMatrix :=
  ∑ q, data.kernel p q • (X q - X p)

theorem matrixAngularCollision_apply (data : AngularKernelMoments Ω)
    (X : Ω → ComplexOrbitalMatrix) (p : Ω) (i j : Fin 3) :
    matrixAngularCollision data X p i j =
      finiteCollision (fun p q => (data.kernel p q : ℂ)) (fun q => X q i j) p := by
  simp [matrixAngularCollision, finiteCollision, Complex.real_smul]

@[simp]
theorem matrixAngularCollision_const (data : AngularKernelMoments Ω)
    (A : ComplexOrbitalMatrix) (p : Ω) :
    matrixAngularCollision data (fun _ => A) p = 0 := by
  simp [matrixAngularCollision]

/-- The matrix extension of the known traceless degree-two collision law. -/
theorem matrixAngularCollision_quadrupole (data : AngularKernelMoments Ω)
    (A : ComplexOrbitalMatrix) (i j : Fin 3) (p : Ω) :
    matrixAngularCollision data (fun q => quadrupoleMode data.direction i j q • A) p =
      -data.degreeTwoRate • (quadrupoleMode data.direction i j p • A) := by
  change (∑ q, data.kernel p q •
    (quadrupoleMode data.direction i j q • A - quadrupoleMode data.direction i j p • A)) = _
  simp_rw [← sub_smul, smul_smul, ← Finset.sum_smul]
  change finiteCollision data.kernel (quadrupoleMode data.direction i j) p • A = _
  rw [data.collision_quadrupole, mul_smul]

/-- The finite fixed-shell density-matrix right-hand side of Eq. (3),
with the chosen elastic gain-minus-loss collision term. -/
noncomputable def orbitalKineticRHS (ℏ : ℝ) (data : AngularKernelMoments Ω)
    (H X : Ω → ComplexOrbitalMatrix) (p : Ω) : ComplexOrbitalMatrix :=
  orbitalPrecession ℏ (H p) (X p) + matrixAngularCollision data X p

/-- Normalized, real bilinear trace moment of an observable field and a density
field. No Hermiticity is needed to state or transport this real part. -/
noncomputable def angularTraceMoment (A X : Ω → ComplexOrbitalMatrix) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ p, (Matrix.trace (A p * X p)).re

theorem angularTraceMoment_add (A B X : Ω → ComplexOrbitalMatrix) :
    angularTraceMoment (fun p => A p + B p) X =
      angularTraceMoment A X + angularTraceMoment B X := by
  simp only [angularTraceMoment, add_mul, Matrix.trace_add, Complex.add_re,
    Finset.sum_add_distrib, mul_add]

theorem angularTraceMoment_sub (A B X : Ω → ComplexOrbitalMatrix) :
    angularTraceMoment (fun p => A p - B p) X =
      angularTraceMoment A X - angularTraceMoment B X := by
  simp only [angularTraceMoment, sub_mul, Matrix.trace_sub, Complex.sub_re,
    Finset.sum_sub_distrib, mul_sub]

theorem angularTraceMoment_smul (c : ℝ) (A X : Ω → ComplexOrbitalMatrix) :
    angularTraceMoment (fun p => c • A p) X = c * angularTraceMoment A X := by
  simp only [angularTraceMoment, smul_mul_assoc, Matrix.trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, ← Finset.mul_sum, mul_left_comm]

@[simp]
theorem angularTraceMoment_zero (X : Ω → ComplexOrbitalMatrix) :
    angularTraceMoment (fun _ => 0) X = 0 := by simp [angularTraceMoment]

private theorem trace_orbitalPrecession (ℏ : ℝ) (H A X : ComplexOrbitalMatrix) :
    Matrix.trace (A * orbitalPrecession ℏ H X) =
      Matrix.trace ((-orbitalPrecession ℏ H A) * X) := by
  simp only [orbitalPrecession, mul_smul_comm, neg_mul, smul_mul_assoc, Matrix.trace_smul,
    smul_eq_mul, mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_neg, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_cycle A X H]
  ring

private theorem trace_matrixAngularCollision (data : AngularKernelMoments Ω)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p) (A X : Ω → ComplexOrbitalMatrix) :
    (∑ p, Matrix.trace (A p * matrixAngularCollision data X p)) =
      ∑ p, Matrix.trace (matrixAngularCollision data A p * X p) := by
  have reorder (f : Ω → Fin 3 → Fin 3 → ℂ) :
      (∑ p, ∑ i, ∑ j, f p i j) = ∑ i, ∑ j, ∑ p, f p i j :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matrixAngularCollision_apply, reorder]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact sum_mul_finiteCollision_eq_sum_finiteCollision_mul
    (fun p q => (data.kernel p q : ℂ))
    (fun p q => congrArg Complex.ofReal (hsym p q)) (fun p => A p i j) (fun p => X p j i)

/-- Trace duality of the finite kinetic generator. The Hamiltonian term is
skew with respect to this bilinear pairing, while the symmetric elastic
collision term transfers to the observable without changing sign. -/
theorem angularTraceMoment_orbitalKineticRHS (ℏ : ℝ) (data : AngularKernelMoments Ω)
    (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (H A X : Ω → ComplexOrbitalMatrix) :
    angularTraceMoment A (orbitalKineticRHS ℏ data H X) =
      angularTraceMoment (fun p =>
        -orbitalPrecession ℏ (H p) (A p) + matrixAngularCollision data A p) X := by
  simp only [angularTraceMoment, orbitalKineticRHS, mul_add, add_mul, Matrix.trace_add,
    Complex.add_re, Finset.sum_add_distrib, trace_orbitalPrecession]
  simp_rw [← Complex.re_sum]
  rw [trace_matrixAngularCollision data hsym A X]

/-- Evolution of any time-independent trace moment under a specified
matrix kinetic equation. The output is exact, including all angular modes;
in particular the unmodeled part of a quadratic observable's precession
is not dropped. -/
theorem hasDerivAt_angularTraceMoment_of_orbitalKinetic (ℏ : ℝ)
    (data : AngularKernelMoments Ω) (hsym : ∀ p q, data.kernel p q = data.kernel q p)
    (H A : Ω → ComplexOrbitalMatrix) (ρ : ℝ → Ω → ComplexOrbitalMatrix) (t : ℝ)
    (hρ : ∀ p i j, HasDerivAt (fun s => ρ s p i j)
      (orbitalKineticRHS ℏ data H (ρ t) p i j) t) :
    HasDerivAt (fun s => angularTraceMoment A (ρ s))
      (angularTraceMoment (fun p =>
        -orbitalPrecession ℏ (H p) (A p) + matrixAngularCollision data A p) (ρ t)) t := by
  rw [← angularTraceMoment_orbitalKineticRHS ℏ data hsym]
  unfold angularTraceMoment
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun p _ => ?_)
  have htr : HasDerivAt (fun s => Matrix.trace (A p * ρ s p))
      (Matrix.trace (A p * orbitalKineticRHS ℏ data H (ρ t) p)) t := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      (hρ p j i).const_mul (A p i j)
  simpa only [Function.comp_def, Complex.reCLM_apply] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t htr

/-- Expansion of the orbital Hamiltonian as a scalar matrix and traceless
quadratic modes. The coefficient matrices contain both crystalline couplings
with the same unordered-pair normalization as the Hamiltonian. -/
private def orbitalQuadrupoleCoefficient (c₁ c₂ r : ℝ) (a b : Fin 3) : ComplexOrbitalMatrix :=
  fun i j => if a = b then
    if i = j ∧ a ≠ i then (c₁ * r ^ 2 : ℝ) else 0
  else if i = a ∧ j = b then (-c₂ * r ^ 2 : ℝ) else 0

private theorem fixedRadiusOrbitalHamiltonian_eq (data : AngularKernelMoments Ω)
    (c₁ c₂ r : ℝ) (p : Ω) :
    fixedRadiusOrbitalHamiltonian data c₁ c₂ r p =
      (2 * c₁ * r ^ 2 / 3) • (1 : ComplexOrbitalMatrix) +
        ∑ a, ∑ b, quadrupoleMode data.direction a b p • orbitalQuadrupoleCoefficient c₁ c₂ r a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fixedRadiusOrbitalHamiltonian, orbitalHamiltonian, orbitalQuadrupoleCoefficient,
      quadrupoleMode, Fin.sum_univ_three, Complex.real_smul] <;>
    ring

private noncomputable def precessionInHamiltonian (ℏ : ℝ) (L : ComplexOrbitalMatrix) :
    ComplexOrbitalMatrix →ₗ[ℝ] ComplexOrbitalMatrix where
  toFun H := orbitalPrecession ℏ H L
  map_add' H G := by
    simp only [orbitalPrecession, add_mul, mul_add, add_sub_add_comm, smul_add]
  map_smul' a H := by
    simp only [orbitalPrecession, RingHom.id_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact smul_comm _ _ _

private theorem matrixAngularCollision_add (data : AngularKernelMoments Ω)
    (A B : Ω → ComplexOrbitalMatrix) (p : Ω) :
    matrixAngularCollision data (fun q => A q + B q) p =
      matrixAngularCollision data A p + matrixAngularCollision data B p := by
  simp only [matrixAngularCollision, add_sub_add_comm, smul_add, Finset.sum_add_distrib]

private theorem matrixAngularCollision_sum {ι : Type*} (s : Finset ι)
    (data : AngularKernelMoments Ω) (A : ι → Ω → ComplexOrbitalMatrix) (p : Ω) :
    matrixAngularCollision data (fun q => ∑ i ∈ s, A i q) p =
      ∑ i ∈ s, matrixAngularCollision data (A i) p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s h hi =>
    simp only [Finset.sum_insert h, matrixAngularCollision_add, hi]

/-- The precession of a direction-independent orbital observable is a purely
traceless degree-two test field, with collision eigenvalue -I₂ like the
coordinate quadrupoles. Its span need not be invariant under a second
precession. -/
theorem matrixAngularCollision_precession_fixedRadius (ℏ : ℝ) (data : AngularKernelMoments Ω)
    (c₁ c₂ r : ℝ) (L : ComplexOrbitalMatrix) (p : Ω) :
    matrixAngularCollision data
        (fun q => orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r q) L) p =
      -data.degreeTwoRate • orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r p) L := by
  let F := precessionInHamiltonian ℏ L
  have hF (q : Ω) :
      orbitalPrecession ℏ (fixedRadiusOrbitalHamiltonian data c₁ c₂ r q) L =
        ∑ a, ∑ b, quadrupoleMode data.direction a b q • F (orbitalQuadrupoleCoefficient c₁ c₂ r a b) := by
    change F (fixedRadiusOrbitalHamiltonian data c₁ c₂ r q) = _
    rw [fixedRadiusOrbitalHamiltonian_eq, map_add, F.map_smul, map_sum]
    have hz : F (1 : ComplexOrbitalMatrix) = 0 := by
      simp [F, precessionInHamiltonian, orbitalPrecession]
    simp only [hz, smul_zero, zero_add, map_sum, F.map_smul]
  simp_rw [hF]
  simp only [matrixAngularCollision_sum, matrixAngularCollision_quadrupole, Finset.smul_sum]

end QuantumTheory.Models.OrbitalRelaxation
