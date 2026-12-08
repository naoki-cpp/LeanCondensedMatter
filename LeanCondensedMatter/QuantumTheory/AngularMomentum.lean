import Mathlib.Algebra.Lie.Sl2
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

set_option linter.style.header false

/-!
# Angular momentum from rotational covariance and highest-weight representations

Differentiating the finite-rotation covariance of transverse generators gives the
cyclic Lie brackets. The same physical rotation derivative is used in the
fixed-axis spinor and orbital pullback realizations. Then use Mathlib's `IsSl2Triple` and `HasPrimitiveVectorWith` directly, with the
dimensionless conventions `h = 2 J_z/ℏ, e = J₊ / ℏ, f = J₋ / ℏ`.
The highest weight n = 2j is a natural number in a finite-dimensional
highest-weight representation by Mathlib's
`HasPrimitiveVectorWith.exists_nat`. Its lowering chain has n+1 distinct
weights; Mathlib's `pow_toEnd_f_eq_zero_of_eq_nat` gives the endpoint under
the finite-dimensional hypothesis.

The quadratic Casimir is J²/ℏ². These are algebraic angular-momentum
multiplets, not a construction of a unitary SO(3) or SU(2) representation,
an atomic Schrödinger eigenfunction, or an orthonormal orbital basis.
Integer orbital j requires the additional full-rotation periodicity
condition, as opposed to the spinor double-cover convention.
See e.g. Sakurai and Napolitano, Modern Quantum Mechanics, chapter
"Theory of Angular Momentum"; the underlying sl₂ ladder identities are
already formalized in Mathlib.Algebra.Lie.Sl2.
-/

namespace QuantumTheory.AngularMomentum

/-- Physical infinitesimal generator of a rotation curve, also after evaluating the
curve on a vector or taking a matrix entry. Differentiability at zero is required
for a physical interpretation; as with Mathlib's deriv, the definition is total. -/
noncomputable def rotationGenerator {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedSpace ℂ W] (ℏ : ℝ) (U : ℝ → W) : W :=
  (Complex.I * (ℏ : ℂ)) • deriv U 0

section RotationCovariance

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Differentiate rotational covariance of a transverse operator:
U(t) B U(-t) = cos(t) B + sin(t) C implies [U'(0),B] = C.
This uses the rotation law, not the angular-momentum commutator as a hypothesis.
For a representation, the conjugation identity comes from rotating the axis.
Only the stated differentiable curves are used here, not a global group integration. -/
theorem lie_deriv_of_rotationCovariance
    (U : ℝ → A) (D B C : A) (hzero : U 0 = 1)
    (hU : HasDerivAt U D 0)
    (hcov : ∀ s : ℝ, U s * B * U (-s) = Real.cos s • B + Real.sin s • C) :
    ⁅D, B⁆ = C := by
  have hneg : HasDerivAt (fun s : ℝ => U (-s)) (-D) 0 := by
    have h := hU.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).neg) (by simp)
    simpa [Function.comp_def] using h
  have hleft := (hU.mul_const B).mul hneg
  have hr : HasDerivAt (fun s : ℝ => Real.cos s • B + Real.sin s • C) C 0 := by
    simpa using ((Real.hasDerivAt_cos 0).smul_const B).add
      ((Real.hasDerivAt_sin 0).smul_const C)
  have hl : HasDerivAt (fun s : ℝ => U s * B * U (-s)) (D * B - B * D) 0 := by
    simpa [hzero, sub_eq_add_neg] using hleft
  have heq : (fun s : ℝ => U s * B * U (-s)) =
      (fun s : ℝ => Real.cos s • B + Real.sin s • C) := funext hcov
  rw [heq] at hl
  simpa only [LieRing.of_associative_ring_bracket] using hl.unique hr

end RotationCovariance

section RotationLieAlgebra

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The complexified Cartesian infinitesimal rotation generators give Mathlib's
sl₂ triple. D_a = U_a'(0) are the dimensionless skew generators, so J_a/ℏ = i D_a.
Use the cyclic instances of rotational covariance to supply the three brackets.
The nonzero hypothesis is needed by Mathlib's IsSl2Triple; zero actions are allowed
in representations of the ambient triple. -/
theorem isSl2Triple_of_rotationBrackets
    (Dx Dy Dz : L)
    (hxy : ⁅Dx, Dy⁆ = Dz) (hyz : ⁅Dy, Dz⁆ = Dx) (hzx : ⁅Dz, Dx⁆ = Dy)
    (hz : Dz ≠ 0) :
    IsSl2Triple ((2 * Complex.I) • Dz) (Complex.I • Dx - Dy) (Complex.I • Dx + Dy) := by
  have hyx : ⁅Dy, Dx⁆ = -Dz := by
    rw [← neg_eq_iff_eq_neg, lie_skew, hxy]
  have hzy : ⁅Dz, Dy⁆ = -Dx := by
    rw [← neg_eq_iff_eq_neg, lie_skew, hyz]
  refine ⟨smul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) hz, ?_, ?_, ?_⟩
  · simp only [sub_lie, add_lie, lie_add, lie_smul, smul_lie, lie_self, smul_zero,
      hxy, hyx, smul_neg, smul_smul, sub_neg_eq_add, zero_add, sub_zero, add_zero]
    module
  · simp only [lie_sub, smul_lie, lie_smul, hzx, hzy, smul_sub, smul_neg,
      smul_smul, two_smul, Complex.I_sq]
    module
  · simp only [lie_add, smul_lie, lie_smul, hzx, hzy, smul_add, smul_neg,
      smul_smul, two_smul, Complex.I_sq]
    module

end RotationLieAlgebra

section RotationRepresentation

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormedAlgebra ℂ A]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Three cyclic rotation-covariance identities suffice to recover the
highest-weight algebra directly from differentiable rotation curves.
They express the finite-rotation covariance of the infinitesimal axes.
For a full rotation group representation they are to be obtained from the
group conjugation law; this theorem isolates the analytic differentiation
step without constructing that group representation. -/
theorem isSl2Triple_of_rotationCovariance
    (Ux Uy Uz : ℝ → A) (Dx Dy Dz : A)
    (hx₀ : Ux 0 = 1) (hy₀ : Uy 0 = 1) (hz₀ : Uz 0 = 1)
    (hx : HasDerivAt Ux Dx 0) (hy : HasDerivAt Uy Dy 0) (hz : HasDerivAt Uz Dz 0)
    (hxy : ∀ s : ℝ, Ux s * Dy * Ux (-s) = Real.cos s • Dy + Real.sin s • Dz)
    (hyz : ∀ s : ℝ, Uy s * Dz * Uy (-s) = Real.cos s • Dz + Real.sin s • Dx)
    (hzx : ∀ s : ℝ, Uz s * Dx * Uz (-s) = Real.cos s • Dx + Real.sin s • Dy)
    (hnz : Dz ≠ 0) :
    IsSl2Triple ((2 * Complex.I) • Dz) (Complex.I • Dx - Dy) (Complex.I • Dx + Dy) :=
  isSl2Triple_of_rotationBrackets Dx Dy Dz
    (lie_deriv_of_rotationCovariance Ux Dx Dy Dz hx₀ hx hxy)
    (lie_deriv_of_rotationCovariance Uy Dy Dz Dx hy₀ hy hyz)
    (lie_deriv_of_rotationCovariance Uz Dz Dx Dy hz₀ hz hzx) hnz

end RotationRepresentation

open LieModule

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
variable [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- The dimensionless quadratic angular momentum, written in the highest-weight
normalization as H²/4 + H/2 + FE. Here H, E and F denote the representation
actions of h, e and f. -/
noncomputable def casimir (h e f : L) : Module.End ℂ V :=
  (1 / 4 : ℂ) • (toEnd ℂ L V h ^ 2) +
    (1 / 2 : ℂ) • toEnd ℂ L V h + toEnd ℂ L V f * toEnd ℂ L V e

variable {h e f : L} {t : IsSl2Triple h e f} {v : V}

/-- The lowering descendants indexed by k = 0,...,n are linearly independent:
their h weights n-2k are distinct and each descendant is nonzero. Thus their
span has the canonical algebraic multiplet basis (use LinearIndependent.span).
For orbital angular momentum n = 2l, this gives 2l+1 independent states. -/
theorem highestWeight_linearIndependent {n : ℕ}
    (P : t.HasPrimitiveVectorWith v (n : ℂ)) :
    LinearIndependent ℂ (fun k : Fin (n + 1) => (toEnd ℂ L V f ^ k.val) v) := by
  apply (toEnd ℂ L V h).eigenvectors_linearIndependent'
    (fun k : Fin (n + 1) => (n : ℂ) - 2 * (k.val : ℂ))
  · intro i j hij
    apply Fin.ext
    have hc : (i.val : ℂ) = (j.val : ℂ) := by
      linear_combination (-1 / 2 : ℂ) * hij
    exact_mod_cast hc
  · intro k
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    exact ⟨P.lie_h_pow_toEnd_f k.val,
      P.pow_toEnd_f_ne_zero_of_eq_nat rfl (Nat.le_of_lt_succ k.isLt)⟩

/-- The Casimir acts on every lowering descendant by j(j+1), with j=n/2.
This applies to any supplied sl₂ representation; no radial potential, site
geometry, or specific spin/orbital model enters the proof. -/
theorem casimir_apply_highestWeight {n : ℕ}
    (P : t.HasPrimitiveVectorWith v (n : ℂ)) (k : ℕ) :
    casimir (V := V) h e f ((toEnd ℂ L V f ^ k) v) =
      ((n : ℂ) / 2 * ((n : ℂ) / 2 + 1)) • ((toEnd ℂ L V f ^ k) v) := by
  let H := toEnd ℂ L V h
  let E := toEnd ℂ L V e
  let F := toEnd ℂ L V f
  have hh : H ((F ^ k) v) = ((n : ℂ) - 2 * (k : ℂ)) • ((F ^ k) v) :=
    P.lie_h_pow_toEnd_f k
  have hfe : F (E ((F ^ k) v)) =
      ((k : ℂ) * ((n : ℂ) - (k : ℂ) + 1)) • ((F ^ k) v) := by
    cases k with
    | zero =>
      have he : E v = 0 := P.lie_e
      simp [he]
    | succ k =>
      have he : E ((F ^ (k + 1)) v) =
          (((k : ℂ) + 1) * ((n : ℂ) - (k : ℂ))) • ((F ^ k) v) := by
        simpa only [Nat.cast_add, Nat.cast_one, toEnd_apply_apply, E, F] using
          P.lie_e_pow_succ_toEnd_f k
      rw [he, map_smul, ← Module.End.mul_apply, ← pow_succ']
      congr 1 <;> push_cast <;> ring
  change ((1 / 4 : ℂ) • H ^ 2 + (1 / 2 : ℂ) • H + F * E) ((F ^ k) v) = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply, pow_two, Module.End.mul_apply,
    hfe, hh, map_smul, smul_smul]
  module

end QuantumTheory.AngularMomentum

namespace QuantumTheory.AngularMomentum

/-- If the highest-weight rotation phase for a full 2π turn is trivial,
the highest weight n=2j is even. The phase condition must be supplied by a
rotation representation; this is not a proof that every sl₂ action integrates
to SO(3). The opposite sign convention for the phase is equivalent. -/
theorem highestWeight_even_of_fullRotation (n : ℕ)
    (h : Complex.exp ((n : ℂ) * ((Real.pi : ℂ) * Complex.I)) = 1) : Even n := by
  obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp h
  have hπ : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  have heq : (n : ℂ) * ((Real.pi : ℂ) * Complex.I) =
      (2 * (z : ℂ)) * ((Real.pi : ℂ) * Complex.I) := by
    rw [hz]
    ring
  have hc : (n : ℂ) = 2 * (z : ℂ) := mul_right_cancel₀ hπ heq
  have hi : (n : ℤ) = 2 * z := by exact_mod_cast hc
  exact ⟨z.toNat, by omega⟩

end QuantumTheory.AngularMomentum
