import LeanCondensedMatter.Math.RingTheory.HarmonicQuadratic
import LeanCondensedMatter.Math.RingTheory.HarmonicRotation
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.CartesianOrbital
import LeanCondensedMatter.QuantumMechanics.AngularMomentum.DOrbital

/-! # Cartesian orbitals as solid harmonics

The coefficient equivalences in degrees one and two intertwine every
spatial rotation, including the one-parameter subgroups defining momentum.
-/

namespace QuantumTheory

open MvPolynomial Matrix
open scoped Matrix

theorem cartesianOrbitalFunction_eq_eval (radial : (Fin 3 → ℂ) → ℂ) (c x : Fin 3 → ℂ) :
    cartesianOrbitalFunction radial c x =
      radial x * eval x (linearHarmonicEquiv c).val := by
  rw [cartesianOrbitalFunction, show (linearHarmonicEquiv c).val = linearForm c from rfl,
    eval_linearForm]

theorem cartesianOrbitalRepresentation_harmonic (g : specialOrthogonalGroup (Fin 3) ℝ)
    (c : Fin 3 → ℂ) :
    linearHarmonicEquiv (cartesianOrbitalRepresentation g c) =
      harmonicRepresentation (Fin 3) 1 g (linearHarmonicEquiv c) := by
  apply harmonic_ext
  intro x
  rw [eval_harmonicRepresentation]
  change eval x (linearForm (Complex.ofRealHom.mapMatrix g.val *ᵥ c)) =
    eval ((Complex.ofRealHom.mapMatrix g.val)ᵀ *ᵥ x) (linearForm c)
  rw [eval_linearForm, eval_linearForm, dotProduct_transpose_mulVec, dotProduct_comm]

theorem dOrbitalRepresentation_harmonic (g : specialOrthogonalGroup (Fin 3) ℝ)
    (Q : symmetricTraceFree ℂ) :
    quadraticHarmonicEquiv (dOrbitalRepresentation g Q) =
      harmonicRepresentation (Fin 3) 2 g (quadraticHarmonicEquiv Q) := by
  apply harmonic_ext
  intro x
  rw [eval_harmonicRepresentation]
  change eval x (quadraticPolynomial (dOrbitalRepresentation g Q).val) =
    eval ((Complex.ofRealHom.mapMatrix g.val)ᵀ *ᵥ x) (quadraticPolynomial Q.val)
  rw [eval_quadraticPolynomial, eval_quadraticPolynomial]
  exact dOrbitalRepresentation_pullback g Q x

end QuantumTheory
