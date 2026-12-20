import LeanCondensedMatter.Models.OrbitalRelaxation.Finite

set_option linter.style.header false

/-!
# Hamiltonian obstruction to an exact quadrupole closure

On the equator normal to the selected polarization, a linear combination of
same-radius samples annihilates all angular polynomials of degree at most two.
For the actual double commutator it instead detects the anisotropy
`c₁² - c₂²`. Thus the full matrix-valued constant/linear/quadratic ansatz
is not invariant under the Hamiltonian commutator in this regime. This does not
rule out a controlled weak-precession approximation or identify any scattering
time with the polarization decay time.

The input is the Cartesian Hamiltonian of Sohn, Lee and Lee, Phys. Rev. Lett.
132, 246301 (2024), Eq. (2) and supplemental Sec. I.A.
-/

namespace QuantumTheory.Models.OrbitalRelaxation

open scoped Matrix

private noncomputable def equatorialContrast (r : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  let s := Real.sqrt (r ^ 2 / 2)
  f r 0 + f (-r) 0 + f 0 r + f 0 (-r) -
    (f s s + f s (-s) + f (-s) s + f (-s) (-s))

private theorem equatorialContrast_quadratic (r a b c d e f : ℝ) :
    equatorialContrast r (fun x y => a + x * b + y * c + x ^ 2 * d + x * y * e + y ^ 2 * f) =
      0 := by
  unfold equatorialContrast
  have hs : (Real.sqrt (r ^ 2 / 2)) ^ 2 = r ^ 2 / 2 := Real.sq_sqrt (by positivity)
  linear_combination (-4 * d - 4 * f) * hs

private theorem orbitalDoubleCommutator_equatorial (c₁ c₂ x y : ℝ) :
    orbitalDoubleCommutator 2 c₁ c₂ ![x, y, 0] =
      c₁ ^ 2 * (x ^ 2 - y ^ 2) ^ 2 + 4 * c₂ ^ 2 * x ^ 2 * y ^ 2 := by
  rw [orbitalDoubleCommutator_eq_polynomial]
  norm_num [orbitalPolynomial, show (2 : Fin 3) + 1 = 0 by decide,
    show (2 : Fin 3) + 2 = 1 by decide]
  ring

private theorem equatorialContrast_orbitalDoubleCommutator (r c₁ c₂ : ℝ) :
    equatorialContrast r (fun x y => orbitalDoubleCommutator 2 c₁ c₂ ![x, y, 0]) =
      4 * r ^ 4 * (c₁ ^ 2 - c₂ ^ 2) := by
  unfold equatorialContrast
  simp only [orbitalDoubleCommutator_equatorial, neg_sq]
  have hs : (Real.sqrt (r ^ 2 / 2)) ^ 2 = r ^ 2 / 2 := Real.sq_sqrt (by positivity)
  rw [hs]
  ring

/-- The physical double-commutator coefficient cannot be the restriction of a
quadratic polynomial on the equator at nonzero radius if the squared couplings
differ. No assertion is made here in the exceptional isotropic-square case. -/
theorem orbitalDoubleCommutator_not_quadratic_on_equator
    {c₁ c₂ r : ℝ} (hr : r ≠ 0) (hc : c₁ ^ 2 ≠ c₂ ^ 2) :
    ¬ ∃ a b c d e f : ℝ, ∀ x y : ℝ, x ^ 2 + y ^ 2 = r ^ 2 →
      orbitalDoubleCommutator 2 c₁ c₂ ![x, y, 0] =
        a + x * b + y * c + x ^ 2 * d + x * y * e + y ^ 2 * f := by
  rintro ⟨a, b, c, d, e, f, h⟩
  have hax : r ^ 2 + (0 : ℝ) ^ 2 = r ^ 2 := by ring
  have hay : (0 : ℝ) ^ 2 + r ^ 2 = r ^ 2 := by ring
  have hzero : equatorialContrast r (fun x y => orbitalDoubleCommutator 2 c₁ c₂ ![x, y, 0]) =
      0 := by
    calc
      _ = equatorialContrast r (fun x y =>
          a + x * b + y * c + x ^ 2 * d + x * y * e + y ^ 2 * f) := by
        unfold equatorialContrast
        generalize hsqrt : Real.sqrt (r ^ 2 / 2) = s
        have hs : s ^ 2 = r ^ 2 / 2 := by
          rw [← hsqrt, Real.sq_sqrt (by positivity)]
        have hss : s ^ 2 + s ^ 2 = r ^ 2 := by linarith
        simp only [h r 0 hax, h (-r) 0 (by simpa only [neg_sq] using hax),
          h 0 r hay, h 0 (-r) (by simpa only [neg_sq] using hay), h s s hss,
          h s (-s) (by simpa only [neg_sq] using hss),
          h (-s) s (by simpa only [neg_sq] using hss),
          h (-s) (-s) (by simpa only [neg_sq] using hss)]
      _ = 0 := equatorialContrast_quadratic r a b c d e f
  rw [equatorialContrast_orbitalDoubleCommutator] at hzero
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hr)) (sub_ne_zero.mpr hc) hzero

/-- Matrix-valued angular polynomials of degree at most two, restricted to
the equator of radius `r`. This includes, but does not assume, even parity. -/
def EquatorialQuadratic (r : ℝ) (F : ℝ → ℝ → OrbitalMatrix) : Prop :=
  ∃ A B C D E K : OrbitalMatrix, ∀ x y : ℝ, x ^ 2 + y ^ 2 = r ^ 2 →
    F x y = A + x • B + y • C + x ^ 2 • D + (x * y) • E + y ^ 2 • K

/-- One application of the Hamiltonian commutator cannot preserve the
degree-at-most-two angular ansatz as a whole. Otherwise two applications to
the constant Cartesian generator would still be quadratic, contrary to its
computed double-commutator trace. Scalar factors in the physical Liouvillian
do not enter this test. -/
theorem orbitalCommutator_not_preserves_equatorialQuadratic
    {c₁ c₂ r : ℝ} (hr : r ≠ 0) (hc : c₁ ^ 2 ≠ c₂ ^ 2) :
    ¬ ∀ F : ℝ → ℝ → OrbitalMatrix, EquatorialQuadratic r F →
      EquatorialQuadratic r (fun x y =>
        orbitalHamiltonian c₁ c₂ ![x, y, 0] * F x y -
          F x y * orbitalHamiltonian c₁ c₂ ![x, y, 0]) := by
  intro h
  let G := Matrix.cartesianRotationGenerator (R := ℝ) 2
  have hG : EquatorialQuadratic r (fun _ _ => G) := by
    exact ⟨G, 0, 0, 0, 0, 0, fun x y _ => by simp⟩
  obtain ⟨A, B, C, D, E, K, h₂⟩ := h _ (h _ hG)
  exact orbitalDoubleCommutator_not_quadratic_on_equator hr hc
    ⟨-Matrix.trace (A * G) / 2, -Matrix.trace (B * G) / 2, -Matrix.trace (C * G) / 2,
     -Matrix.trace (D * G) / 2, -Matrix.trace (E * G) / 2, -Matrix.trace (K * G) / 2,
     fun x y hxy => by
       let H := orbitalHamiltonian c₁ c₂ ![x, y, 0]
       let M := H * G - G * H
       change -Matrix.trace ((H * M - M * H) * G) / 2 = _
       have hh := h₂ x y hxy
       change H * M - M * H = _ at hh
       rw [hh]
       simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
       ring⟩

end QuantumTheory.Models.OrbitalRelaxation
