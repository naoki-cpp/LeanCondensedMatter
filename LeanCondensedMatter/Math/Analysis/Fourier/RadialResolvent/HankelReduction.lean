import LeanCondensedMatter.Math.Analysis.Fourier.RadialResolvent.CutoffLimit
import LeanCondensedMatter.Math.Analysis.SpecialFunctions.Bessel.Series
import Mathlib.Analysis.RCLike.Sqrt

set_option linter.style.header false

/-!
# Fixed-center Fourier UV boundary: half-plane Hankel reduction

For the free resolvent see [Alexander, Cor. 2.2.13, (2.19)–(2.20)](https://angusalexander.me/pdf/thesis.pdf#page=29).
In two dimensions, replacing the kernel of (H₀ − s/v²)⁻¹ by that of (s − v²H₀)⁻¹
and removing the (2π)⁻² Fourier prefactor multiplies i/4 by −(2π)²/v².

This file records the proposed outgoing two-dimensional
Helmholtz resolvent and rigorously reduces its identification with the
existing fixed-center Fourier UV value to **one upper-half-plane, positive-
radius Fourier–Hankel transform identity**.

For an upper-half-plane quadratic center `s` the proposed result is

  ∫₀∞ 2π p J₀(pc)/(s-v²p²) dp
    = -(i π²/v²) (J₀(k r) + i Y₀(k r)),

where `r=|c|` and `k=√s/|v|`, with the *principal* complex square root
and the concrete DLMF Y₀ series. Here the integral denotes the already
constructed cutoff limit; this argument does not require absolute convergence.
The outgoing identity itself requires a contour/resolvent transform theorem
that is not in Mathlib, and **is not asserted or assumed unconditionally**.

The existing evenness and Schwarz reflection of the Fourier UV value
show that it suffices to prove the upper-half-plane identity at r>0.
The lower-half-plane candidate is defined as the Schwarz reflection of
the upper-half-plane outgoing candidate, respecting the logarithmic branch cut.
-/

namespace RadialResolvent

noncomputable section

open BesselSecondKind
open scoped ComplexConjugate

/-- Dimensionless Bessel argument `√s |c| / |v|` for a fixed quadratic
spectral center. The absolute values are essential: the radial Fourier
kernel depends only on `v²` and `|c|`. -/
def hankelArgument
    (v c : ℝ) (center : ℂ) : ℂ :=
  Complex.sqrt center * (((|c| / |v| : ℝ) : ℂ))

/-- The outgoing first-kind, order-zero Hankel *candidate* for the
unrenormalized fixed-center UV radial Fourier transform, in the
Fourier convention with full angular factor `2π J₀`.
The formula uses the concrete entire-plus-logarithm Y₀ series.
This definition alone does not establish equality with the Fourier UV integral. -/
def outgoingHankelCandidate
    (v c : ℝ) (center : ℂ) : ℂ :=
  (-(Complex.I * (((Real.pi : ℝ) : ℂ) ^ 2 / (v : ℂ) ^ 2))) *
    (Complex.besselJ 0 (hankelArgument v c center) +
      Complex.I * besselY0Series (hankelArgument v c center))

/-- Lower-half-plane candidate obtained by Schwarz reflection from
the upper-half-plane outgoing expression. The *quadratic spectral center*
may lie below the real axis even for a physically retarded Green function
(e.g. at negative probe energy); lower/upper here do not label the
retarded/advanced spectral side. This definition preserves the
square-root and logarithmic branches and does not silently equate
`conj (Y₀ z)` with `Y₀ (conj z)` on the branch cut. -/
def reflectedHankelCandidate
    (v c : ℝ) (center : ℂ) : ℂ :=
  conj (outgoingHankelCandidate v c (conj center))

/-- Outgoing Bessel/Hankel reference depends on radius only through
`|c|`, just like the exact finite-cutoff Fourier transform. -/
theorem outgoingHankelCandidate_neg
    (v c : ℝ) (center : ℂ) :
    outgoingHankelCandidate v (-c) center =
      outgoingHankelCandidate v c center := by
  simp [outgoingHankelCandidate,
    hankelArgument, abs_neg]

/-- The lower-half-plane candidate inherits the same radial parity. -/
theorem reflectedHankelCandidate_neg
    (v c : ℝ) (center : ℂ) :
    reflectedHankelCandidate v (-c) center =
      reflectedHankelCandidate v c center := by
  simp only [reflectedHankelCandidate,
    outgoingHankelCandidate_neg]

/-- The *only genuinely new* Fourier–Hankel integral identity needed
for a fixed velocity is the upper-half-plane identity at positive radius.
This is an explicit proposition, not an axiom and not proved here. -/
def HasOutgoingHankelTransform (v : ℝ) : Prop :=
  v ≠ 0 ∧
    ∀ (radius : ℝ) (center : ℂ), 0 < radius → 0 < center.im →
      fourierTransform v radius center =
        outgoingHankelCandidate v radius center

/-- If the upper-half-plane Fourier–Hankel identity is established at
positive radius, the result extends to *both signs* of every nonzero
real radius by the already-proved Fourier parity. -/
theorem fourierTransform_eq_outgoing_of_upper
    (v c : ℝ) (center : ℂ)
    (hc : c ≠ 0) (hupperCenter : 0 < center.im)
    (hupper : HasOutgoingHankelTransform v) :
    fourierTransform v c center =
      outgoingHankelCandidate v c center := by
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · have h := hupper.2 (-c) center (neg_pos.mpr hneg) hupperCenter
    rw [fourierTransform_neg v c center hupper.1 hc (ne_of_gt hupperCenter),
      outgoingHankelCandidate_neg] at h
    exact h
  · exact hupper.2 c center hpos hupperCenter

/-- The lower-half-plane fixed-center transform follows
*without another contour integral*: Schwarz reflection of the exact
Fourier UV boundary turns the upper-plane expression into its
lower-plane Schwarz reflection. -/
theorem fourierTransform_eq_reflected_of_upper
    (v c : ℝ) (center : ℂ)
    (hc : c ≠ 0) (hlowerCenter : center.im < 0)
    (hupper : HasOutgoingHankelTransform v) :
    fourierTransform v c center =
      reflectedHankelCandidate v c center := by
  have hconjIm : 0 < (conj center).im := by
    rw [Complex.conj_im]
    exact neg_pos.mpr hlowerCenter
  have hupperReflected :=
    fourierTransform_eq_outgoing_of_upper
      v c (conj center) hc hconjIm hupper
  have hreflection :=
    fourierTransform_conj
      v c (conj center) hupper.1 hc (ne_of_gt hconjIm)
  calc
    fourierTransform v c center =
        conj (fourierTransform v c (conj center)) := by
      simpa using hreflection.symm
    _ = conj (outgoingHankelCandidate v c (conj center)) :=
      congrArg conj hupperReflected
    _ = reflectedHankelCandidate v c center := rfl

/-- Fixed-center half-plane Fourier–Hankel formula for nonreal quadratic
spectral center, *conditional only on the single upper branch identity*.
Both the lower branch and negative radius are reduced to already
proved symmetries. -/
theorem fourierTransform_eq_hankel_of_upper
    (v c : ℝ) (center : ℂ)
    (hc : c ≠ 0) (hcenter : center.im ≠ 0)
    (hupper : HasOutgoingHankelTransform v) :
    fourierTransform v c center =
      if 0 < center.im then
        outgoingHankelCandidate v c center
      else reflectedHankelCandidate v c center := by
  by_cases him : 0 < center.im
  · simpa [him] using
      (fourierTransform_eq_outgoing_of_upper
        v c center hc him hupper)
  · have hlower : center.im < 0 := lt_of_le_of_ne (le_of_not_gt him) hcenter
    simpa [him] using
      (fourierTransform_eq_reflected_of_upper
        v c center hc hlower hupper)

/-- **Exact logical reduction:** the Fourier UV limit equals the half-plane
Hankel expression for all nonreal centers and nonzero radii if and only
if the positive-radius upper-half-plane transform holds.
The forward implication specializes; the reverse uses parity and
Schwarz reflection. No Fourier–Hankel integral is assumed proved. -/
theorem fourierTransform_eq_hankel_iff_upper
    (v : ℝ) (hv : v ≠ 0) :
    (∀ (c : ℝ) (center : ℂ), c ≠ 0 → center.im ≠ 0 →
      fourierTransform v c center =
        if 0 < center.im then
          outgoingHankelCandidate v c center
        else reflectedHankelCandidate v c center) ↔
      HasOutgoingHankelTransform v := by
  constructor
  · intro h
    refine ⟨hv, ?_⟩
    intro c center hc him
    have hresult := h c center (ne_of_gt hc) (ne_of_gt him)
    simpa [him] using hresult
  · intro h c center hc him
    exact fourierTransform_eq_hankel_of_upper
      v c center hc him h

end

end RadialResolvent
