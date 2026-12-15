import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option linter.style.header false

open scoped Matrix

/-!
# Conductivity tensors

This module owns the representation-independent tensor structure of electrical conductivity. It does
not assume a Kubo, Bastin, Středa, Boltzmann, or other representation. Concrete transport formalisms
must supply the physical normalization needed to construct this tensor from their response data.

Longitudinal and Hall components are projections of the completed conductivity tensor rather than
properties of any one representation.
-/

namespace QuantumTheory
namespace Transport

noncomputable section

/-- Coordinate-indexed physical conductivity tensor, independent of how its components were
derived. -/
structure ConductivityTensor (ι : Type*) where
  /-- Conductivity component for one ordered measured/source coordinate pair. -/
  component : ι → ι → ℂ

namespace ConductivityTensor

variable {ι : Type*}

/-- Longitudinal conductivity along one selected coordinate. -/
noncomputable def longitudinal
    (conductivity : ConductivityTensor ι) (i : ι) : ℂ :=
  conductivity.component i i

/-- Hall conductivity component, defined as the antisymmetric part of the full conductivity tensor. -/
noncomputable def hallComponent
    (conductivity : ConductivityTensor ι) (i j : ι) : ℂ :=
  (conductivity.component i j - conductivity.component j i) / 2

/-- The Hall projection vanishes on the diagonal. -/
@[simp]
theorem hallComponent_self
    (conductivity : ConductivityTensor ι) (i : ι) :
    conductivity.hallComponent i i = 0 := by
  simp [hallComponent]

/-- Symmetric component of the completed physical conductivity tensor. This is distinct from
the symmetric part of a resistivity tensor, which is obtained only after tensor inversion. -/
noncomputable def symmetricComponent
    (conductivity : ConductivityTensor ι) (i j : ι) : ℂ :=
  (conductivity.component i j + conductivity.component j i) / 2

/-- Exchanging the measured and source indices leaves the symmetric projection unchanged. -/
theorem symmetricComponent_swap
    (conductivity : ConductivityTensor ι) (i j : ι) :
    conductivity.symmetricComponent j i =
      conductivity.symmetricComponent i j := by
  simp only [symmetricComponent, add_comm]

/-- Exchanging the measured and source indices reverses the Hall projection. -/
theorem hallComponent_swap
    (conductivity : ConductivityTensor ι) (i j : ι) :
    conductivity.hallComponent j i =
      -conductivity.hallComponent i j := by
  rw [hallComponent, hallComponent, ← neg_div, neg_sub]

/-- Longitudinal conductivity lies entirely in the symmetric projection. -/
@[simp]
theorem symmetricComponent_self
    (conductivity : ConductivityTensor ι) (i : ι) :
    conductivity.symmetricComponent i i = conductivity.longitudinal i := by
  unfold symmetricComponent longitudinal
  ring

/-- Every ordered conductivity component is its symmetric part plus its Hall part. -/
theorem component_eq_symmetricComponent_add_hallComponent
    (conductivity : ConductivityTensor ι) (i j : ι) :
    conductivity.component i j =
      conductivity.symmetricComponent i j + conductivity.hallComponent i j := by
  unfold symmetricComponent hallComponent
  ring

/-- In two dimensions the Hall part is an alternating form: under congruence
by the same real matrix on both slots, its single coefficient scales by the
determinant. The two slots must use the same transformation; this is not a
rule for arbitrary mixed measured/source representations. -/
theorem hallComponent_congruence (σ : ConductivityTensor (Fin 2))
    (R : Matrix (Fin 2) (Fin 2) ℝ) :
    ({ component := fun i j => ∑ k, ∑ l, ((R i k : ℂ) * (R j l : ℂ)) * σ.component k l } :
      ConductivityTensor (Fin 2)).hallComponent 0 1 =
      (R.det : ℂ) * σ.hallComponent 0 1 := by
  simp only [hallComponent, Matrix.det_fin_two, Fin.sum_univ_two, Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

/-- A planar congruence symmetry of determinant other than one forces the
Hall projection to vanish. In particular, an orientation-reversing unitary
spatial symmetry of a planar sample forbids Hall response, whereas a proper
rotation need not. Compare Seemann et al., arXiv:1507.04947, Eqs. (37), (39)
for the identical polar actions in charge transport. -/
theorem hallComponent_eq_zero_of_planar_congruence
    (σ : ConductivityTensor (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (hdet : R.det ≠ 1)
    (hinv : ∀ i j, (∑ k, ∑ l, ((R i k : ℂ) * (R j l : ℂ)) * σ.component k l) =
      σ.component i j) :
    ∀ i j, σ.hallComponent i j = 0 := by
  have h := σ.hallComponent_congruence R
  simp only [hallComponent, hinv] at h
  change σ.hallComponent 0 1 = (R.det : ℂ) * σ.hallComponent 0 1 at h
  have hdet' : (R.det : ℂ) ≠ 1 := by exact_mod_cast hdet
  have hz : σ.hallComponent 0 1 = 0 :=
    (mul_eq_zero.mp (show ((R.det : ℂ) - 1) * σ.hallComponent 0 1 = 0 by
      rw [sub_mul, one_mul, ← h, sub_self])).resolve_left (sub_ne_zero.mpr hdet')
  have hz' : σ.hallComponent 1 0 = 0 := by rw [hallComponent_swap, hz, neg_zero]
  simpa only [Fin.forall_fin_two, hallComponent_self, hz, hz', true_and, and_true]

/-- Planar isotropy under proper rotations permits a Hall term. Compare the in-plane block
of the 4/m class in Seemann et al., arXiv:1507.04947, Eq. (43) and Table V. Neither a
reflection nor time-reversal symmetry is imposed. -/
def IsPlanarIsotropic (conductivity : ConductivityTensor (Fin 2)) : Prop :=
  conductivity.component 1 1 = conductivity.component 0 0 ∧
    conductivity.component 1 0 = -conductivity.component 0 1

/-- A single proper rotation other than the identity or a half-turn forces
planar isotropy, but permits Hall response. The index order of `R σ Rᵀ = σ`
is that of the two-direction conductivity covariance law. Compare Seemann
et al., arXiv:1507.04947, Eq. (43) with the inverse rotation. -/
theorem planarRotationInvariant_iff_isPlanarIsotropic
    (σ : ConductivityTensor (Fin 2)) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c]
    (∀ i j, (∑ k, ∑ l, ((R i k : ℂ) * (R j l : ℂ)) * σ.component k l) =
      σ.component i j) ↔ σ.IsPlanarIsotropic := by
  have hn : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hs' := Complex.ofReal_ne_zero.mpr hs
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.forall_fin_two,
    Complex.ofReal_neg, mul_neg, neg_mul, neg_neg]
  constructor
  · rintro ⟨⟨h₀, h₁⟩, _⟩
    constructor <;> apply mul_left_cancel₀ hs'
    · linear_combination (s : ℂ) * h₀ - (c : ℂ) * h₁ -
        (s * σ.component 1 1 - c * σ.component 0 1) * hn
    · linear_combination -(c : ℂ) * h₀ - (s : ℂ) * h₁ -
        (s * σ.component 1 0 - c * σ.component 0 0) * hn
  · rintro ⟨hd, ha⟩
    rw [hd, ha]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · linear_combination σ.component 0 0 * hn
    · linear_combination σ.component 0 1 * hn
    · linear_combination -σ.component 0 1 * hn
    · linear_combination σ.component 0 0 * hn

/-- For a planar-isotropic tensor, the Hall projection equals the ordered xy component. -/
theorem hallComponent_zero_one_eq_of_isPlanarIsotropic
    (conductivity : ConductivityTensor (Fin 2))
    (hiso : conductivity.IsPlanarIsotropic) :
    conductivity.hallComponent 0 1 = conductivity.component 0 1 := by
  rw [hallComponent, hiso.2]
  ring

/-- Onsager–Casimir reciprocity as a *property* of a magnetization-indexed physical
conductivity family. A concrete Kubo model must establish this hypothesis using its
time-reversal and current/source transformation laws; it is not automatic for a tensor. -/
def IsOnsagerReciprocal {M : Type*}
    (conductivity : M → ConductivityTensor ι) (reverse : M → M) : Prop :=
  ∀ m i j,
    (conductivity m).component i j =
      (conductivity (reverse m)).component j i

/-- Conditional Onsager reciprocity makes the symmetric conductivity even under reversal. -/
theorem symmetricComponent_reverse {M : Type*}
    (conductivity : M → ConductivityTensor ι) (reverse : M → M)
    (hreciprocal : IsOnsagerReciprocal conductivity reverse)
    (m : M) (i j : ι) :
    (conductivity m).symmetricComponent i j =
      (conductivity (reverse m)).symmetricComponent i j := by
  simpa only [symmetricComponent, hreciprocal m i j, hreciprocal m j i] using
    symmetricComponent_swap (conductivity (reverse m)) i j

/-- Conditional Onsager reciprocity makes Hall conductivity odd under reversal. -/
theorem hallComponent_reverse {M : Type*}
    (conductivity : M → ConductivityTensor ι) (reverse : M → M)
    (hreciprocal : IsOnsagerReciprocal conductivity reverse)
    (m : M) (i j : ι) :
    (conductivity m).hallComponent i j =
      -(conductivity (reverse m)).hallComponent i j := by
  simpa only [hallComponent, hreciprocal m i j, hreciprocal m j i] using
    hallComponent_swap (conductivity (reverse m)) i j

/-- A diagonal (longitudinal) conductivity is even under Onsager reversal. -/
theorem longitudinal_reverse {M : Type*}
    (conductivity : M → ConductivityTensor ι) (reverse : M → M)
    (hreciprocal : IsOnsagerReciprocal conductivity reverse)
    (m : M) (i : ι) :
    (conductivity m).longitudinal i =
      (conductivity (reverse m)).longitudinal i := by
  simpa only [longitudinal] using hreciprocal m i i

end ConductivityTensor

end
end Transport
end QuantumTheory
