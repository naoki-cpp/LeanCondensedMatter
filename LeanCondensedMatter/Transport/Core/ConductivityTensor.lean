import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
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

/-- Fixed-control symmetry of a planar charge tensor, with the same polar
action on both slots. An antiunitary operation exchanges the slots, without
conjugating the response. See Seemann et al., arXiv:1507.04947, Eqs. (37)–(40),
with the transposed coordinate matrix. This is a constraint on the tensor,
not a construction of a microscopic symmetry. -/
def IsPlanarSymmetry (σ : ConductivityTensor (Fin 2))
    (R : Matrix (Fin 2) (Fin 2) ℝ) (antiunitary : Bool) : Prop :=
  ∀ i j, (∑ k, ∑ l, ((R i k : ℂ) * (R j l : ℂ)) * σ.component k l) =
    if antiunitary then σ.component j i else σ.component i j

/-- A unitary mirror or an antiunitary proper rotation of the plane forbids
charge Hall response. The determinant is that of the planar action, not that
of a three-dimensional extension. -/
theorem hallComponent_eq_zero_of_planar_symmetry
    (σ : ConductivityTensor (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ) (antiunitary : Bool)
    (hdet : R.det ≠ if antiunitary then -1 else 1)
    (hinv : σ.IsPlanarSymmetry R antiunitary) :
    ∀ i j, σ.hallComponent i j = 0 := by
  have hz : σ.hallComponent 0 1 = 0 := by
    by_contra hne
    apply hdet
    apply Complex.ofReal_injective
    apply mul_right_cancel₀ hne
    rw [← σ.hallComponent_congruence R]
    unfold IsPlanarSymmetry at hinv
    simp only [hallComponent, hinv]
    cases antiunitary <;> simp [← neg_div, neg_sub]
  have hz' : σ.hallComponent 1 0 = 0 := by rw [hallComponent_swap, hz, neg_zero]
  simpa only [Fin.forall_fin_two, hallComponent_self, hz, hz', true_and, and_true]

/-- A family of planar magnetic symmetries allows a nonzero Hall component
exactly when each unitary action has planar determinant +1 and each antiunitary
action has −1. The alternating tensor witnesses simultaneous compatibility;
no nonzero response of any particular material is implied. -/
theorem exists_nonzero_planar_hall_iff {G : Type*}
    (R : G → Matrix (Fin 2) (Fin 2) ℝ) (antiunitary : G → Bool) :
    (∃ σ : ConductivityTensor (Fin 2), σ.hallComponent 0 1 ≠ 0 ∧
      ∀ g, σ.IsPlanarSymmetry (R g) (antiunitary g)) ↔
    ∀ g, (R g).det = if antiunitary g then -1 else 1 := by
  constructor
  · rintro ⟨σ, hne, hinv⟩ g
    by_contra h
    exact hne (σ.hallComponent_eq_zero_of_planar_symmetry _ _ h (hinv g) 0 1)
  · intro h
    refine ⟨⟨!![0, 1; -1, 0]⟩, by norm_num [hallComponent], ?_⟩
    intro g
    have hd := congrArg Complex.ofReal (h g)
    cases ha : antiunitary g <;>
      simp only [Matrix.det_fin_two, Complex.ofReal_sub, Complex.ofReal_mul, ha, Bool.false_eq_true,
        ↓reduceIte, Complex.ofReal_one, Complex.ofReal_neg, IsPlanarSymmetry, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.forall_fin_two] at hd ⊢
    all_goals
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · ring
      · linear_combination hd
      · linear_combination -hd
      · ring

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
    σ.IsPlanarSymmetry R false ↔ σ.IsPlanarIsotropic := by
  unfold IsPlanarSymmetry
  have hn : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast h
  have hs' := Complex.ofReal_ne_zero.mpr hs
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.forall_fin_two,
    Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, Bool.false_eq_true, ite_false]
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

/-- Any proper orthogonal planar action other than the identity or a half-turn
forces isotropy of a tensor invariant under that action on both polar slots.
The action is unitary spatial symmetry, not antiunitary reciprocity. -/
theorem properOrthogonalInvariant_iff_isPlanarIsotropic
    (σ : ConductivityTensor (Fin 2)) (R : Matrix (Fin 2) (Fin 2) ℝ)
    (horth : R * R.transpose = 1) (hdet : R.det = 1) (horder : R ^ 2 ≠ 1) :
    σ.IsPlanarSymmetry R false ↔ σ.IsPlanarIsotropic := by
  have hadj : R.adjugate = R.transpose := by
    simpa [horth, Matrix.adjugate_mul, hdet] using
      (Matrix.mul_assoc R.adjugate R R.transpose).symm
  have hdiag : R 1 1 = R 0 0 := by
    simpa [Matrix.adjugate_fin_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hadj
  have hskew : R 0 1 = -R 1 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hadj
    simpa [Matrix.adjugate_fin_two] using h.symm
  let c := R 0 0
  let s := R 1 0
  have hR : R = !![c, -s; s, c] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [c, s, hdiag, hskew]
  rw [hR] at horth horder ⊢
  have hnorm : c ^ 2 + s ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, pow_two] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) horth
  have hs : s ≠ 0 := by
    intro hz
    apply horder
    have hc : c * c = 1 := by simpa [pow_two, hz] using hnorm
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hz, hc]
  exact σ.planarRotationInvariant_iff_isPlanarIsotropic c s hnorm hs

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
