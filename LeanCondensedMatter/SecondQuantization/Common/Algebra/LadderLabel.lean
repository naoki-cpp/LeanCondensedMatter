import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring
import LeanCondensedMatter.SecondQuantization.Common.Algebra.Statistics

set_option linter.style.header false

/-!
# Creation and annihilation labels

Statistics-independent creation and annihilation labels, finite enumeration, signed energy shifts,
and realization by supplied ladder operators. The same labels describe external and interaction legs.
Number-conserving vertex labels encode ordered creation and annihilation families of arbitrary size.
-/

namespace SecondQuantization
namespace Common

variable {Mode : Type*}

/-- A labelled ladder operator, carrying either an annihilation or creation mode. -/
inductive LadderLabel (Mode : Type*) where
  | annihilation (mode : Mode)
  | creation (mode : Mode)
  deriving DecidableEq, Fintype

namespace LadderLabel

/-- The signed energy shift of a ladder operator under the free Hamiltonian. -/
@[simp]
def energyShift (ε : Mode → ℝ) : LadderLabel Mode → ℝ
  | .creation i => ε i
  | .annihilation i => -ε i

/-- The mixed ζ-brackets have coefficients δᵢⱼ for `[aᵢ, aⱼ†]ζ` and −ζδᵢⱼ for `[aᵢ†, aⱼ]ζ`. -/
noncomputable def exchangeValue [DecidableEq Mode] (s : Statistics) :
    LadderLabel Mode → LadderLabel Mode → ℂ
  | .annihilation i, .creation j => if i = j then 1 else 0
  | .creation i, .annihilation j => if i = j then -(s.zetaInt : ℂ) else 0
  | .annihilation _, .annihilation _ => 0
  | .creation _, .creation _ => 0

/-- Realize a ladder label in any supplied representation. The selection does not assume
an operator topology, commutation law, or domain. -/
@[simp]
def ladderOperator {A : Type*} (leg : LadderLabel Mode) (create annihilate : Mode → A) : A :=
  match leg with
  | .creation i => create i
  | .annihilation i => annihilate i

/-- The total energy shift of a finite family of ladder operators, independent of its ordering. -/
def totalEnergyShift {n : ℕ} (ε : Mode → ℝ) (fields : Fin n → LadderLabel Mode) : ℝ :=
  ∑ i, (fields i).energyShift ε

end LadderLabel

/-- Labels of a number-conserving k-body vertex: k creation and k annihilation modes. -/
structure NumberConservingVertexLabel (Mode : Type*) (k : ℕ) where
  /-- Creation modes, in left-to-right operator order. -/
  creationModes : Fin k → Mode
  /-- Annihilation modes, in right-to-left operator order. -/
  annihilationModes : Fin k → Mode
  deriving DecidableEq, Fintype

/-- The normal-ordered operators of a number-conserving vertex, with annihilation modes
in reverse order so that the first annihilation acts first. -/
def NumberConservingVertexLabel.localLeg {k : ℕ} (q : NumberConservingVertexLabel Mode k) :
    Fin (2 * k) → LadderLabel Mode :=
  fun l => Fin.addCases (fun i => .creation (q.creationModes i))
    (fun i => .annihilation (q.annihilationModes i.rev)) (Fin.cast (two_mul k) l)

/-- Subtracting a uniform chemical potential from the dispersion does not change
the energy shift of a vertex with equally many creation and annihilation operators. -/
theorem NumberConservingVertexLabel.totalEnergyShift_sub_chemicalPotential {k : ℕ}
    (q : NumberConservingVertexLabel Mode k) (ε : Mode → ℝ) (μ : ℝ) :
    LadderLabel.totalEnergyShift (fun i => ε i - μ) q.localLeg =
      LadderLabel.totalEnergyShift ε q.localLeg := by
  let legs : Fin (k + k) → LadderLabel Mode :=
    Fin.addCases (fun i => .creation (q.creationModes i))
      (fun i => .annihilation (q.annihilationModes i.rev))
  have hshift (η : Mode → ℝ) :
      LadderLabel.totalEnergyShift η q.localLeg = LadderLabel.totalEnergyShift η legs :=
    Equiv.sum_comp (finCongr (two_mul k)) (fun i => (legs i).energyShift η)
  rw [hshift, hshift]
  simp only [LadderLabel.totalEnergyShift, Fin.sum_univ_add, legs,
    Fin.addCases_left, Fin.addCases_right, LadderLabel.energyShift]
  simp only [neg_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Fin.sum_const, nsmul_eq_mul]
  ring

/-- Multiply a word of ladder operators in the given order in any monoid. -/
def ladderProduct {A : Type*} [Monoid A] (create annihilate : Mode → A)
    (fields : List (LadderLabel Mode)) : A :=
  (fields.map (fun l => l.ladderOperator create annihilate)).prod

/-- Interaction on a finite set of labels with label-dependent local widths. -/
def ladderInteractionOn {Label A : Type*} [Monoid A] [AddCommMonoid A] [SMul ℂ A]
    {width : Label → ℕ} (support : Finset Label)
    (create annihilate : Mode → A)
    (legs : ∀ q : Label, Fin (width q) → LadderLabel Mode) (g : Label → ℂ) : A :=
  ∑ q ∈ support, g q • ladderProduct create annihilate (List.ofFn (legs q))

/-- The canonical external labels for `T c_i(τ) c_j†(τ')`: external slot `0` is annihilation
mode `i`, and external slot `1` is creation mode `j`. -/
def twoPointExternalLabels (i j : Mode) : Fin 2 → LadderLabel Mode :=
  fun e => if e = 0 then .annihilation i else .creation j

@[simp]
theorem twoPointExternalLabels_zero (i j : Mode) :
    twoPointExternalLabels i j 0 = LadderLabel.annihilation i := by
  simp [twoPointExternalLabels]

@[simp]
theorem twoPointExternalLabels_one (i j : Mode) :
    twoPointExternalLabels i j 1 = LadderLabel.creation j := by
  simp [twoPointExternalLabels]

end Common
end SecondQuantization
