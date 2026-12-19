import LeanCondensedMatter.QuantumMechanics.AngularMomentum.SpinHalf
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic.Ring
import Mathlib.Logic.Equiv.Fintype

set_option linter.style.header false

/-!
# Finite collections of localized spin-1/2 degrees of freedom

States are complex amplitudes on all spin configurations. The labels `0` and `1`
denote up and down along the chosen Cartesian z axis. Site exchange is a unitary
involution. The one-spin-deviation embedding is isometric, including arbitrary
complex superpositions. No free-boson approximation enters this representation.
-/

namespace QuantumTheory.SpinHalf

open scoped BigOperators InnerProductSpace

noncomputable section

variable {Site : Type*} [Fintype Site] [DecidableEq Site]

/-- The action of a two-level matrix at a single site. -/
def atSite (A : InternalSpace.PauliMatrix) (i : Site) : EuclideanSpace ℂ (Site → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Site → Fin 2) where
  toFun ψ := WithLp.toLp 2 fun c => ∑ s : Fin 2, A (c i) s * ψ (Function.update c i s)
  map_add' ψ φ := by ext c; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a ψ := by ext c; simp; ring

/-- Exchange the spin labels at two sites. -/
def exchangeConfiguration (i j : Site) : Equiv.Perm (Site → Fin 2) :=
  (Equiv.swap i j).arrowCongr (Equiv.refl _)

/-- Unitary exchange of two localized spins. -/
def exchange (i j : Site) : EuclideanSpace ℂ (Site → Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Site → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (exchangeConfiguration i j)

theorem exchange_apply (i j : Site) (ψ : EuclideanSpace ℂ (Site → Fin 2)) (c : Site → Fin 2) :
    exchange i j ψ c = ψ (c ∘ Equiv.swap i j) := rfl

theorem exchange_involutive (i j : Site) : Function.Involutive (exchange i j) :=
  fun ψ => by
    ext c
    exact congrArg ψ (funext fun k => congrArg c (Equiv.swap_apply_self i j k))

theorem exchange_isSymmetric (i j : Site) : (exchange i j).toLinearMap.IsSymmetric := by
  intro ψ φ
  change inner ℂ (exchange i j ψ) φ = inner ℂ ψ (exchange i j φ)
  simpa only [exchange_involutive i j φ] using
    (exchange i j).inner_map_map ψ (exchange i j φ)

theorem id_sub_exchange_isPositive (i j : Site) :
    (LinearMap.id - (exchange i j).toLinearMap).IsPositive := by
  refine ⟨LinearMap.IsSymmetric.id.sub (exchange_isSymmetric i j), fun ψ => ?_⟩
  change 0 ≤ RCLike.re (inner ℂ (ψ - exchange i j ψ) ψ)
  rw [inner_sub_left, map_sub, sub_nonneg, inner_self_eq_norm_sq]
  simpa only [(exchange i j).norm_map, sq] using re_inner_le_norm (𝕜 := ℂ) (exchange i j ψ) ψ

/-- Dimensionful Cartesian spin product at two sites. -/
def spinDot (hbar : ℝ) (i j : Site) : EuclideanSpace ℂ (Site → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Site → Fin 2) :=
  ((hbar / 2 : ℝ) : ℂ) ^ 2 •
    ((atSite InternalSpace.pauliX i).comp (atSite InternalSpace.pauliX j) +
     (atSite InternalSpace.pauliY i).comp (atSite InternalSpace.pauliY j) +
     (atSite InternalSpace.pauliZ i).comp (atSite InternalSpace.pauliZ j))

/-- Spin-1/2 exchange identity, with the same Pauli convention as `spinMatrix`.
Stancil-Prabhakar, Section 2.4, equations (2.63)-(2.70). -/
theorem spinDot_eq_exchange (hbar : ℝ) (i j : Site) (hij : i ≠ j) :
    spinDot hbar i j = ((hbar : ℂ) ^ 2 / 4) •
      (2 • (exchange i j).toLinearMap - LinearMap.id) := by
  ext ψ c
  have hswap := Equiv.comp_swap_eq_update i j c
  have hui := Function.update_eq_self i c
  have huj := Function.update_eq_self j c
  have spin_cases : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
  rcases spin_cases (c i) with hci | hci <;> rcases spin_cases (c j) with hcj | hcj
  all_goals
    simp only [hci, hcj] at hui huj hswap
    simp [spinDot, atSite, exchange_apply, InternalSpace.pauliX, InternalSpace.pauliY,
      InternalSpace.pauliZ, Fin.sum_univ_two, hij.symm, hci, hcj,
      hswap, Function.update_comm hij, hui, huj]
    ring_nf
    simp only [Complex.I_sq]
    ring

/-- Completely symmetric spin states: invariant under every permutation of the sites.
This allows superpositions across different total z-spin sectors. -/
def symmetricSubspace (Site : Type*) :
    Submodule ℂ (EuclideanSpace ℂ (Site → Fin 2)) where
  carrier := {ψ | ∀ (σ : Equiv.Perm Site) c, ψ (c ∘ σ) = ψ c}
  zero_mem' _ _ := rfl
  add_mem' hx hy σ c := congrArg₂ (· + ·) (hx σ c) (hy σ c)
  smul_mem' a _ hx σ c := congrArg (a • ·) (hx σ c)

omit [DecidableEq Site] in
/-- The symmetric sector has one free amplitude per down-spin count.
Compare Pratt, arXiv:quant-ph/0411125, Eq. (3), with up and down interchanged. -/
theorem finrank_symmetricSubspace :
    Module.finrank ℂ (symmetricSubspace Site) = Fintype.card Site + 1 := by
  classical
  let count : (Site → Fin 2) → Fin (Fintype.card Site + 1) := fun c =>
    ⟨Fintype.card {i // c i = 1}, Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩
  have hsurj : Function.Surjective count := by
    intro n
    obtain ⟨s, _, hs⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ (α := Site)) (n := n.val) (by simpa using Nat.le_of_lt_succ n.isLt)
    refine ⟨fun i => if i ∈ s then 1 else 0, Fin.ext ?_⟩
    exact (Fintype.card_of_subtype s (by intro i; simp)).trans hs
  let A : (Fin (Fintype.card Site + 1) → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Site → Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (v ∘ count)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective A := by
    intro v w h
    funext n
    obtain ⟨c, rfl⟩ := hsurj n
    exact congrArg (fun ψ : EuclideanSpace ℂ (Site → Fin 2) => ψ c) h
  have hr : LinearMap.range A = symmetricSubspace Site := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩ σ c
      exact congrArg v (Fin.ext (Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)))
    · intro ψ hψ
      obtain ⟨r, hr⟩ := hsurj.hasRightInverse
      refine ⟨fun n => ψ (r n), ?_⟩
      ext c
      let d := r (count c)
      let e : {i // d i = 1} ≃ {i // c i = 1} :=
        Fintype.equivOfCardEq (congrArg Fin.val (hr (count c)))
      have hd : d = c ∘ e.extendSubtype := by
        funext i
        by_cases hi : d i = 1
        · exact hi.trans (e.extendSubtype_mem i hi).symm
        · have hc := e.extendSubtype_not_mem i hi
          exact (show d i = 0 by omega).trans (show c (e.extendSubtype i) = 0 by omega).symm
      change ψ d = ψ c
      rw [hd]
      exact hψ _ _
  rw [← hr, LinearMap.finrank_range_of_inj hinj, Module.finrank_pi, Fintype.card_fin]

/-- A normalized fully polarized state. -/
def polarized : EuclideanSpace ℂ (Site → Fin 2) := EuclideanSpace.single (fun _ => 0) 1

theorem norm_polarized : ‖polarized (Site := Site)‖ = 1 := by simp [polarized]

theorem exchange_polarized (i j : Site) : exchange i j polarized = polarized :=
  EuclideanSpace.piLpCongrLeft_single (exchangeConfiguration i j) (fun _ => 0) (1 : ℂ)

/-- The configuration with just site `i` reversed from the polarized reference. -/
def oneDown (i : Site) : Site → Fin 2 := Pi.single i 1

omit [Fintype Site] in
theorem oneDown_injective : Function.Injective (oneDown (Site := Site)) := by
  intro i j h
  by_contra hij
  have := congrFun h i
  simp [oneDown, hij] at this

/-- A localized one-spin-deviation basis state. -/
def oneMagnonKet (i : Site) : EuclideanSpace ℂ (Site → Fin 2) := EuclideanSpace.single (oneDown i) 1

theorem exchange_oneMagnonKet (i j k : Site) :
    exchange i j (oneMagnonKet k) = oneMagnonKet (Equiv.swap i j k) := by
  unfold exchange oneMagnonKet
  rw [EuclideanSpace.piLpCongrLeft_single]
  congr 1
  ext l
  simp [exchangeConfiguration, oneDown, Pi.single_apply, Equiv.swap_apply_eq_iff]

/-- The one-flip action of an exchange bond, including coincident sites. -/
theorem id_sub_exchange_apply_oneMagnonKet (i j k : Site) :
    (LinearMap.id - (exchange i j).toLinearMap) (oneMagnonKet k) =
      (if i = k then oneMagnonKet k - oneMagnonKet j else 0) +
      (if j = k then oneMagnonKet k - oneMagnonKet i else 0) := by
  change oneMagnonKet k - exchange i j (oneMagnonKet k) = _
  rw [exchange_oneMagnonKet, Equiv.swap_apply_def]
  by_cases hi : i = k <;> by_cases hj : j = k <;> simp_all [eq_comm]

/-- The isometric embedding of one-spin-deviation amplitudes into the full spin space. -/
def oneMagnonEmbedding : EuclideanSpace ℂ Site →ₗᵢ[ℂ] EuclideanSpace ℂ (Site → Fin 2) :=
  let b := EuclideanSpace.basisFun Site ℂ
  (b.toBasis.constr ℂ oneMagnonKet).isometryOfOrthonormal (v := b.toBasis)
    (by rw [OrthonormalBasis.coe_toBasis]; exact b.orthonormal) (by
      simpa only [Function.comp_def, Module.Basis.constr_basis, oneMagnonKet] using
        EuclideanSpace.orthonormal_single.comp oneDown oneDown_injective)

theorem oneMagnonEmbedding_apply (ψ : EuclideanSpace ℂ Site) :
    oneMagnonEmbedding ψ = ∑ i, ψ i • oneMagnonKet i := by
  simp [oneMagnonEmbedding, Module.Basis.constr_apply_fintype]

end
end QuantumTheory.SpinHalf
