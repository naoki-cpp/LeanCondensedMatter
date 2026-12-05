import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Set
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Restricting a pairing to an invariant subtype

A `PairingOn α` can be restricted to any partner-invariant predicate on `α`. The canonical
restriction is itself a `PairingOn` on the invariant subtype; an arbitrary equivalence may then
transport that pairing to any target type.

The ordered finite `Pairing n` inherits this construction directly. Diagrammatic users remain
responsible only for the invariant predicate and their domain-specific reindexing equivalence.
-/

namespace Combinatorics

/-- Restrict a pairing to a partner-invariant subtype. -/
noncomputable def PairingOn.restrict {α : Type*} (pairing : PairingOn α)
    (p : α → Prop) (hpartner : ∀ i, p i ↔ p (pairing.partner i)) :
    PairingOn {i : α // p i} where
  partner := pairing.partner.subtypePerm fun i => (hpartner i).symm
  partner_involutive := by
    intro i
    apply Subtype.ext
    simp only [Equiv.Perm.subtypePerm_apply]
    exact pairing.partner_involutive i
  partner_ne := by
    intro i hi
    apply pairing.partner_ne i
    have hv := congrArg Subtype.val hi
    simpa only [Equiv.Perm.subtypePerm_apply] using hv

/-- The restricted pairing has the ambient partner as its underlying value. -/
@[simp]
theorem PairingOn.restrict_partner_val {α : Type*} (pairing : PairingOn α)
    (p : α → Prop) (hpartner : ∀ i, p i ↔ p (pairing.partner i))
    (i : {i : α // p i}) :
    (((pairing.restrict p hpartner).partner i : {i : α // p i}) : α) =
      pairing.partner i :=
  congrArg Subtype.val
    (Equiv.Perm.subtypePerm_apply pairing.partner (fun x => (hpartner x).symm) i)

/-- Restrict a pairing to a partner-invariant subtype and transport the result along an arbitrary
equivalence to the target type. -/
noncomputable def PairingOn.restrictAlongEquiv {α β : Type*} (pairing : PairingOn α)
    (p : α → Prop) (hpartner : ∀ i, p i ↔ p (pairing.partner i))
    (e : {i : α // p i} ≃ β) : PairingOn β :=
  (pairing.restrict p hpartner).transport e.symm

/-- The transported restricted pairing agrees with the restricted partner under the chosen
equivalence. -/
@[simp]
theorem PairingOn.restrictAlongEquiv_partner {α β : Type*} (pairing : PairingOn α)
    (p : α → Prop) (hpartner : ∀ i, p i ↔ p (pairing.partner i))
    (e : {i : α // p i} ≃ β)
    (i : {i : α // p i}) :
    (pairing.restrictAlongEquiv p hpartner e).partner (e i) =
      e ((pairing.restrict p hpartner).partner i) := by
  simp [PairingOn.restrictAlongEquiv]


/-- Transporting a restricted partner back to the ambient subtype recovers the ambient partner
as its underlying value. -/
@[simp]
theorem PairingOn.restrictAlongEquiv_partner_symm_val {α β : Type*} (pairing : PairingOn α)
    (p : α → Prop) (hpartner : ∀ i, p i ↔ p (pairing.partner i))
    (e : {i : α // p i} ≃ β) (i : β) :
    ((e.symm ((pairing.restrictAlongEquiv p hpartner e).partner i) :
        {i : α // p i}) : α) =
      pairing.partner (e.symm i) := by
  simp only [PairingOn.restrictAlongEquiv, PairingOn.transport_partner,
    Equiv.symm_symm, Equiv.symm_apply_apply, PairingOn.restrict_partner_val]



/-- A pairing in local coordinates is the restriction precisely when its partner
intertwines the ambient partner under the coordinate embedding. -/
theorem PairingOn.restrictAlongEquiv_eq
    {α β : Type*} (P : PairingOn α)
    (p : α → Prop) (hp : ∀ i, p i ↔ p (P.partner i))
    (e : {i : α // p i} ≃ β) (Q : PairingOn β)
    (h : ∀ i, P.partner (e.symm i).1 = (e.symm (Q.partner i)).1) :
    P.restrictAlongEquiv p hp e = Q := by
  apply PairingOn.ext
  apply Equiv.ext
  intro i
  apply e.symm.injective
  apply Subtype.ext
  exact (P.restrictAlongEquiv_partner_symm_val p hp e i).trans (h i)

private theorem range_partner_invariant {α γ : Type*} (P : PairingOn γ) (f : α → γ)
    (h : ∀ i, ∃ j, P.partner (f i) = f j) (i : γ) :
    i ∈ Set.range f ↔ P.partner i ∈ Set.range f := by
  have hclosed : ∀ x, x ∈ Set.range f → P.partner x ∈ Set.range f := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨l, hl⟩ := h k
    exact ⟨l, hl.symm⟩
  exact ⟨hclosed i, fun hi => by simpa only [P.partner_partner] using hclosed (P.partner i) hi⟩

/-- Restrict a pairing to the invariant image of an injective map, in the coordinates of
the map's domain. -/
noncomputable def PairingOn.restrictAlongInjection {α β : Type*} (P : PairingOn β)
    (f : α → β) (hf : Function.Injective f)
    (h : ∀ i, ∃ j, P.partner (f i) = f j) : PairingOn α :=
  P.restrictAlongEquiv _ (range_partner_invariant P f h) (Equiv.ofInjective f hf).symm

/-- The induced pairing intertwines the ambient partner map through the injection. -/
theorem PairingOn.restrictAlongInjection_partner {α β : Type*} (P : PairingOn β)
    (f : α → β) (hf : Function.Injective f)
    (h : ∀ i, ∃ j, P.partner (f i) = f j) (i : α) :
    P.partner (f i) = f ((P.restrictAlongInjection f hf h).partner i) :=
  (P.restrictAlongEquiv_partner_symm_val _ (range_partner_invariant P f h)
    (Equiv.ofInjective f hf).symm i).symm

/-- The induced pairing is the unique pairing whose partner map intertwines the injection. -/
theorem PairingOn.restrictAlongInjection_eq {α β : Type*} (P : PairingOn β)
    (f : α → β) (hf : Function.Injective f)
    (h : ∀ i, ∃ j, P.partner (f i) = f j) (Q : PairingOn α)
    (hpartner : ∀ i, P.partner (f i) = f (Q.partner i)) :
    P.restrictAlongInjection f hf h = Q := by
  unfold PairingOn.restrictAlongInjection
  exact P.restrictAlongEquiv_eq _ _ (Equiv.ofInjective f hf).symm Q hpartner

/-- Restricting a perfect pairing to an invariant subtype is
independent of which local coordinate equivalence is chosen: the two
restricted pairings are related by transport along the induced change
of local coordinates. -/
theorem PairingOn.restrictAlongEquiv_change_coordinates
    {α β γ : Type*} (P : PairingOn α)
    (p : α → Prop) (hp : ∀ i, p i ↔ p (P.partner i))
    (e : {i : α // p i} ≃ β)
    (f : {i : α // p i} ≃ γ) :
    (P.restrictAlongEquiv p hp e).transport (e.symm.trans f).symm =
      P.restrictAlongEquiv p hp f := by
  unfold PairingOn.restrictAlongEquiv
  rw [PairingOn.transport_trans]
  congr 1
  apply Equiv.ext
  intro x
  simp

/-- Restrict a perfect pairing on a dependent disjoint union to one
fiber when partners preserve the fiber index. -/
noncomputable def PairingOn.sigmaFiberPairing
    {ι : Type*} {β : ι → Type*}
    (P : PairingOn (Σ i, β i))
    (h : ∀ x, (P.partner x).1 = x.1) (i : ι) :
    PairingOn (β i) :=
  P.restrictAlongEquiv
    (fun x => x.1 = i)
    (fun x => by rw [h x])
    (Equiv.sigmaSubtype i)

/-- The local partner, inserted back into its sigma fiber, equals
the original global partner. -/
theorem PairingOn.sigmaFiberPairing_partner
    {ι : Type*} {β : ι → Type*}
    (P : PairingOn (Σ i, β i))
    (h : ∀ x, (P.partner x).1 = x.1) (i : ι) (x : β i) :
    P.partner ⟨i, x⟩ = ⟨i, (P.sigmaFiberPairing h i).partner x⟩ := by
  have hp := P.restrictAlongEquiv_partner_symm_val
    (fun z : Σ j, β j => z.1 = i)
    (fun z => by rw [h z])
    (Equiv.sigmaSubtype i) x
  exact hp.symm

/-- A pairing which preserves the indices of a dependent sum is precisely
the disjoint union of its restrictions to the individual fibers. -/
theorem PairingOn.sigmaCongrRight_sigmaFiberPairing
    {ι : Type*} {β : ι → Type*}
    (P : PairingOn (Σ i, β i))
    (h : ∀ x, (P.partner x).1 = x.1) :
    PairingOn.sigmaCongrRight (P.sigmaFiberPairing h) = P := by
  apply PairingOn.ext
  apply Equiv.ext
  rintro ⟨i, x⟩
  simpa only [PairingOn.sigmaCongrRight_partner] using
    (P.sigmaFiberPairing_partner h i x).symm

/-- Choose the endpoint of a pair facing a predicate, when one exists.
For a pair crossing its boundary the chosen endpoint is unique. -/
noncomputable def PairingOn.facingLeg {α : Type*} (P : PairingOn α)
    (p : α → Prop) (cut : α) : α := by
  classical
  exact if p cut then cut else P.partner cut

/-- The chosen endpoint belongs to the predicate and its partner does not,
provided exactly one endpoint of the pair belongs to it. -/
theorem PairingOn.facingLeg_mem_and_partner_not_mem {α : Type*} (P : PairingOn α)
    (p : α → Prop) (cut : α)
    (h : (p cut ∧ ¬ p (P.partner cut)) ∨ (p (P.partner cut) ∧ ¬ p cut)) :
    p (P.facingLeg p cut) ∧ ¬ p (P.partner (P.facingLeg p cut)) := by
  classical
  unfold PairingOn.facingLeg
  split_ifs with hc
  · rcases h with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact ⟨hc, hout⟩
    · exact False.elim (hout hc)
  · rcases h with ⟨hin, _⟩ | ⟨hin, hout⟩
    · exact False.elim (hc hin)
    · rw [P.partner_involutive cut]
      exact ⟨hin, hout⟩

/-- A member of a pair crossing a predicate boundary is its facing endpoint. -/
theorem PairingOn.eq_facingLeg_of_mem {α : Type*} (P : PairingOn α)
    (p : α → Prop) (cut leg : α)
    (h : (p cut ∧ ¬ p (P.partner cut)) ∨ (p (P.partner cut) ∧ ¬ p cut))
    (hpair : leg = cut ∨ leg = P.partner cut) (hmem : p leg) :
    leg = P.facingLeg p cut := by
  classical
  rcases hpair with rfl | rfl
  · simp [PairingOn.facingLeg, hmem]
  · have hn : ¬ p cut := by
      rcases h with ⟨_, hout⟩ | ⟨_, hout⟩
      · exact False.elim (hout hmem)
      · exact hout
    simp [PairingOn.facingLeg, hn]

/-- The chosen endpoint lies in the original pair. -/
theorem PairingOn.facingLeg_eq_or_partner {α : Type*} (P : PairingOn α)
    (p : α → Prop) (cut : α) :
    P.facingLeg p cut = cut ∨ P.facingLeg p cut = P.partner cut := by
  classical
  unfold PairingOn.facingLeg
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A leg outside a pair cannot be its facing endpoint. -/
theorem PairingOn.ne_facingLeg_of_ne_pair {α : Type*} (P : PairingOn α)
    (p : α → Prop) (cut leg : α) (h : leg ≠ cut) (hp : P.partner leg ≠ cut) :
    leg ≠ P.facingLeg p cut := by
  intro heq
  rcases P.facingLeg_eq_or_partner p cut with hc | hc
  · exact h (heq.trans hc)
  · exact hp (by rw [heq, hc, P.partner_partner])

/-- Choosing endpoints of distinct pairs gives distinct legs. -/
theorem PairingOn.facingLeg_ne_of_pair_ne {α : Type*} (P : PairingOn α)
    (p : α → Prop) (a b : α) (hne : a ≠ b) (hpne : P.partner a ≠ b) :
    P.facingLeg p a ≠ P.facingLeg p b := by
  apply P.ne_facingLeg_of_ne_pair p b
  · rcases P.facingLeg_eq_or_partner p a with h | h
    · rw [h]
      exact hne
    · rw [h]
      exact hpne
  · rcases P.facingLeg_eq_or_partner p a with h | h
    · rw [h]
      exact hpne
    · rw [h, P.partner_partner]
      exact hne

/-- Split a selected leg domain into its designated boundary-facing endpoints and
its uncut interior. The index type of boundary pairs is arbitrary. -/
noncomputable def PairingOn.boundaryInteriorEquiv {α B : Type*} (P : PairingOn α)
    (p q : α → Prop) (cut : B → α)
    (hq : ∀ leg, q leg ↔ p leg ∧ ∀ b, leg ≠ cut b ∧ P.partner leg ≠ cut b)
    (hends : ∀ b, (p (cut b) ∧ ¬ p (P.partner (cut b))) ∨
      (p (P.partner (cut b)) ∧ ¬ p (cut b)))
    (hinj : Function.Injective (fun b => P.facingLeg p (cut b))) :
    (B ⊕ {i : α // q i}) ≃ {i : α // p i} := by
  classical
  let f : (B ⊕ {i : α // q i}) → {i : α // p i}
    | .inl b => ⟨P.facingLeg p (cut b),
        (P.facingLeg_mem_and_partner_not_mem p (cut b) (hends b)).1⟩
    | .inr i => ⟨i.1, ((hq i.1).1 i.2).1⟩
  have hdis (i : {i : α // q i}) (b : B) :
      i.1 ≠ P.facingLeg p (cut b) :=
    P.ne_facingLeg_of_ne_pair p (cut b) i.1
      (((hq i.1).1 i.2).2 b).1 (((hq i.1).1 i.2).2 b).2
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    have hv := congrArg Subtype.val h
    cases x with
    | inl b =>
      cases y with
      | inl c => exact congrArg Sum.inl (hinj hv)
      | inr i => exact False.elim (hdis i b hv.symm)
    | inr i =>
      cases y with
      | inl b => exact False.elim (hdis i b hv)
      | inr j => exact congrArg Sum.inr (Subtype.ext hv)
  · intro x
    by_cases hb : ∃ b, x.1 = cut b ∨ P.partner x.1 = cut b
    · obtain ⟨b, hb⟩ := hb
      have hpair : x.1 = cut b ∨ x.1 = P.partner (cut b) := by
        rcases hb with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [← h, P.partner_partner])
      exact ⟨Sum.inl b, Subtype.ext
        (P.eq_facingLeg_of_mem p (cut b) x.1 (hends b) hpair x.2).symm⟩
    · refine ⟨Sum.inr ⟨x.1, (hq x.1).2 ⟨x.2, ?_⟩⟩, Subtype.ext rfl⟩
      intro b
      exact ⟨fun h => hb ⟨b, Or.inl h⟩, fun h => hb ⟨b, Or.inr h⟩⟩

/-- A pair contained in a selected domain is distinct from a pair crossing its boundary. -/
theorem PairingOn.ne_pair_of_mem_of_boundary {α : Type*} (P : PairingOn α)
    (p : α → Prop) (cut leg : α)
    (hcut : (p cut ∧ ¬ p (P.partner cut)) ∨ (p (P.partner cut) ∧ ¬ p cut))
    (hleg : p leg) (hpartner : p (P.partner leg)) :
    leg ≠ cut ∧ P.partner leg ≠ cut := by
  have hn : ¬ (p cut ∧ p (P.partner cut)) := by
    rintro ⟨ha, hb⟩
    rcases hcut with ⟨_, hout⟩ | ⟨_, hout⟩
    · exact hout hb
    · exact hout ha
  constructor
  · intro he
    subst leg
    exact hn ⟨hleg, hpartner⟩
  · intro he
    subst cut
    exact hn ⟨hpartner, by simpa only [P.partner_partner] using hleg⟩

end Combinatorics
