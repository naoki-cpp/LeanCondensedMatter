import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Logic.Equiv.Sum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Equiv.Set
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core

set_option linter.style.header false

/-!
# Pairing restriction and binary decomposition

A `PairingOn α` can be restricted to any partner-invariant predicate on `α`. The canonical
restriction is itself a `PairingOn` on the invariant subtype; an arbitrary equivalence may then
transport that pairing to any target type.

The ordered finite `Pairing n` inherits this construction directly. Diagrammatic users remain
responsible only for the invariant predicate and their domain-specific reindexing equivalence.

For a binary splitting, restriction and assembly are inverse constructions. The normalized
pairs of the assembly are equivalent to the sum of the local normalized pairs. Bipartite
pairings instead exchange the two sides and induce a matching permutation. Invariant finite
subsets have even cardinality, as follows from the normalized endpoint equivalence.
-/

namespace Combinatorics

/-- For an involutive partner map, forward closure of a predicate is already invariance. -/
theorem PairingOn.partner_invariant_of_closed {α : Type*} (P : PairingOn α)
    (p : α → Prop) (h : ∀ x, p x → p (P.partner x)) (x : α) :
    p x ↔ p (P.partner x) :=
  ⟨h x, fun hx => by simpa only [P.partner_partner] using h (P.partner x) hx⟩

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


/-- Transporting a restricted partner back to the ambient subtype recovers the ambient partner
as its underlying value. -/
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
  exact P.partner_invariant_of_closed (· ∈ Set.range f) hclosed i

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
  exact (P.restrictAlongEquiv_partner_symm_val
    (fun z : Σ j, β j => z.1 = i)
    (fun z => by rw [h z])
    (Equiv.sigmaSubtype i) x).symm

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

section BinaryDecomposition

/-- A presentation of the ambient positions of a pairing of `Fin (2 * n)` as two parts carrying `a`
and `b` pairs. -/
abbrev PositionSplitting (a b n : ℕ) := Fin (2 * a) ⊕ Fin (2 * b) ≃ Fin (2 * n)

variable {α β γ : Type*}

/-- A pairing is split by a sum equivalence when the left part is closed under the partner map. -/
def PairingOn.IsSplit (e : α ⊕ β ≃ γ) (P : PairingOn γ) : Prop :=
  ∀ i : α, ∃ j : α, P.partner (e (Sum.inl i)) = e (Sum.inl j)

/-- The right part is closed automatically by involutivity and disjointness of the summands. -/
theorem PairingOn.isSplit_inr (e : α ⊕ β ≃ γ) {P : PairingOn γ} (h : P.IsSplit e)
    (i : β) : ∃ j : β, P.partner (e (Sum.inr i)) = e (Sum.inr j) := by
  obtain ⟨z, hz⟩ := e.surjective (P.partner (e (Sum.inr i)))
  rcases z with k | j
  · obtain ⟨l, hl⟩ := h k
    have he : e (Sum.inr i) = e (Sum.inl l) := by
      rw [← hl, hz, P.partner_partner]
    have he' := e.injective he
    cases he'
  · exact ⟨j, hz.symm⟩

section Left

variable (e : α ⊕ β ≃ γ) {P : PairingOn γ} (h : P.IsSplit e)

/-- The pairing induced on the left part by restricting to its invariant range. -/
noncomputable def PairingOn.splitLeft : PairingOn α :=
  P.restrictAlongInjection (fun i => e (Sum.inl i))
    (fun _ _ he => Sum.inl.inj (e.injective he)) h

/-- The induced left pairing is read off the ambient partner map. -/
theorem PairingOn.partner_splitLeft (i : α) :
    P.partner (e (Sum.inl i)) = e (Sum.inl ((P.splitLeft e h).partner i)) :=
  P.restrictAlongInjection_partner _ _ h i

end Left

section Right

variable (e : α ⊕ β ≃ γ) {P : PairingOn γ} (h : P.IsSplit e)

/-- The pairing induced on the right part by restricting to its invariant range. -/
noncomputable def PairingOn.splitRight : PairingOn β :=
  P.restrictAlongInjection (fun i => e (Sum.inr i))
    (fun _ _ he => Sum.inr.inj (e.injective he)) (PairingOn.isSplit_inr e h)

/-- The induced right pairing is read off the ambient partner map. -/
theorem PairingOn.partner_splitRight (i : β) :
    P.partner (e (Sum.inr i)) = e (Sum.inr ((P.splitRight e h).partner i)) :=
  P.restrictAlongInjection_partner _ _ (PairingOn.isSplit_inr e h) i

end Right

section Assemble

/-- **Assemble a pairing from a pairing on each part.** Inverse construction to `splitLeft` and
`splitRight`: no pair joins the two parts, so the two partner maps can simply be run side by side. -/
def PairingOn.ofSplit (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β) :
    PairingOn γ :=
  (P.sumCongr Q).transport e.symm

@[simp]
theorem PairingOn.ofSplit_partner_inl (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (i : α) :
    (PairingOn.ofSplit e P Q).partner (e (Sum.inl i)) = e (Sum.inl (P.partner i)) := by
  simp [PairingOn.ofSplit]

@[simp]
theorem PairingOn.ofSplit_partner_inr (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (i : β) :
    (PairingOn.ofSplit e P Q).partner (e (Sum.inr i)) = e (Sum.inr (Q.partner i)) := by
  simp [PairingOn.ofSplit]

/-- Reindexing the two local pairings and the corresponding sides of the position
splitting leaves the assembled ambient pairing unchanged. Local equivalences need not
preserve either endpoint order. -/
theorem PairingOn.ofSplit_reindex
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    {α' β' : Type*} (left : α' ≃ α) (right : β' ≃ β) :
    PairingOn.ofSplit ((Equiv.sumCongr left right).trans e)
        (P.transport left) (Q.transport right) =
      PairingOn.ofSplit e P Q := by
  apply PairingOn.ext
  apply Equiv.ext
  intro z
  obtain ⟨x, rfl⟩ := ((Equiv.sumCongr left right).trans e).surjective z
  cases x <;> simp [PairingOn.ofSplit]

/-- An assembled pairing is split by the splitting it was assembled along. -/
private theorem PairingOn.isSplit_ofSplit (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β) :
    (PairingOn.ofSplit e P Q).IsSplit e := fun i =>
  ⟨P.partner i, PairingOn.ofSplit_partner_inl e P Q i⟩

end Assemble

section Inverse

/-- **The pairings split by a position splitting are exactly the pairs of part pairings.**

This is the combinatorial content of a binary diagram decomposition: choosing a pairing that
respects the splitting is the same as choosing one on each part independently. A reindexing of a sum
over diagrams as a sum over pairs of pieces goes through this equivalence. -/
noncomputable def PairingOn.splitEquiv (e : α ⊕ β ≃ γ) :
    {P : PairingOn γ // P.IsSplit e} ≃ PairingOn α × PairingOn β where
  toFun P := (P.1.splitLeft e P.2, P.1.splitRight e P.2)
  invFun PQ := ⟨PairingOn.ofSplit e PQ.1 PQ.2, PairingOn.isSplit_ofSplit e PQ.1 PQ.2⟩
  left_inv P := by
    apply Subtype.ext
    refine PairingOn.ext (Equiv.ext fun i => ?_)
    obtain ⟨x, rfl⟩ := e.surjective i
    cases x with
    | inl j => rw [PairingOn.ofSplit_partner_inl, PairingOn.partner_splitLeft e P.2]
    | inr j => rw [PairingOn.ofSplit_partner_inr, PairingOn.partner_splitRight e P.2]
  right_inv PQ := by
    obtain ⟨P, Q⟩ := PQ
    apply Prod.ext
    · exact (PairingOn.ofSplit e P Q).restrictAlongInjection_eq
        (fun i => e (Sum.inl i)) (fun _ _ he => Sum.inl.inj (e.injective he))
        (PairingOn.isSplit_ofSplit e P Q) P (PairingOn.ofSplit_partner_inl e P Q)
    · exact (PairingOn.ofSplit e P Q).restrictAlongInjection_eq
        (fun i => e (Sum.inr i)) (fun _ _ he => Sum.inr.inj (e.injective he))
        (PairingOn.isSplit_inr e (PairingOn.isSplit_ofSplit e P Q)) Q
        (PairingOn.ofSplit_partner_inr e P Q)

end Inverse

section NormalizedPairs

variable [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β] [Fintype γ] [LinearOrder γ]

/-- Endpoint equivalence for the two local pair families of a binary splitting. -/
private noncomputable def PairingOn.splitPairEndpointEquiv
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β) :
    (P.NormalizedPair ⊕ Q.NormalizedPair) × Fin 2 ≃ γ :=
  ((Equiv.sumProdDistrib P.NormalizedPair Q.NormalizedPair (Fin 2)).trans
    (Equiv.sumCongr P.pairEndpointEquiv Q.pairEndpointEquiv)).trans e

omit [Fintype γ] [LinearOrder γ] in
/-- Partner compatibility of the transported endpoints for a binary pairing split. -/
private theorem PairingOn.ofSplit_pairEndpointEquiv_partner
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (pr : P.NormalizedPair ⊕ Q.NormalizedPair) :
    (PairingOn.ofSplit e P Q).partner
        (PairingOn.splitPairEndpointEquiv e P Q (pr, 0)) =
      PairingOn.splitPairEndpointEquiv e P Q (pr, 1) := by
  cases pr with
  | inl p =>
      exact P.partner_map_normalizedPair (PairingOn.ofSplit e P Q)
        (fun i => e (Sum.inl i)) (PairingOn.ofSplit_partner_inl e P Q) p
  | inr p =>
      exact Q.partner_map_normalizedPair (PairingOn.ofSplit e P Q)
        (fun i => e (Sum.inr i)) (PairingOn.ofSplit_partner_inr e P Q) p

/-- Normalized pairs of a pairing assembled from two independent parts are precisely
the normalized pairs of those parts, tagged by their side.

The position splitting is not required to preserve the ambient order: normalization may
reverse an individual transported pair. This equivalence is the reindexing input for
factorizing products of pair contractions over an arbitrary slot shuffle. -/
noncomputable def PairingOn.ofSplitNormalizedPairEquiv
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β) :
    P.NormalizedPair ⊕ Q.NormalizedPair ≃ (PairingOn.ofSplit e P Q).NormalizedPair :=
  (PairingOn.ofSplit e P Q).normalizedPairEquivOfEndpointEquiv
    (PairingOn.splitPairEndpointEquiv e P Q)
    (PairingOn.ofSplit_pairEndpointEquiv_partner e P Q)

/-- A pair from either half of a binary splitting keeps its original endpoint order
whenever the two transported endpoints are already increasing.

Unlike an arbitrary position splitting, this hypothesis rules out an orientation reversal for
the selected pair. In particular, a nonsymmetric fermionic contraction kernel can then be
evaluated on the transported endpoints in their original order. -/
theorem PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt
    (e : α ⊕ β ≃ γ) (P : PairingOn α) (Q : PairingOn β)
    (pr : P.NormalizedPair ⊕ Q.NormalizedPair)
    (horder : match pr with
      | Sum.inl p => e (Sum.inl p.1.1) < e (Sum.inl p.1.2)
      | Sum.inr p => e (Sum.inr p.1.1) < e (Sum.inr p.1.2)) :
    (PairingOn.ofSplitNormalizedPairEquiv e P Q pr).1 =
      match pr with
      | Sum.inl p => (e (Sum.inl p.1.1), e (Sum.inl p.1.2))
      | Sum.inr p => (e (Sum.inr p.1.1), e (Sum.inr p.1.2)) := by
  cases pr <;>
    exact (PairingOn.ofSplit e P Q).normalizedPairEquivOfEndpointEquiv_pair_eq_of_lt
      (PairingOn.splitPairEndpointEquiv e P Q)
      (PairingOn.ofSplit_pairEndpointEquiv_partner e P Q) _ horder

end NormalizedPairs

section Bipartite

variable {m : ℕ}

/-- A *side splitting* of the ambient positions is an identification of `Fin (2 * m)` with two
labelled sides of size `m`. -/
abbrev SideSplitting (m : ℕ) := Fin m ⊕ Fin m ≃ Fin (2 * m)

/-- A pairing is *bipartite* for a side splitting when every left position is matched to a right
position. -/
def Pairing.IsBipartite (e : SideSplitting m) (P : Pairing m) : Prop :=
  ∀ i : Fin m, ∃ j : Fin m, P.partner (e (Sum.inl i)) = e (Sum.inr j)

/-- The permutation matching the two sides of a bipartite pairing. -/
noncomputable def Pairing.sideMatching (e : SideSplitting m) {P : Pairing m}
    (h : P.IsBipartite e) : Equiv.Perm (Fin m) := by
  let f : Fin m → Fin m := fun i => Classical.choose (h i)
  have hf : Function.Injective f := by
    intro i j hij
    have hi : P.partner (e (Sum.inl i)) = e (Sum.inr (f i)) :=
      Classical.choose_spec (h i)
    have hj : P.partner (e (Sum.inl j)) = e (Sum.inr (f j)) :=
      Classical.choose_spec (h j)
    rw [hij, ← hj] at hi
    exact Sum.inl.inj (e.injective (P.partner.injective hi))
  exact Equiv.ofBijective f hf.bijective_of_finite

/-- Applying the extracted side matching gives exactly the right-side position paired to a left-side
position. -/
@[simp]
theorem Pairing.partner_sideMatching (e : SideSplitting m) {P : Pairing m}
    (h : P.IsBipartite e) (i : Fin m) :
    P.partner (e (Sum.inl i)) = e (Sum.inr (P.sideMatching e h i)) :=
  Classical.choose_spec (h i)

end Bipartite

end BinaryDecomposition

section Cardinality

/-- A finite type carrying a perfect pairing has even cardinality. An auxiliary linear
order selects one normalized representative per pair, independently of the original type. -/
theorem PairingOn.even_card {α : Type*} [Fintype α] (P : PairingOn α) :
    Even (Fintype.card α) := by
  letI : LinearOrder α :=
    LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  refine ⟨Fintype.card P.NormalizedPair, ?_⟩
  rw [P.card_eq_two_mul_card_normalizedPair, two_mul]

open Classical in
/-- Cut parity: the number of selected half-edges has the same parity as the
number of pairs crossing the cut. Each crossing pair has exactly one selected
endpoint; the remaining selected half-edges form complete pairs. -/
theorem PairingOn.card_mod_two_eq_card_boundary {α : Type*} [Fintype α]
    (P : PairingOn α) (p : α → Prop) :
    Fintype.card {i // p i} % 2 =
      Fintype.card {i // p i ∧ ¬ p (P.partner i)} % 2 := by
  classical
  have hcard := Fintype.card_congr (Equiv.sumCompl (fun i : {i // p i} => p (P.partner i.1)))
  rw [Fintype.card_sum,
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun i => p (P.partner i))),
    Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter p (fun i => ¬ p (P.partner i)))]
    at hcard
  have hinv (i : α) : (p i ∧ p (P.partner i)) ↔
      (p (P.partner i) ∧ p (P.partner (P.partner i))) := by
    rw [P.partner_partner, and_comm]
  obtain ⟨k, hk⟩ := (P.restrict (fun i => p i ∧ p (P.partner i)) hinv).even_card
  omega

/-- A fixed-point-free involution forces even cardinality. -/
theorem even_card_of_fixedPointFreeInvolution {α : Type*} [Fintype α]
    (p : Equiv.Perm α) (hp : Function.Involutive p) (hne : ∀ x, p x ≠ x) :
    Even (Fintype.card α) :=
  (PairingOn.ofPartner p ⟨hp, hne⟩).even_card

/-- **A set of positions closed under `partner` has even size.** Its elements come in pairs, so it
carries half as many pairs — the hypothesis a two-part splitting of the positions needs. -/
theorem PairingOn.even_card_of_partner_mem {α : Type*} (P : PairingOn α) {A : Finset α}
    (hA : ∀ x ∈ A, P.partner x ∈ A) : Even A.card := by
  classical
  have hcard := (P.restrict (· ∈ A) (P.partner_invariant_of_closed (· ∈ A) hA)).even_card
  rwa [Fintype.card_coe] at hcard

/-- For a pairing on a disjoint union, an even right-hand cardinality forces an even
left-hand cardinality. No closure of either summand under the partner map is required. -/
theorem PairingOn.even_card_left {α β : Type*} [Fintype α] [Fintype β]
    (P : PairingOn (α ⊕ β)) (hβ : Even (Fintype.card β)) : Even (Fintype.card α) := by
  have h := P.even_card
  rw [Fintype.card_sum, Nat.even_add] at h
  exact h.mpr hβ

end Cardinality

end Combinatorics
