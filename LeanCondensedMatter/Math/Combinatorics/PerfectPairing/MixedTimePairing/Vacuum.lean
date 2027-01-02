import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.MixedTimePairing
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.VacuumDecomposition

set_option linter.style.header false

/-!
# Splitting mixed-order pairings along external support

The two increasing embeddings preserve partner order. Each complementary vertex
contributes an even block, so the inter-sector inversion count is even.
-/

namespace Combinatorics

variable {α : Type*} [LinearOrder α]

/-- The vacuum sector has no singleton summand. -/
def orderedVacuumLegEquiv (r k : ℕ) :
    Lex (Σ _ : Fin k, Fin (2 * r)) ≃ Fin 0 ⊕ (Fin k × Fin (2 * r)) :=
  ofLex.trans ((Equiv.sigmaEquivProd _ _).trans (Equiv.emptySum (Fin 0) _).symm)

/-- Vacuum legs in their stable timestamp order. -/
noncomputable def orderedVacuumMixedPositionEquiv {r k : ℕ}
    (σ : Fin k → α) : Lex (Σ _ : Fin k, Fin (2 * r)) ≃ Fin (2 * (r * k)) :=
  (orderedVacuumLegEquiv r k).trans
    (timeOrderedLegEquiv (r := r) (E := 0)
      (Fin.elim0 : Fin 0 → α) σ).symm

variable {r : ℕ}

namespace FiniteIndex

open VertexDiagram.EvenBlocks

variable {E N : ℕ}

/-- Split flattened singleton/block coordinates at a subset of the blocks.
All singleton coordinates remain in the left sector. -/
noncomputable def singletonBlockSplitEquiv
    {S T : Finset (Fin N)} (h : T ⊆ S) :
    Fin (2 * (r * T.card + E)) ⊕ (Σ _ : ↥(S \ T), Fin (2 * r)) ≃ Fin (2 * (r * S.card + E)) :=
  (Equiv.sumCongr (blockLegEquiv (r := r) E T) (Equiv.refl _)).trans
    ((supportLegEquiv (r := r) (E := E) h).trans (blockLegEquiv (r := r) E S).symm)

/-- Inclusion of either singleton or block coordinates in the left side of the split. -/
@[simp]
theorem singletonBlockSplitEquiv_inl
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (x : Fin (2 * E) ⊕ (↥T × Fin (2 * r))) :
    singletonBlockSplitEquiv (r := r) (E := E) h
        (Sum.inl ((singletonBlockEquiv (r := r) E T).symm x)) =
      (singletonBlockEquiv (r := r) E S).symm
        (Sum.map id (Prod.map (fun v : ↥T => (⟨v.1, h v.2⟩ : ↥S)) id) x) := by
  simp only [singletonBlockSplitEquiv, blockLegEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.apply_symm_apply, Equiv.symm_trans_apply]
  rcases x with e | ⟨v, l⟩ <;> rfl

/-- The right sector preserves both the ambient block and its local index. -/
@[simp]
theorem singletonBlockSplitEquiv_inr
    {S T : Finset (Fin N)} (h : T ⊆ S)
    (v : ↥(S \ T)) (l : Fin (2 * r)) :
    singletonBlockSplitEquiv (r := r) (E := E) h (Sum.inr ⟨v, l⟩) =
      blockIndex (r := r) (E := E)
        ⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩ l := by
  rfl

end FiniteIndex

namespace VertexDiagram.EvenBlocks

/-- In ordered coordinates the intrinsic assembly transports both sector pairings. -/
@[simp]
theorem assembleExternalVacuum_pairing {ExternalLabel InternalLabel : Type*}
    {E N : ℕ} {S T : Finset (Fin N)} (h : T ⊆ S)
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E N T)
    (vac : VertexDiagram (fun _ : InternalLabel => Fin (2 * r)) (S \ T)) :
    (assembleExternalVacuum h ext vac).pairing =
      PairingOn.ofSplit (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) h)
        ext.pairing vac.2 := by
  let e := (supportLegEquiv (r := r) (E := E) h).trans (blockLegEquiv (r := r) E S).symm
  exact (PairingOn.ofSplit_reindex e ext.2 vac.2
    (blockLegEquiv (r := r) E T) (Equiv.refl _)).symm

end VertexDiagram.EvenBlocks

/-- Canonical mixed-time leg equivalence for an external support and its ordered even-width
complement. Both sectors use their own mixed-time atomic positions. -/
noncomputable def mixedSupportLegEquiv
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    Fin (2 * (r * T.card + E)) ⊕
      Fin (2 * (r * ((Finset.univ : Finset (Fin n)) \ T).card)) ≃
        Fin (2 * (r * n + E)) :=
  let S := (Finset.univ : Finset (Fin n)) \ T
  let localFixed := (legOrderPerm (r := r) externalTime
    (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
  let order : Fin S.card ≃ ↥S := (S.orderIsoOfFin rfl).toEquiv
  let ordered : Lex (Σ _ : Fin S.card, Fin (2 * r)) ≃ (Σ _ : ↥S, Fin (2 * r)) :=
    ofLex.trans (Equiv.sigmaCongrLeft (β := fun _ : ↥S => Fin (2 * r)) order)
  let rightFixed := (orderedVacuumMixedPositionEquiv (r := r)
    (σ ∘ fun i : Fin S.card => (order i).1)).symm.trans ordered
  (Equiv.sumCongr localFixed rightFixed).trans
    ((FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) (Finset.subset_univ T)).trans
      (ambientLegPositionEquiv (r := r) externalTime σ).symm)

/-- The increasing vertex order of the vacuum complement gives the exact
ambient mixed-time position of every ordered even-width vacuum leg. -/
private theorem splitEquiv_right_orderedMixedPosition
    {E N : ℕ} (T : Finset (Fin N))
    (externalTime : Fin (2 * E) → α) (σ : Fin N → α)
    (p : Lex (Σ _ : Fin ((Finset.univ : Finset (Fin N)) \ T).card, Fin (2 * r))) :
    let S := (Finset.univ : Finset (Fin N)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let e := orderedVacuumMixedPositionEquiv (r := r) (σ ∘ fun i : Fin S.card => (order i).1)
    let splitting := mixedSupportLegEquiv (r := r) T externalTime σ
    splitting (Sum.inr (e p)) =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.inr ((order p.1).1, p.2)) := by
  intro S order e splitting
  apply (ambientLegPositionEquiv (r := r) externalTime σ).injective
  simp only [splitting, mixedSupportLegEquiv, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inr, Equiv.apply_symm_apply]
  change FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) (Finset.subset_univ T)
      (Sum.inr ⟨order (e.symm (e p)).1, (e.symm (e p)).2⟩) = _
  rw [Equiv.symm_apply_apply, FiniteIndex.singletonBlockSplitEquiv_inr,
    ambientLegPositionEquiv_legPosition]
  rfl

/-- Every vacuum event contributes an even number of inter-sector inversions,
regardless of the times or order of the other events. -/
theorem mixedSupportLegEquiv_inversions_mod_two
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let split := mixedSupportLegEquiv (r := r) T externalTime σ
    (∑ i : Fin (2 * (r * T.card + E)), ∑ j : Fin (2 * (r * S.card)),
      if split (Sum.inr j) < split (Sum.inl i) then 1 else 0) % 2 = 0 := by
  classical
  intro S split
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun i _ => ?_
  let e := orderedVacuumMixedPositionEquiv (r := r)
    (σ ∘ fun i : Fin S.card => ((S.orderIsoOfFin rfl) i).1)
  refine Fintype.dvd_sum_equiv_sigma_of_dvd_card
    ((toLex : (Σ _ : Fin S.card, Fin (2 * r)) ≃ Lex (Σ _ : Fin S.card, Fin (2 * r))).trans e)
    _ ?_ (fun _ => by simpa only [Fintype.card_fin] using dvd_mul_right 2 r)
  intro w k l
  let v := ((S.orderIsoOfFin rfl).toEquiv w).1
  let atomic := timeOrderedLegEquiv (r := r) externalTime σ
  let a := atomic (split (Sum.inl i))
  have hpos (q : Fin (2 * r)) :
      split (Sum.inr (e (toLex ⟨w, q⟩))) =
        timeOrderedLegPosition (r := r) externalTime σ
          (Sum.inr (v, q)) :=
    splitEquiv_right_orderedMixedPosition (r := r) T externalTime σ
      (toLex ⟨w, q⟩)
  have ha : timeOrderedLegPosition (r := r) externalTime σ a =
      split (Sum.inl i) := atomic.symm_apply_apply _
  have hne (q : Fin (2 * r)) : a ≠ Sum.inr (v, q) := by
    intro hEq
    have hp := congrArg (timeOrderedLegPosition (r := r) externalTime σ) hEq
    rw [ha, ← hpos q] at hp
    cases split.injective hp
  change (if split (Sum.inr (e (toLex ⟨w, k⟩))) < split (Sum.inl i) then (1 : ℕ) else 0) =
    (if split (Sum.inr (e (toLex ⟨w, l⟩))) < split (Sum.inl i) then 1 else 0)
  rw [hpos k, hpos l, ← ha]
  simp only [timeOrderedLegPosition_interaction_lt_iff (r := r)
    externalTime σ v a hne k l]

/-- The left coordinate of the mixed split is the canonical embedding of the
standalone mixed-time leg. -/
theorem mixedSupportLegEquiv_left
    {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α)
    (p : Fin (2 * (r * T.card + E))) :
    let f : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
    mixedSupportLegEquiv (r := r) T externalTime σ (Sum.inl p) =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map id (Prod.map f id)
          (timeOrderedLegEquiv (r := r)
            externalTime (σ ∘ f) p)) := by
  intro f
  apply (ambientLegPositionEquiv (r := r) externalTime σ).injective
  simp only [mixedSupportLegEquiv, Equiv.trans_apply, Equiv.sumCongr_apply,
    Sum.map_inl, Equiv.apply_symm_apply, ambientLegPositionEquiv_legPosition]
  rw [legOrderPerm_symm_apply T, FiniteIndex.singletonBlockSplitEquiv_inl]
  rcases timeOrderedLegEquiv (r := r) externalTime (σ ∘ f) p with e | ⟨v, l⟩ <;> rfl

/-- The complementary sector embeds by the increasing enumeration of its vertices. -/
theorem mixedSupportLegEquiv_right {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
    ∀ p : Fin (2 * (r * S.card)), mixedSupportLegEquiv (r := r) T externalTime σ (Sum.inr p) =
      timeOrderedLegPosition (r := r) externalTime σ
        (Sum.map (Fin.elim0 : Fin 0 → Fin (2 * E)) (Prod.map f id)
          (timeOrderedLegEquiv (r := r) (E := 0) (Fin.elim0 : Fin 0 → α) (σ ∘ f) p)) := by
  intro S f p
  let e := orderedVacuumMixedPositionEquiv (r := r) (σ ∘ f)
  obtain ⟨q, rfl⟩ := e.surjective p
  refine (splitEquiv_right_orderedMixedPosition (r := r) T externalTime σ q).trans ?_
  simp only [e, orderedVacuumMixedPositionEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Each sector retains its internal order, including at ties. -/
theorem mixedSupportLegEquiv_strictMono {E n : ℕ} (T : Finset (Fin n))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    let split := mixedSupportLegEquiv (r := r) T externalTime σ
    StrictMono (fun p => split (Sum.inl p)) ∧ StrictMono (fun p => split (Sum.inr p)) := by
  intro mixedSplit
  let S := (Finset.univ : Finset (Fin n)) \ T
  let f : Fin S.card → Fin n := fun i => (S.orderIsoOfFin rfl i).1
  let fT : Fin T.card → Fin n := fun i => (T.orderIsoOfFin rfl i).1
  have hleftPosition := mixedSupportLegEquiv_left (r := r) T externalTime σ
  have hrightPosition := mixedSupportLegEquiv_right (r := r) T externalTime σ
  constructor
  · intro a b hab
    change mixedSplit (Sum.inl a) < mixedSplit (Sum.inl b)
    rw [hleftPosition a, hleftPosition b]
    exact timeOrderedLegPosition_map_strictMono (r := r)
      (fExternal := fun e => e) (fInteraction := fT)
      strictMono_id (T.orderIsoOfFin rfl).strictMono externalTime σ hab
  · intro a b hab
    change mixedSplit (Sum.inr a) < mixedSplit (Sum.inr b)
    rw [hrightPosition a, hrightPosition b]
    have hm := timeOrderedLegPosition_map_strictMono (r := r)
      (E₁ := 0) (E₂ := E) (m := S.card) (n := n)
      (fExternal := (Fin.elim0 : Fin 0 → Fin (2 * E))) (fInteraction := f)
      (fun a _ _ => a.elim0) (S.orderIsoOfFin rfl).strictMono externalTime σ
    rw [show externalTime ∘ (Fin.elim0 : Fin 0 → Fin (2 * E)) =
      (Fin.elim0 : Fin 0 → α) from Subsingleton.elim _ _] at hm
    exact hm hab

/-- Reassemble the pairing in the two standalone mixed-time coordinates. -/
theorem assembleExternalVacuum_pairingInMixedOrder
    {ExternalLabel InternalLabel : Type*} {E n : ℕ} (T : Finset (Fin n))
    (ext : VertexDiagram.EvenBlocks r ExternalLabel InternalLabel E n T)
    (vac : Combinatorics.VertexDiagram (fun _ : InternalLabel => Fin (2 * r))
      ((Finset.univ : Finset (Fin n)) \ T))
    (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    let S := (Finset.univ : Finset (Fin n)) \ T
    let order : (Fin S.card ≃ ↥S) := (S.orderIsoOfFin rfl).toEquiv
    let localFixed := (legOrderPerm (r := r) externalTime
        (σ ∘ fun i : Fin T.card => (T.orderIsoOfFin rfl i).1)).symm
    let e := orderedVacuumMixedPositionEquiv (r := r) (σ ∘ fun i : Fin S.card => (order i).1)
    let mixedSplit := mixedSupportLegEquiv (r := r) T externalTime σ
    (VertexDiagram.EvenBlocks.assembleExternalVacuum (Finset.subset_univ T) ext vac).pairingInMixedOrder
        externalTime σ =
      PairingOn.ofSplit mixedSplit (ext.pairing.transport localFixed)
        ((VertexDiagram.orderedDataEquiv order vac).2.transport e.symm) := by
  intro S order localFixed e mixedSplit
  let fixed := ambientLegPositionEquiv (r := r) externalTime σ
  let ordered := VertexDiagram.orderedLegEquiv
    (Leg := fun _ : InternalLabel => Fin (2 * r)) vac.1 order
  let ambient := (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E) (Finset.subset_univ T)).trans fixed.symm
  simp only [VertexDiagram.EvenBlocks.pairingInMixedOrder, VertexDiagram.EvenBlocks.assembleExternalVacuum_pairing]
  change (PairingOn.ofSplit (FiniteIndex.singletonBlockSplitEquiv (r := r) (E := E)
    (Finset.subset_univ T)) ext.pairing vac.2).transport fixed =
      PairingOn.ofSplit ((Equiv.sumCongr localFixed (e.symm.trans ordered)).trans ambient)
        (ext.pairing.transport localFixed) ((vac.2.transport ordered).transport e.symm)
  rw [PairingOn.transport_trans, PairingOn.ofSplit_reindex,
    PairingOn.ofSplit, PairingOn.transport_trans]
  rfl

/-- A mixed-order vacuum split factors the weighted evaluation. The kernels only
need to agree on the embedded endpoints of normalized pairs. -/
theorem evaluation_mixedSupportLegEquiv_eq_mul
    {α : Type*} [LinearOrder α] {r E n : ℕ}
    {M : Type*} [CommMonoid M] (ζ : M) (hζ : ζ ^ 2 = 1)
    (T : Finset (Fin n)) (externalTime : Fin (2 * E) → α) (σ : Fin n → α) :
    let L := Fin (2 * (r * T.card + E))
    let R := Fin (2 * (r * ((Finset.univ : Finset (Fin n)) \ T).card))
    let A := Fin (2 * (r * n + E))
    ∀ (left : PairingOn L) (right : PairingOn R) (kernel : A → A → M)
      (leftKernel : L → L → M) (rightKernel : R → R → M),
    let e := mixedSupportLegEquiv (r := r) T externalTime σ
    let p := PairingOn.ofSplit e left right
    (∀ pr : left.NormalizedPair, kernel (e (.inl pr.1.1)) (e (.inl pr.1.2)) =
      leftKernel pr.1.1 pr.1.2) →
    (∀ pr : right.NormalizedPair, kernel (e (.inr pr.1.1)) (e (.inr pr.1.2)) =
      rightKernel pr.1.1 pr.1.2) →
    p.evaluation (ζ ^ p.crossingCount) kernel =
      left.evaluation (ζ ^ left.crossingCount) leftKernel * right.evaluation (ζ ^ right.crossingCount) rightKernel := by
  intro L R A left right kernel leftKernel rightKernel e p hleft hright
  obtain ⟨hl, hr⟩ := mixedSupportLegEquiv_strictMono (r := r) T externalTime σ
  -- Keep both fibers, including a possible empty vacuum or external sector.
  let δ := fun b : Bool => Fin (if b then 2 * (r * ((Finset.univ : Finset (Fin n)) \ T).card)
    else 2 * (r * T.card + E))
  let split : (Σ b, δ b) ≃ L ⊕ R :=
    binaryBlockTagEquiv (2 * (r * T.card + E)) (2 * (r * ((Finset.univ : Finset (Fin n)) \ T).card))
  let Q : ∀ b, PairingOn (δ b) := fun | false => left | true => right
  let K : ∀ b, δ b → δ b → M := fun | false => leftKernel | true => rightKernel
  have h := PairingOn.evaluation_eq_prod_of_closed_blocks ζ hζ p Q (split.trans e)
    (by
      intro b i
      cases b
      · have hlpos (j : δ false) : (split.trans e) ⟨false, j⟩ = e (.inl j) := rfl
        rw [hlpos, hlpos, show p = PairingOn.ofSplit e left right from rfl,
          PairingOn.ofSplit_partner_inl]
      · have hrpos (j : δ true) : (split.trans e) ⟨true, j⟩ = e (.inr j) := rfl
        rw [hrpos, hrpos, show p = PairingOn.ofSplit e left right from rfl,
          PairingOn.ofSplit_partner_inr])
    (fun | false => hl | true => hr) id Function.injective_id 0 kernel K
    (by
      rw [show (Finset.univ : Finset Bool).offDiag = {(false, true), (true, false)} by decide,
        Finset.sum_insert (by decide), Finset.sum_singleton,
        ite_eq_left (show id (false, true).1 < id (false, true).2 by decide),
        ite_eq_right (show ¬ id (true, false).1 < id (true, false).2 by decide), add_zero]
      exact mixedSupportLegEquiv_inversions_mod_two (r := r) T externalTime σ)
    (fun | false => hleft | true => hright)
  rw [pow_zero, one_mul, show (Finset.univ : Finset Bool) = {false, true} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton] at h
  exact h

end Combinatorics
