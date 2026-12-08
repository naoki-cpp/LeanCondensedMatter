import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.FiniteSumModEq
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Split
import LeanCondensedMatter.Math.Combinatorics.Shuffle.FamilySlotShuffleSign

set_option linter.style.header false

/-!
# Crossing parity and component decompositions

For two normalized pairs with disjoint endpoints, geometric crossing is equivalent to odd parity of
the four cross-pair endpoint comparisons. The result depends only on the order of the endpoints,
not on their representation as finite positions.

A dependent family of normalized pairs splits the global crossing count into oriented component
contributions. The same endpoint-inversion law controls residual inter-component crossing parity,
including its cancellation when the relative order is constant on even-sized position fibers.
-/

namespace Combinatorics

/-- Number of endpoints of `right` that occur before endpoints of `left`. -/
def pairEndpointInversionCount {α : Type*} [LT α] [DecidableLT α]
    (left right : α × α) : ℕ :=
  (if right.1 < left.1 then 1 else 0) +
    (if right.2 < left.1 then 1 else 0) +
    (if right.1 < left.2 then 1 else 0) +
    (if right.2 < left.2 then 1 else 0)

/-- The four endpoint comparisons as a finite double sum. -/
theorem pairEndpointInversionCount_eq_sum {α : Type*} [LT α] [DecidableLT α]
    (left right : α × α) :
    pairEndpointInversionCount left right =
      ∑ i : Fin 2, ∑ j : Fin 2,
        if pairEndpointAt right j < pairEndpointAt left i then 1 else 0 := by
  simp only [pairEndpointInversionCount, Fin.sum_univ_two, pairEndpointAt_zero,
    pairEndpointAt_one]
  ac_rfl

/-- Endpoint inversion counts are unchanged when either pair is independently reversed. -/
theorem pairEndpointInversionCount_eq_of_eq_or_swap {α : Type*} [LT α] [DecidableLT α]
    (left right left' right' : α × α)
    (hl : left = left' ∨ left = left'.swap)
    (hr : right = right' ∨ right = right'.swap) :
    pairEndpointInversionCount left right = pairEndpointInversionCount left' right' := by
  rcases hl with hl | hl <;> rcases hr with hr | hr <;>
    simp only [hl, hr, pairEndpointInversionCount, Prod.swap] <;> ac_rfl

/-- Indicator-valued form of crossing parity. -/
theorem pairEndpointInversionCount_mod_two_eq_crossesIndicator {α : Type*} [LinearOrder α]
    (left right : α × α)
    (hleft : left.1 < left.2) (hright : right.1 < right.2)
    (h11 : left.1 ≠ right.1) (h12 : left.1 ≠ right.2)
    (h21 : left.2 ≠ right.1) (h22 : left.2 ≠ right.2) :
    pairEndpointInversionCount left right % 2 =
      if Crosses left right ∨ Crosses right left then 1 else 0 := by
  rcases left with ⟨a, b⟩
  rcases right with ⟨c, d⟩
  simp only at hleft hright h11 h12 h21 h22 ⊢
  simp only [pairEndpointInversionCount, Crosses]
  rcases lt_or_gt_of_ne h11 with hac | hca
  · have hca' := lt_asymm hac
    have hda' := lt_asymm (lt_trans hac hright)
    rcases lt_or_gt_of_ne h21 with hbc | hcb
    · simp [*, lt_asymm hbc, lt_asymm (lt_trans hbc hright)]
    · rcases lt_or_gt_of_ne h22 with hbd | hdb
      · simp [*, lt_asymm hbd]
      · simp [*, lt_asymm hdb]
  · have hac' := lt_asymm hca
    have hcb := lt_trans hca hleft
    rcases lt_or_gt_of_ne h12 with had | hda
    · have hda' := lt_asymm had
      rcases lt_or_gt_of_ne h22 with hbd | hdb
      · simp [*, lt_asymm hbd]
      · simp [*]
    · simp [*, lt_asymm hda, lt_trans hda hleft]

/-- Distinct normalized pairs have inversion parity equal to their geometric crossing indicator. -/
theorem PairingOn.pairEndpointInversionCount_modEq_crossesIndicator
    {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (p q : pairing.NormalizedPair) (hne : p ≠ q) :
    Nat.ModEq 2 (pairEndpointInversionCount p.1 q.1)
      (if Crosses p.1 q.1 ∨ Crosses q.1 p.1 then 1 else 0) := by
  have h := pairing.pairEndpoint_ne_of_normalizedPair_ne p q hne
  refine (pairEndpointInversionCount_mod_two_eq_crossesIndicator p.1 q.1
    (pairing.pairs_normalized p.2) (pairing.pairs_normalized q.2)
    ?_ ?_ ?_ ?_).trans (by split_ifs <;> decide)
  · simpa only [pairEndpointAt_zero] using h 0 0
  · simpa only [pairEndpointAt_zero, pairEndpointAt_one] using h 0 1
  · simpa only [pairEndpointAt_zero, pairEndpointAt_one] using h 1 0
  · simpa only [pairEndpointAt_one] using h 1 1

/-- Geometric crossings between disjoint families of normalized pairs have the parity of the
inversions between their endpoint positions. Each local pair may be presented in either endpoint
order: the inversion sum counts all four endpoint comparisons independently of that choice. -/
theorem PairingOn.sum_geometricCrossings_mod_two_eq_positionInversions
    {α A B L R : Type*} [Fintype α] [LinearOrder α]
    [Fintype A] [Fintype B] [Fintype L] [Fintype R]
    (pairing : PairingOn α) (left : A → pairing.NormalizedPair)
    (right : B → pairing.NormalizedPair) (hdisjoint : ∀ p q, left p ≠ right q)
    (leftEquiv : A × Fin 2 ≃ L) (rightEquiv : B × Fin 2 ≃ R)
    (leftPos : L → α) (rightPos : R → α)
    (hleft : ∀ p, (left p).1 =
        (leftPos (leftEquiv (p, 0)), leftPos (leftEquiv (p, 1))) ∨
      (left p).1 = (leftPos (leftEquiv (p, 1)), leftPos (leftEquiv (p, 0))))
    (hright : ∀ q, (right q).1 =
        (rightPos (rightEquiv (q, 0)), rightPos (rightEquiv (q, 1))) ∨
      (right q).1 = (rightPos (rightEquiv (q, 1)), rightPos (rightEquiv (q, 0)))) :
    ((∑ p : A, ∑ q : B, if Crosses (left p).1 (right q).1 then 1 else 0) +
      (∑ q : B, ∑ p : A, if Crosses (right q).1 (left p).1 then 1 else 0)) % 2 =
      (∑ p : L, ∑ q : R, if rightPos q < leftPos p then 1 else 0) % 2 := by
  classical
  rw [sum_sum_crosses_oriented_add, ← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp
    ((Equiv.prodProdProdComm A B (Fin 2) (Fin 2)).trans
      (Equiv.prodCongr leftEquiv rightEquiv))
    (fun x : L × R => if rightPos x.2 < leftPos x.1 then (1 : ℕ) else 0)]
  simp only [Fintype.sum_prod_type]
  refine Nat.ModEq.sum (n := 2) fun p _ => ?_
  refine Nat.ModEq.sum (n := 2) fun q _ => ?_
  refine (pairing.pairEndpointInversionCount_modEq_crossesIndicator
    (left p) (right q) (hdisjoint p q)).symm.trans ?_
  change pairEndpointInversionCount (left p).1 (right q).1 % 2 =
    (∑ i : Fin 2, ∑ j : Fin 2,
      if rightPos (rightEquiv (q, j)) < leftPos (leftEquiv (p, i)) then 1 else 0) % 2
  apply congrArg (fun n : ℕ => n % 2)
  rw [pairEndpointInversionCount_eq_of_eq_or_swap _ _
    (leftPos (leftEquiv (p, 0)), leftPos (leftEquiv (p, 1)))
    (rightPos (rightEquiv (q, 0)), rightPos (rightEquiv (q, 1)))
    (hleft p) (hright q)]
  simp only [pairEndpointInversionCount_eq_sum, Fin.sum_univ_two,
    pairEndpointAt_zero, pairEndpointAt_one]

/-- For two families of local normalized pairs presenting an ambient pairing, strictly increasing
position maps identify the local crossing counts, while the residual crossing parity is the
parity of inter-family position inversions. -/
theorem PairingOn.crossingCount_mod_two_eq_local_add_positionInversions
    {α β γ : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    [Fintype γ] [LinearOrder γ]
    (pairing : PairingOn γ) (P : PairingOn α) (Q : PairingOn β)
    (emb : P.NormalizedPair ⊕ Q.NormalizedPair ≃ pairing.NormalizedPair)
    (leftPos : α → γ) (rightPos : β → γ)
    (hleft : StrictMono leftPos) (hright : StrictMono rightPos)
    (hleftPair : ∀ p : P.NormalizedPair,
      (emb (Sum.inl p)).1 = (leftPos p.1.1, leftPos p.1.2))
    (hrightPair : ∀ q : Q.NormalizedPair,
      (emb (Sum.inr q)).1 = (rightPos q.1.1, rightPos q.1.2)) :
    pairing.crossingCount % 2 =
      (P.crossingCount + Q.crossingCount +
        (∑ i : α, ∑ j : β, if rightPos j < leftPos i then 1 else 0)) % 2 := by
  classical
  have hpar :=
    pairing.sum_geometricCrossings_mod_two_eq_positionInversions
      (fun p => emb (Sum.inl p)) (fun q => emb (Sum.inr q))
      (fun p q h => by cases emb.injective h)
      P.pairEndpointEquiv Q.pairEndpointEquiv leftPos rightPos
      (fun p => Or.inl (by
        simpa only [PairingOn.pairEndpointEquiv_apply, pairEndpointAt_zero, pairEndpointAt_one] using
          hleftPair p))
      (fun q => Or.inl (by
        simpa only [PairingOn.pairEndpointEquiv_apply, pairEndpointAt_zero, pairEndpointAt_one] using
          hrightPair q))
  rw [pairing.crossingCount_eq_sum_sum_crosses_of_equiv emb, Fintype.sum_sum_type]
  simp_rw [Fintype.sum_sum_type, Finset.sum_add_distrib]
  rw [P.sum_sum_crosses_map_eq_crossingCount leftPos hleft
      (fun p => (emb (Sum.inl p)).1) (Equiv.refl _) hleftPair,
    Q.sum_sum_crosses_map_eq_crossingCount rightPos hright
      (fun p => (emb (Sum.inr p)).1) (Equiv.refl _) hrightPair]
  omega

section GeometricParity

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]

private noncomputable def crossIndicator (pairing : PairingOn α) (e : ι ≃ pairing.NormalizedPair)
    (k l : ι) : ℕ :=
  if Crosses (e k).1 (e l).1 then 1 else 0

variable [LocallyFiniteOrderTop ι] [LocallyFiniteOrderBot ι]

private theorem crossingCount_eq_sum_Ioi_crossIndicator (pairing : PairingOn α)
    (e : ι ≃ pairing.NormalizedPair) :
    pairing.crossingCount =
      ∑ k : ι, ∑ l ∈ Finset.Ioi k,
        (crossIndicator pairing e k l + crossIndicator pairing e l k) := by
  classical
  have hdiag : ∀ k : ι, crossIndicator pairing e k k = 0 :=
    fun k => ite_eq_right (not_crosses_self _)
  rw [pairing.crossingCount_eq_sum_sum_crosses_of_equiv e]
  calc
    (∑ k : ι, ∑ l : ι, crossIndicator pairing e k l) =
        ∑ k : ι, ∑ l ∈ ({k} : Finset ι)ᶜ, crossIndicator pairing e k l :=
      Finset.sum_congr rfl fun k _ => by
        rw [← Finset.sum_erase_add Finset.univ (crossIndicator pairing e k)
          (Finset.mem_univ k), hdiag k, add_zero, ← Finset.compl_singleton]
    _ = _ :=
      (Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag
        (fun k l => crossIndicator pairing e l k)).symm

/-- The inversion sum over unordered pairs in any ordered presentation has the parity of
the pairing's crossing count, regardless of each pair's endpoint orientation. -/
theorem PairingOn.sum_Ioi_pairEndpointInversionCount_mod_two_eq_crossingCount
    (pairing : PairingOn α) (e : ι ≃ pairing.NormalizedPair) (present : ι → α × α)
    (hpres : ∀ k, present k = (e k).1 ∨ present k = (e k).1.swap) :
    (∑ k : ι, ∑ l ∈ Finset.Ioi k, pairEndpointInversionCount (present k) (present l)) % 2 =
      pairing.crossingCount % 2 := by
  classical
  rw [crossingCount_eq_sum_Ioi_crossIndicator pairing e]
  refine Nat.ModEq.sum (n := 2) fun k _ => ?_
  refine Nat.ModEq.sum (n := 2) fun l hl => ?_
  change pairEndpointInversionCount (present k) (present l) % 2 =
    (crossIndicator pairing e k l + crossIndicator pairing e l k) % 2
  rw [pairEndpointInversionCount_eq_of_eq_or_swap _ _ _ _ (hpres k) (hpres l),
    crossIndicator, crossIndicator, crossesIndicator_add]
  exact pairing.pairEndpointInversionCount_modEq_crossesIndicator (e k) (e l)
    (fun h => (ne_of_lt (Finset.mem_Ioi.1 hl)) (e.injective h))

end GeometricParity

section ComponentCrossing

variable {α ι : Type*} [Fintype α] [LinearOrder α]
  {F : ι → Type*} [∀ B, Fintype (F B)]

/-- Oriented crossing count from the pairs of component `B` to the pairs of component `C`. -/
noncomputable def PairingOn.componentCrossingCount (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) : ℕ :=
  ∑ x : F B × F C, if Crosses (e ⟨B, x.1⟩).1 (e ⟨C, x.2⟩).1 then 1 else 0

/-- Unoriented geometric crossing count between two components, summing both orientations. -/
noncomputable def PairingOn.componentGeometricCrossingCount (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) : ℕ :=
  pairing.componentCrossingCount e B C + pairing.componentCrossingCount e C B

/-- For distinct components, geometric crossing parity is the parity of endpoint-order inversions.

The endpoint equivalences may identify each component's pair endpoints with any finite component
position fiber. Transported endpoints need only agree with the ambient normalized pair up to
exchange; their orientation does not affect the inversion count. -/
theorem PairingOn.componentGeometricCrossingCount_mod_two_eq_endpointInversionCount
    {P : ι → Type*} [∀ B, Fintype (P B)] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (endpointEquiv : ∀ B, F B × Fin 2 ≃ P B)
    (position : ∀ B, P B → α)
    (hposition : ∀ B p, (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 0)), position B (endpointEquiv B (p, 1))) ∨
      (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 1)), position B (endpointEquiv B (p, 0))))
    (B C : ι) (hBC : B ≠ C) :
    pairing.componentGeometricCrossingCount e B C % 2 =
      (∑ p : P B, ∑ q : P C, if position C q < position B p then 1 else 0) % 2 := by
  simp only [PairingOn.componentGeometricCrossingCount, PairingOn.componentCrossingCount,
    Fintype.sum_prod_type]
  exact pairing.sum_geometricCrossings_mod_two_eq_positionInversions
    (fun p => e ⟨B, p⟩) (fun q => e ⟨C, q⟩)
    (fun _ _ h => hBC (congrArg Sigma.fst (e.injective h)))
    (endpointEquiv B) (endpointEquiv C) (position B) (position C)
    (hposition B) (hposition C)

/-- A geometric crossing count between distinct components is even when one component's
positions form even-sized dependent fibers and their order relative to the other component is constant
within each fiber. Empty fibers are allowed. The result is independent of how the local pairing is represented. -/
theorem PairingOn.componentGeometricCrossingCount_mod_two_eq_zero_of_even_fiber
    {P : ι → Type*} [∀ B, Finite (P B)] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (endpointEquiv : ∀ B, F B × Fin 2 ≃ P B)
    (position : ∀ B, P B → α)
    (hposition : ∀ B p, (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 0)), position B (endpointEquiv B (p, 1))) ∨
      (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 1)), position B (endpointEquiv B (p, 0))))
    (B C : ι) (hBC : B ≠ C)
    {β : Type*} {γ : β → Type*} [Finite β] [∀ v, Fintype (γ v)]
    (fiber : P C ≃ Σ v : β, γ v)
    (huniform : ∀ (p : P B) (q r : P C), (fiber q).1 = (fiber r).1 →
      ((position C q < position B p) ↔ (position C r < position B p)))
    (hcard : ∀ v, 2 ∣ Fintype.card (γ v)) :
    pairing.componentGeometricCrossingCount e B C % 2 = 0 := by
  classical
  letI : (D : ι) → Fintype (P D) := fun D => Fintype.ofFinite (P D)
  rw [pairing.componentGeometricCrossingCount_mod_two_eq_endpointInversionCount
    e endpointEquiv position hposition B C hBC]
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun p _ => ?_
  exact Fintype.dvd_sum_equiv_sigma_of_dvd_card fiber
    (fun q => if position C q < position B p then 1 else 0)
    (fun q r h => if_congr (huniform p q r h) rfl rfl) hcard

/-- The crossing count is the double sum of the oriented component crossing counts. -/
theorem PairingOn.crossingCount_eq_sum_componentCrossingCount [Fintype ι] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) :
    pairing.crossingCount = ∑ B : ι, ∑ C : ι, pairing.componentCrossingCount e B C := by
  classical
  rw [pairing.crossingCount_eq_sum_sum_crosses_of_equiv e, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  simp only [PairingOn.componentCrossingCount, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun B _ => Finset.sum_comm


open Classical in
/-- The total oriented crossing count between distinct components. -/
noncomputable def PairingOn.interComponentCrossingCount [Fintype ι] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) : ℕ :=
  ∑ BC ∈ (Finset.univ : Finset ι).offDiag,
    pairing.componentCrossingCount e BC.1 BC.2

/-- Residual inter-component crossing parity equals the sum of position inversions over one
orientation of each distinct component pair. No order-preservation hypothesis is needed on
the position maps; the component endpoint orientations may be reversed. -/
theorem PairingOn.interComponentCrossingCount_mod_two_eq_orderedPositionInversions
    [Fintype ι] {P : ι → Type*} [∀ B, Fintype (P B)] {κ : Type*} [LinearOrder κ]
    (pairing : PairingOn α) (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (endpointEquiv : ∀ B, F B × Fin 2 ≃ P B) (position : ∀ B, P B → α)
    (hposition : ∀ B p, (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 0)), position B (endpointEquiv B (p, 1))) ∨
      (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 1)), position B (endpointEquiv B (p, 0))))
    (blockOrder : ι → κ) (horder : Function.Injective blockOrder) :
    pairing.interComponentCrossingCount e % 2 =
      (∑ BC ∈ (Finset.univ : Finset ι).offDiag,
        if blockOrder BC.1 < blockOrder BC.2 then
          ∑ p : P BC.1, ∑ q : P BC.2, if position BC.2 q < position BC.1 p then 1 else 0
        else 0) % 2 := by
  classical
  apply finset_sum_offDiag_modEq_of_pair_add_modEq_of_order
    2 (Finset.univ : Finset ι) blockOrder (fun _ _ _ _ h => horder h)
    (fun B C => pairing.componentCrossingCount e B C)
    (fun B C => ∑ p : P B, ∑ q : P C, if position C q < position B p then 1 else 0)
  intro B _ C _ hBC
  change (pairing.componentCrossingCount e B C + pairing.componentCrossingCount e C B) % 2 = _
  exact pairing.componentGeometricCrossingCount_mod_two_eq_endpointInversionCount
    e endpointEquiv position hposition B C hBC

/-- The crossing count of a pairing assembled from order-preserving local pairings is
the sum of the local crossing counts and the residual crossings between components.
The component equivalence is indexed directly by the local normalized pairs. -/
theorem PairingOn.crossingCount_eq_sum_localCrossingCount_add_inter [Fintype ι]
    {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (e : (Σ B, (localPairing B).NormalizedPair) ≃ pairing.NormalizedPair)
    (position : ∀ B, δ B → α)
    (hmono : ∀ B, StrictMono (position B))
    (hpair : ∀ B (pr : (localPairing B).NormalizedPair),
      (e ⟨B, pr⟩).1 =
        (position B pr.1.1, position B pr.1.2)) :
    pairing.crossingCount =
      (∑ B : ι, (localPairing B).crossingCount) +
        pairing.interComponentCrossingCount e := by
  calc
    pairing.crossingCount =
        (∑ B : ι, pairing.componentCrossingCount e B B) +
          pairing.interComponentCrossingCount e := by
      classical
      rw [pairing.crossingCount_eq_sum_componentCrossingCount e]
      exact finset_sum_sum_eq_sum_diag_add_sum_offDiag Finset.univ
        (pairing.componentCrossingCount e)
    _ = (∑ B : ι, (localPairing B).crossingCount) +
        pairing.interComponentCrossingCount e := by
      congr 1
      apply Finset.sum_congr rfl
      intro B _
      rw [PairingOn.componentCrossingCount, Fintype.sum_prod_type]
      exact (localPairing B).sum_sum_crosses_map_eq_crossingCount (position B) (hmono B)
        (fun p => (e ⟨B, p⟩).1) (Equiv.refl _) (hpair B)

/-- For an order-preserving component-pair decomposition, even local vertex fibers
with uniform relative order across distinct components imply additive crossing parity.
The local vertex types and the sizes of their leg fibers may vary independently. -/
theorem PairingOn.crossingCount_mod_two_eq_sum_localCrossingCount_of_even_fiber
    [Fintype ι] {δ V : ι → Type*} {L : ∀ B, V B → Type*}
    [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    [∀ B, Finite (V B)] [∀ B v, Fintype (L B v)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (e : (Σ B, (localPairing B).NormalizedPair) ≃ pairing.NormalizedPair)
    (position : ∀ B, δ B → α) (hmono : ∀ B, StrictMono (position B))
    (hpair : ∀ B (pr : (localPairing B).NormalizedPair),
      (e ⟨B, pr⟩).1 = (position B pr.1.1, position B pr.1.2))
    (fiber : ∀ B, δ B ≃ Σ v : V B, L B v)
    (huniform : ∀ B C, B ≠ C → ∀ (p : δ B) (q r : δ C),
      (fiber C q).1 = (fiber C r).1 →
        ((position C q < position B p) ↔ (position C r < position B p)))
    (hcard : ∀ B v, 2 ∣ Fintype.card (L B v)) :
    pairing.crossingCount % 2 = (∑ B, (localPairing B).crossingCount) % 2 := by
  classical
  rw [pairing.crossingCount_eq_sum_localCrossingCount_add_inter
    localPairing e position hmono hpair]
  have hoff : Nat.ModEq 2 (pairing.interComponentCrossingCount e) 0 := by
    unfold PairingOn.interComponentCrossingCount
    simpa using
      (finset_sum_offDiag_modEq_of_pair_add_modEq 2 (Finset.univ : Finset ι)
        (pairing.componentCrossingCount e) (fun _ _ => 0)
        (fun B _ C _ hBC => by
          change Nat.ModEq 2 (pairing.componentGeometricCrossingCount e B C) (0 + 0)
          simpa [Nat.ModEq] using
            pairing.componentGeometricCrossingCount_mod_two_eq_zero_of_even_fiber
              e (fun D => (localPairing D).pairEndpointEquiv) position
              (fun D pr => Or.inl (by simpa using hpair D pr))
              B C hBC (fiber C) (huniform B C hBC) (hcard C)))
  simpa only [Nat.add_zero, Nat.ModEq] using
    (Nat.ModEq.refl (n := 2) (∑ B, (localPairing B).crossingCount)).add hoff

end ComponentCrossing

/-- The relative sign of two order-preserving family shuffles is the fixed
inversion-parity weight times the mixed inter-component crossing weight.
The fixed exponent may be any representative of the fixed inversion parity.
The mixed endpoint enumeration is allowed to reverse either endpoint pair. -/
theorem PairingOn.ambientRelabel_sign_eq_fixed_mul_interComponentCrossings
    {ι : Type*} [Fintype ι] {F : ι → Type*} [∀ B, Fintype (F B)]
    {size : ι → ℕ} {total : ℕ}
    (fixed mixed : FamilySlotShuffleTo size total)
    (blockOrder : ι ≃ Fin (Fintype.card ι)) (fixedExponent : ℕ)
    (hfixed : fixed.orderedBlockInversionCount blockOrder % 2 = fixedExponent % 2)
    (pairing : PairingOn (Fin total))
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (endpointEquiv : ∀ B, F B × Fin 2 ≃ Fin (size B))
    (hposition : ∀ B p, (e ⟨B, p⟩).1 =
        (mixed.slotEquiv ⟨B, endpointEquiv B (p, 0)⟩,
          mixed.slotEquiv ⟨B, endpointEquiv B (p, 1)⟩) ∨
      (e ⟨B, p⟩).1 =
        (mixed.slotEquiv ⟨B, endpointEquiv B (p, 1)⟩,
          mixed.slotEquiv ⟨B, endpointEquiv B (p, 0)⟩)) :
    Equiv.Perm.sign (fixed.ambientRelabel mixed) =
      (-1 : ℤˣ) ^ fixedExponent * (-1 : ℤˣ) ^ pairing.interComponentCrossingCount e := by
  have hmixed : pairing.interComponentCrossingCount e % 2 =
      mixed.orderedBlockInversionCount blockOrder % 2 := by
    refine (pairing.interComponentCrossingCount_mod_two_eq_orderedPositionInversions
      e endpointEquiv (fun B p => mixed.slotEquiv ⟨B, p⟩)
      hposition blockOrder blockOrder.injective).trans ?_
    congr 1
    unfold FamilySlotShuffleTo.orderedBlockInversionCount
    apply Finset.sum_congr rfl
    intro BC hBC
    rw [mixed.blockInversionCount_of_ne (Finset.mem_offDiag.mp hBC).2.2]
  rw [FamilySlotShuffleTo.ambientRelabel_sign_eq_orderedBlockInversionCount_add
    fixed mixed blockOrder, pow_add,
    pow_eq_pow_of_modEq (n := 2) hfixed (show (-1 : ℤˣ) ^ 2 = 1 by decide),
    pow_eq_pow_of_modEq (n := 2) hmixed.symm (show (-1 : ℤˣ) ^ 2 = 1 by decide)]

/-- The crossing-weighted evaluation of two independently paired sectors factorizes into their
local evaluations and the right-before-left ambient position-shuffle weight.
Both local position embeddings must preserve order, so kernel locality can be
stated directly on the embedded endpoints of each normalized local pair.
No symmetry of pair kernels under endpoint exchange is used. -/
theorem PairingOn.evaluation_ofSplit_pow_crossingCount_eq_positionInversions_mul
    {R : Type*} [CommMonoid R] (ζ : R) (hζ : ζ ^ 2 = 1)
    {α β γ : Type*} [Fintype α] [LinearOrder α] [Fintype β] [LinearOrder β]
    [Fintype γ] [LinearOrder γ] (e : α ⊕ β ≃ γ)
    (left : PairingOn α) (right : PairingOn β)
    (value : γ → γ → R)
    (leftValue : α → α → R)
    (rightValue : β → β → R)
    (hleftMono : StrictMono (fun i : α => e (Sum.inl i)))
    (hrightMono : StrictMono (fun j : β => e (Sum.inr j)))
    (hleft : ∀ pr : left.NormalizedPair,
      value (e (Sum.inl pr.1.1)) (e (Sum.inl pr.1.2)) =
      leftValue pr.1.1 pr.1.2)
    (hright : ∀ pr : right.NormalizedPair,
      value (e (Sum.inr pr.1.1)) (e (Sum.inr pr.1.2)) =
      rightValue pr.1.1 pr.1.2) :
    (PairingOn.ofSplit e left right).evaluation
        (ζ ^ (PairingOn.ofSplit e left right).crossingCount) value =
      ζ ^
        (∑ i : α, ∑ j : β,
          if e (Sum.inr j) < e (Sum.inl i) then 1 else 0) *
        (left.evaluation (ζ ^ left.crossingCount) leftValue *
          right.evaluation (ζ ^ right.crossingCount) rightValue) := by
  let emb := PairingOn.ofSplitNormalizedPairEquiv e left right
  have hleftPair (p : left.NormalizedPair) :
      (emb (Sum.inl p)).1 = (e (Sum.inl p.1.1), e (Sum.inl p.1.2)) :=
    PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
      (Sum.inl p) (hleftMono (left.pairs_normalized p.2))
  have hrightPair (q : right.NormalizedPair) :
      (emb (Sum.inr q)).1 = (e (Sum.inr q.1.1), e (Sum.inr q.1.2)) :=
    PairingOn.ofSplitNormalizedPairEquiv_pair_eq_of_lt e left right
      (Sum.inr q) (hrightMono (right.pairs_normalized q.2))
  have hpar := (PairingOn.ofSplit e left right).crossingCount_mod_two_eq_local_add_positionInversions
    left right emb (fun i => e (Sum.inl i)) (fun j => e (Sum.inr j))
    hleftMono hrightMono hleftPair hrightPair
  have hprod := (PairingOn.ofSplit e left right).prod_pairs_eq_prod_of_equiv
    emb value
    (Sum.elim (fun p => leftValue p.1.1 p.1.2) (fun q => rightValue q.1.1 q.1.2))
    (fun pr => by
      cases pr with
      | inl p => rw [hleftPair p]; exact hleft p
      | inr q => rw [hrightPair q]; exact hright q)
  rw [Fintype.prod_sum_type] at hprod
  simp only [PairingOn.evaluation]
  rw [pow_eq_pow_of_modEq (n := 2) hpar hζ, pow_add, pow_add,
    hprod.trans (congrArg₂ (· * ·)
      (left.prod_normalizedPair_eq_prod_pairs leftValue)
      (right.prod_normalizedPair_eq_prod_pairs rightValue))]
  ac_rfl

/-- A residual exchange weight cancels in the component factorization of a crossing-weighted
pairing evaluation. The exponent is determined only modulo two, and the local leg types may
vary across components. No symmetry of the pair kernel is required. -/
theorem PairingOn.pow_mul_evaluation_pow_crossingCount_eq_prod_components
    {R : Type*} [CommMonoid R] (ζ : R) (hζ : ζ ^ 2 = 1)
    {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (e : (Σ B, (localPairing B).NormalizedPair) ≃ pairing.NormalizedPair)
    (inter : ℕ) (pairValue : α → α → R) (localPairValue : ∀ B, δ B → δ B → R)
    (hcrossing : pairing.crossingCount % 2 =
      ((∑ B, (localPairing B).crossingCount) + inter) % 2)
    (hvalue : ∀ B pr,
      pairValue (e ⟨B, pr⟩).1.1 (e ⟨B, pr⟩).1.2 =
        localPairValue B pr.1.1 pr.1.2) :
    ζ ^ inter * pairing.evaluation (ζ ^ pairing.crossingCount) pairValue =
      ∏ B, (localPairing B).evaluation
        (ζ ^ (localPairing B).crossingCount) (localPairValue B) := by
  classical
  have h := pairing.evaluation_eq_mul_prod_components localPairing e
    (ζ ^ pairing.crossingCount) (ζ ^ inter)
    (fun B => ζ ^ (localPairing B).crossingCount) pairValue localPairValue
    (by
      rw [pow_eq_pow_of_modEq (n := 2) hcrossing hζ, pow_add, ← Finset.prod_pow_eq_pow_sum]
      ac_rfl) hvalue
  rw [h, ← mul_assoc, ← mul_pow, ← pow_two, hζ, one_pow, one_mul]

end Combinatorics
