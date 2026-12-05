import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.PairEndpoints
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

set_option linter.style.header false

/-!
# Crossing parity from endpoint inversions

For two normalized pairs with disjoint endpoints, geometric crossing is equivalent to odd parity of
the four cross-pair endpoint comparisons. The result depends only on the order of the endpoints,
not on their representation as finite positions.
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
    (∑ x : A × B, if Crosses (left x.1).1 (right x.2).1 ∨
        Crosses (right x.2).1 (left x.1).1 then 1 else 0) % 2 =
      (∑ p : L, ∑ q : R, if rightPos q < leftPos p then 1 else 0) % 2 := by
  classical
  rw [← Fintype.sum_prod_type']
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
  simp only [Fin.sum_univ_two, pairEndpointInversionCount]
  ac_rfl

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
  rw [← sum_sum_crosses_oriented_add
    (fun p : P.NormalizedPair => (emb (Sum.inl p)).1)
    (fun q : Q.NormalizedPair => (emb (Sum.inr q)).1)] at hpar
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

end Combinatorics
