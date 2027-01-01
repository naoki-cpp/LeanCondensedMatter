import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Core
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Crossing
import LeanCondensedMatter.Math.Combinatorics.FiniteSumModEq
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.GroupTheory.OrderOfElement
import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.Restriction

set_option linter.style.header false

/-!
# Crossing parity and component decompositions

For two normalized pairs with disjoint endpoints, geometric crossing is equivalent to odd parity of
the four cross-pair endpoint comparisons. The result depends only on the order of the endpoints,
not on their representation as finite positions. This is the local form of the usual
Pfaffian matching sign (Eisenkölbl, Ishikawa and Zeng, arXiv:1311.6691, Theorem 1 at λ = 1).

A dependent family of normalized pairs splits the global crossing count into oriented component
contributions. The same endpoint-inversion law controls residual inter-component crossing parity,
including its cancellation when the relative order is constant on even-sized position fibers.
-/

namespace Combinatorics

/-- Number of endpoints of `right` that occur before endpoints of `left`. -/
def pairEndpointInversionCount {α : Type*} [LT α] [DecidableLT α]
    (left right : α × α) : ℕ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    if pairEndpointAt right j < pairEndpointAt left i then 1 else 0

/-- Endpoint inversion counts are unchanged when either pair is independently reversed. -/
theorem pairEndpointInversionCount_eq_of_eq_or_swap {α : Type*} [LT α] [DecidableLT α]
    (left right left' right' : α × α)
    (hl : left = left' ∨ left = left'.swap)
    (hr : right = right' ∨ right = right'.swap) :
    pairEndpointInversionCount left right = pairEndpointInversionCount left' right' := by
  rcases hl with hl | hl <;> rcases hr with hr | hr <;>
    simp only [hl, hr, pairEndpointInversionCount, Prod.swap, Fin.sum_univ_two,
      pairEndpointAt_zero, pairEndpointAt_one] <;> ac_rfl

/-- Indicator-valued form of crossing parity. -/
theorem pairEndpointInversionCount_mod_two_eq_crossesIndicator {α : Type*} [LinearOrder α]
    (left right : α × α)
    (hleft : left.1 < left.2) (hright : right.1 < right.2)
    (hne : ∀ i j, pairEndpointAt left i ≠ pairEndpointAt right j) :
    pairEndpointInversionCount left right % 2 =
      if Crosses left right then 1 else 0 := by
  have h11 : left.1 ≠ right.1 := hne 0 0
  have h12 : left.1 ≠ right.2 := hne 0 1
  have h21 : left.2 ≠ right.1 := hne 1 0
  have h22 : left.2 ≠ right.2 := hne 1 1
  simp only [pairEndpointInversionCount, Fin.sum_univ_two, pairEndpointAt_zero,
    pairEndpointAt_one, Crosses, OrientedCrosses]
  -- The four endpoint comparisons distinguish the six possible interleavings.
  grind only

/-- Distinct normalized pairs have inversion parity equal to their geometric crossing indicator. -/
theorem PairingOn.pairEndpointInversionCount_modEq_crossesIndicator
    {α : Type*} [Fintype α] [LinearOrder α] (pairing : PairingOn α)
    (p q : pairing.NormalizedPair) (hne : p ≠ q) :
    Nat.ModEq 2 (pairEndpointInversionCount p.1 q.1)
      (if Crosses p.1 q.1 then 1 else 0) := by
  have h := pairing.pairEndpoint_ne_of_normalizedPair_ne p q hne
  exact (pairEndpointInversionCount_mod_two_eq_crossesIndicator p.1 q.1
    (pairing.pairs_normalized p.2) (pairing.pairs_normalized q.2)
    h).trans (by split_ifs <;> decide)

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
    ((∑ p : A, ∑ q : B, if OrientedCrosses (left p).1 (right q).1 then 1 else 0) +
      (∑ q : B, ∑ p : A, if OrientedCrosses (right q).1 (left p).1 then 1 else 0)) % 2 =
      (∑ p : L, ∑ q : R, if rightPos q < leftPos p then 1 else 0) % 2 := by
  classical
  rw [sum_sum_orientedCrosses_add, ← Fintype.sum_prod_type']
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
  simp only [pairEndpointInversionCount, Fin.sum_univ_two,
    pairEndpointAt_zero, pairEndpointAt_one]

section GeometricParity

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [LinearOrder ι]

variable [LocallyFiniteOrderTop ι] [LocallyFiniteOrderBot ι]

/-- The inversion sum over unordered pairs in any ordered presentation has the parity of
the pairing's crossing count, regardless of each pair's endpoint orientation. -/
theorem PairingOn.sum_Ioi_pairEndpointInversionCount_mod_two_eq_crossingCount
    (pairing : PairingOn α) (e : ι ≃ pairing.NormalizedPair) (present : ι → α × α)
    (hpres : ∀ k, present k = (e k).1 ∨ present k = (e k).1.swap) :
    (∑ k : ι, ∑ l ∈ Finset.Ioi k, pairEndpointInversionCount (present k) (present l)) % 2 =
      pairing.crossingCount % 2 := by
  classical
  let f (k l : ι) : ℕ := if OrientedCrosses (e k).1 (e l).1 then 1 else 0
  rw [pairing.crossingCount_eq_sum_sum_orientedCrosses_of_equiv e]
  trans (∑ k : ι, ∑ l ∈ Finset.Ioi k, (f k l + f l k)) % 2
  · refine Nat.ModEq.sum (n := 2) fun k _ => Nat.ModEq.sum fun l hl => ?_
    dsimp only [f]
    rw [orientedCrossesIndicator_add, pairEndpointInversionCount_eq_of_eq_or_swap _ _ _ _
      (hpres k) (hpres l)]
    exact pairing.pairEndpointInversionCount_modEq_crossesIndicator (e k) (e l)
      (e.injective.ne (ne_of_lt (Finset.mem_Ioi.1 hl)))
  · rw [Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (fun k l => f l k)]
    apply congrArg (fun n : ℕ => n % 2)
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_subset (Finset.subset_univ _) fun l _ hl => by
      simp only [Finset.mem_compl, Finset.mem_singleton, not_not] at hl
      simp [f, hl, not_orientedCrosses_self]

end GeometricParity

section ComponentCrossing

variable {α ι : Type*} [Fintype α] [LinearOrder α]
  {F : ι → Type*} [∀ B, Fintype (F B)]

/-- Oriented crossing count from the pairs of component `B` to the pairs of component `C`. -/
noncomputable def PairingOn.orientedComponentCrossingCount (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) : ℕ :=
  ∑ x : F B × F C, if OrientedCrosses (e ⟨B, x.1⟩).1 (e ⟨C, x.2⟩).1 then 1 else 0

/-- For distinct components, geometric crossing parity is the parity of endpoint-order inversions.

The endpoint equivalences may identify each component's pair endpoints with any finite component
position fiber. Transported endpoints need only agree with the ambient normalized pair up to
exchange; their orientation does not affect the inversion count. -/
theorem PairingOn.symmetrizedComponentCrossingCount_mod_two_eq_endpointInversionCount
    {P : ι → Type*} [∀ B, Fintype (P B)] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (endpointEquiv : ∀ B, F B × Fin 2 ≃ P B)
    (position : ∀ B, P B → α)
    (hposition : ∀ B p, (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 0)), position B (endpointEquiv B (p, 1))) ∨
      (e ⟨B, p⟩).1 =
        (position B (endpointEquiv B (p, 1)), position B (endpointEquiv B (p, 0))))
    (B C : ι) (hBC : B ≠ C) :
    (pairing.orientedComponentCrossingCount e B C + pairing.orientedComponentCrossingCount e C B) % 2 =
      (∑ p : P B, ∑ q : P C, if position C q < position B p then 1 else 0) % 2 := by
  simp only [PairingOn.orientedComponentCrossingCount, Fintype.sum_prod_type]
  exact pairing.sum_geometricCrossings_mod_two_eq_positionInversions
    (fun p => e ⟨B, p⟩) (fun q => e ⟨C, q⟩)
    (fun _ _ h => hBC (congrArg Sigma.fst (e.injective h)))
    (endpointEquiv B) (endpointEquiv C) (position B) (position C)
    (hposition B) (hposition C)

/-- A geometric crossing count between distinct components is even when one component's
positions form even-sized dependent fibers and their order relative to the other component is constant
within each fiber. Empty fibers are allowed. The result is independent of how the local pairing is represented. -/
theorem PairingOn.symmetrizedComponentCrossingCount_mod_two_eq_zero_of_even_fiber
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
    (pairing.orientedComponentCrossingCount e B C + pairing.orientedComponentCrossingCount e C B) % 2 = 0 := by
  classical
  letI : (D : ι) → Fintype (P D) := fun D => Fintype.ofFinite (P D)
  rw [pairing.symmetrizedComponentCrossingCount_mod_two_eq_endpointInversionCount
    e endpointEquiv position hposition B C hBC]
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun p _ => ?_
  exact Fintype.dvd_sum_equiv_sigma_of_dvd_card fiber.symm
    (fun q => if position C q < position B p then 1 else 0)
    (fun v q r => if_congr
      (huniform p (fiber.symm ⟨v, q⟩) (fiber.symm ⟨v, r⟩) (by simp)) rfl rfl) hcard

/-- The crossing count is the double sum of the oriented component crossing counts. -/
theorem PairingOn.crossingCount_eq_sum_orientedComponentCrossingCount [Fintype ι] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) :
    pairing.crossingCount = ∑ B : ι, ∑ C : ι, pairing.orientedComponentCrossingCount e B C := by
  classical
  rw [pairing.crossingCount_eq_sum_sum_orientedCrosses_of_equiv e, Fintype.sum_sigma]
  simp_rw [Fintype.sum_sigma]
  simp only [PairingOn.orientedComponentCrossingCount, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun B _ => Finset.sum_comm


open Classical in
/-- The total oriented crossing count between distinct components. -/
noncomputable def PairingOn.interComponentCrossingCount [Fintype ι] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) : ℕ :=
  ∑ BC ∈ (Finset.univ : Finset ι).offDiag,
    pairing.orientedComponentCrossingCount e BC.1 BC.2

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
    (fun B C => pairing.orientedComponentCrossingCount e B C)
    (fun B C => ∑ p : P B, ∑ q : P C, if position C q < position B p then 1 else 0)
  intro B _ C _ hBC
  exact pairing.symmetrizedComponentCrossingCount_mod_two_eq_endpointInversionCount
    e endpointEquiv position hposition B C (fun h => hBC.ne (congrArg blockOrder h))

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
  classical
  rw [pairing.crossingCount_eq_sum_orientedComponentCrossingCount e,
    finset_sum_sum_eq_sum_diag_add_sum_offDiag Finset.univ
      (pairing.orientedComponentCrossingCount e)]
  refine congrArg (· + pairing.interComponentCrossingCount e) (Finset.sum_congr rfl fun B _ => ?_)
  rw [PairingOn.orientedComponentCrossingCount, Fintype.sum_prod_type]
  exact (localPairing B).sum_sum_orientedCrosses_map_eq_crossingCount (position B) (hmono B)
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
        (pairing.orientedComponentCrossingCount e) (fun _ _ => 0)
        (fun B _ C _ hBC => by
          simpa [Nat.ModEq] using
            pairing.symmetrizedComponentCrossingCount_mod_two_eq_zero_of_even_fiber
              e (fun D => (localPairing D).pairEndpointEquiv) position
              (fun D pr => Or.inl (by simpa using hpair D pr))
              B C hBC (fiber C) (huniform B C hBC) (hcard C)))
  simpa only [Nat.add_zero, Nat.ModEq] using
    (Nat.ModEq.refl (n := 2) (∑ B, (localPairing B).crossingCount)).add hoff

end ComponentCrossing

/-- Factor a signed contraction over any finite family of partner-closed blocks.
The embeddings preserve order within each block. Blocks may be empty or disconnected.
Only the parity of the inter-block position inversions enters the exchange weight. -/
theorem PairingOn.evaluation_eq_prod_of_closed_blocks
    {R : Type*} [CommMonoid R] (ζ : R) (hζ : ζ ^ 2 = 1)
    {ι α : Type*} [Fintype ι] [Fintype α] [LinearOrder α]
    {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (pos : (Σ B, δ B) ≃ α)
    (hpartner : ∀ B p, pairing.val (pos ⟨B, p⟩) = pos ⟨B, (localPairing B).val p⟩)
    (hmono : ∀ B, StrictMono (fun p : δ B => pos ⟨B, p⟩))
    {κ : Type*} [LinearOrder κ] (order : ι → κ) (hinj : Function.Injective order)
    (inter : ℕ) (pairValue : α → α → R) (localPairValue : ∀ B, δ B → δ B → R)
    (hinv : (∑ BC ∈ (Finset.univ : Finset ι).offDiag,
        if order BC.1 < order BC.2 then
          ∑ p : δ BC.1, ∑ q : δ BC.2, if pos ⟨BC.2, q⟩ < pos ⟨BC.1, p⟩ then 1 else 0
        else 0) % 2 = inter % 2)
    (hvalue : ∀ B (pr : (localPairing B).NormalizedPair),
      pairValue (pos ⟨B, pr.1.1⟩) (pos ⟨B, pr.1.2⟩) = localPairValue B pr.1.1 pr.1.2) :
    ζ ^ inter * pairing.evaluation (ζ ^ pairing.crossingCount) pairValue =
      ∏ B, (localPairing B).evaluation
        (ζ ^ (localPairing B).crossingCount) (localPairValue B) := by
  classical
  let e := pairing.normalizedPairSigmaEquiv localPairing pos hpartner
  have hp (B) (pr : (localPairing B).NormalizedPair) :
      (e ⟨B, pr⟩).1 = (pos ⟨B, pr.1.1⟩, pos ⟨B, pr.1.2⟩) :=
    PairingOn.normalizedPairSigmaEquiv_apply _ _ _ hpartner B pr
      (hmono B ((localPairing B).pairs_normalized pr.2))
  have hcrossing : pairing.crossingCount % 2 =
      ((∑ B, (localPairing B).crossingCount) + inter) % 2 := by
    rw [pairing.crossingCount_eq_sum_localCrossingCount_add_inter localPairing e
      (fun B p => pos ⟨B, p⟩) hmono hp]
    exact (Nat.ModEq.refl _).add ((pairing.interComponentCrossingCount_mod_two_eq_orderedPositionInversions
      e (fun B => (localPairing B).pairEndpointEquiv) (fun B p => pos ⟨B, p⟩)
      (fun B pr => Or.inl (by simpa using hp B pr)) order hinj).trans hinv)
  have h := pairing.evaluation_eq_mul_prod_components localPairing e
    (ζ ^ pairing.crossingCount) (ζ ^ inter)
    (fun B => ζ ^ (localPairing B).crossingCount) pairValue localPairValue
    (by
      rw [pow_eq_pow_of_modEq (n := 2) hcrossing hζ, pow_add, ← Finset.prod_pow_eq_pow_sum]
      ac_rfl) (fun B pr => by rw [hp B pr]; exact hvalue B pr)
  rw [h, ← mul_assoc, ← mul_pow, ← pow_two, hζ, one_pow, one_mul]

end Combinatorics
