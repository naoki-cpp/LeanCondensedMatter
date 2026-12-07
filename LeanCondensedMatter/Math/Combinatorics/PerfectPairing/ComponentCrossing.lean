import LeanCondensedMatter.Math.Combinatorics.PerfectPairing.CrossingParity
import LeanCondensedMatter.Math.Combinatorics.FiniteSumModEq
import LeanCondensedMatter.Math.Combinatorics.FintypeProduct

set_option linter.style.header false

/-!
# Crossing counts along a decomposition of the pairs

A decomposition of the normalized pairs of a pairing into components is an equivalence
`(Σ B, F B) ≃ pairing.NormalizedPair`. Reindexing the crossing count along it splits the count into
oriented contributions from ordered pairs of components.

When the two orientations between distinct components cancel modulo two, the component-internal
contributions alone determine the global parity.
-/

namespace Combinatorics

variable {α ι : Type*} [Fintype α] [LinearOrder α]
  {F : ι → Type*} [∀ B, Fintype (F B)]

/-- Oriented crossing count from the pairs of component `B` to the pairs of component `C`. -/
noncomputable def PairingOn.componentCrossingCount (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) : ℕ :=
  ∑ x : F B × F C, if Crosses (e ⟨B, x.1⟩).1 (e ⟨C, x.2⟩).1 then 1 else 0

/-- Unoriented geometric crossing count between two components. -/
noncomputable def PairingOn.componentGeometricCrossingCount (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) : ℕ :=
  ∑ x : F B × F C,
    if Crosses (e ⟨B, x.1⟩).1 (e ⟨C, x.2⟩).1 ∨
      Crosses (e ⟨C, x.2⟩).1 (e ⟨B, x.1⟩).1 then 1 else 0

/-- The geometric crossing count between two components is the sum of its two orientations. -/
theorem PairingOn.componentGeometricCrossingCount_eq_oriented_add (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) :
    pairing.componentGeometricCrossingCount e B C =
      pairing.componentCrossingCount e B C + pairing.componentCrossingCount e C B := by
  simpa only [PairingOn.componentGeometricCrossingCount, PairingOn.componentCrossingCount,
    Fintype.sum_prod_type] using
    (sum_sum_crosses_oriented_add (fun p : F B => (e ⟨B, p⟩).1)
      (fun q : F C => (e ⟨C, q⟩).1)).symm

/-- The geometric crossing count between two components does not depend on their order. -/
theorem PairingOn.componentGeometricCrossingCount_comm (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B C : ι) :
    pairing.componentGeometricCrossingCount e B C =
      pairing.componentGeometricCrossingCount e C B := by
  rw [pairing.componentGeometricCrossingCount_eq_oriented_add e B C,
    pairing.componentGeometricCrossingCount_eq_oriented_add e C B]
  exact Nat.add_comm _ _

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
  letI : Fintype β := Fintype.ofFinite β
  rw [pairing.componentGeometricCrossingCount_mod_two_eq_endpointInversionCount
    e endpointEquiv position hposition B C hBC]
  apply Nat.mod_eq_zero_of_dvd
  refine Finset.dvd_sum fun p _ => ?_
  rw [← Equiv.sum_comp fiber.symm, Fintype.sum_sigma]
  refine Finset.dvd_sum fun v _ => ?_
  by_cases h : Nonempty (γ v)
  · let q := Classical.choice h
    have hsum :
        (∑ j : γ v, if position C (fiber.symm ⟨v, j⟩) < position B p then 1 else 0) =
          ∑ _ : γ v, if position C (fiber.symm ⟨v, q⟩) < position B p then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      exact if_congr (huniform p (fiber.symm ⟨v, j⟩) (fiber.symm ⟨v, q⟩) (by simp)) rfl rfl
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact dvd_mul_of_dvd_left (hcard v) _
  · letI : IsEmpty (γ v) := not_nonempty_iff.mp h
    simp

/-- The diagonal component crossing count agrees with a local pairing's crossing count when
the component equivalence maps local normalized pairs by a strictly monotone ambient position
map. -/
theorem PairingOn.componentCrossingCount_self_eq
    {δ : Type*} [Fintype δ] [LinearOrder δ]
    (pairing : PairingOn α) (localPairing : PairingOn δ)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair) (B : ι)
    (localEquiv : localPairing.NormalizedPair ≃ F B)
    (position : δ → α) (hmono : StrictMono position)
    (hpair : ∀ pr : localPairing.NormalizedPair,
      (e ⟨B, localEquiv pr⟩).1 =
        (position pr.1.1, position pr.1.2)) :
    pairing.componentCrossingCount e B B = localPairing.crossingCount := by
  rw [PairingOn.componentCrossingCount, Fintype.sum_prod_type]
  exact localPairing.sum_sum_crosses_map_eq_crossingCount position hmono
    (fun p : F B => (e ⟨B, p⟩).1) localEquiv.symm
    (fun p => by simpa only [Equiv.apply_symm_apply] using hpair (localEquiv.symm p))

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
  rw [← pairing.componentGeometricCrossingCount_eq_oriented_add e B C]
  exact pairing.componentGeometricCrossingCount_mod_two_eq_endpointInversionCount
    e endpointEquiv position hposition B C hBC

/-- The crossing count of a pairing assembled from order-preserving local pairings is
the sum of the local crossing counts and the residual crossings between components.
The normalized-pair decomposition may use arbitrary component fibers. -/
theorem PairingOn.crossingCount_eq_sum_localCrossingCount_add_inter [Fintype ι]
    {δ : ι → Type*} [∀ B, Fintype (δ B)] [∀ B, LinearOrder (δ B)]
    (pairing : PairingOn α) (localPairing : ∀ B, PairingOn (δ B))
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (localEquiv : ∀ B, (localPairing B).NormalizedPair ≃ F B)
    (position : ∀ B, δ B → α)
    (hmono : ∀ B, StrictMono (position B))
    (hpair : ∀ B (pr : (localPairing B).NormalizedPair),
      (e ⟨B, localEquiv B pr⟩).1 =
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
      simp_rw [← Finset.sum_product']
      rw [← Finset.diag_union_offDiag,
        Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.sum_diag]
      rfl
    _ = (∑ B : ι, (localPairing B).crossingCount) +
        pairing.interComponentCrossingCount e := by
      congr 1
      apply Finset.sum_congr rfl
      intro B _
      exact pairing.componentCrossingCount_self_eq (localPairing B) e B
        (localEquiv B) (position B) (hmono B) (hpair B)

/-- If geometric crossing counts between distinct components are even, the crossing count
has the same parity as the sum of the component-internal crossing counts. -/
theorem PairingOn.crossingCount_mod_two_eq_sum_componentCrossingCount_of_geometric_even
    [Fintype ι] (pairing : PairingOn α)
    (e : (Σ B : ι, F B) ≃ pairing.NormalizedPair)
    (hEven : ∀ B C : ι, B ≠ C →
      pairing.componentGeometricCrossingCount e B C % 2 = 0) :
    pairing.crossingCount % 2 =
      (∑ B : ι, pairing.componentCrossingCount e B B) % 2 := by
  rw [pairing.crossingCount_eq_sum_componentCrossingCount e]
  apply fintype_sum_sum_modEq_diag_of_pair_add_modEq_zero 2
  intro B C hBC
  change (pairing.componentCrossingCount e B C +
    pairing.componentCrossingCount e C B) % 2 = 0 % 2
  rw [← pairing.componentGeometricCrossingCount_eq_oriented_add e B C]
  exact hEven B C hBC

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
  rw [pairing.crossingCount_mod_two_eq_sum_componentCrossingCount_of_geometric_even e
    (fun B C hBC => pairing.componentGeometricCrossingCount_mod_two_eq_zero_of_even_fiber
      e (fun D => (localPairing D).pairEndpointEquiv) position
      (fun D pr => Or.inl (by simpa using hpair D pr))
      B C hBC (fiber C) (huniform B C hBC) (hcard C))]
  apply congrArg (fun n : ℕ => n % 2)
  exact Finset.sum_congr rfl fun B _ =>
    pairing.componentCrossingCount_self_eq (localPairing B) e B
      (Equiv.refl _) (position B) (hmono B) (hpair B)

end Combinatorics
