import Mathlib.Data.Finset.Sort

set_option linter.style.header false

/-!
# Uniqueness of finite increasing enumerations
-/

/-- Increasing maps from the same finite index type coincide if the second map's
range is contained in the first map's range. -/
theorem StrictMono.eq_of_fin_range_subset {α : Type*} [LinearOrder α]
    {n : ℕ} {f g : Fin n → α} (hf : StrictMono f) (hg : StrictMono g)
    (h : ∀ i, ∃ j, f j = g i) : f = g := by
  classical
  let s := Finset.univ.image f
  have hs : s.card = n := by
    dsimp [s]
    rw [Finset.card_image_of_injective _ hf.injective]
    simp
  exact (Finset.orderEmbOfFin_unique hs
    (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) hf).trans
    (Finset.orderEmbOfFin_unique hs (fun i => by
      obtain ⟨j, hj⟩ := h i
      exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩) hg).symm

/-- Enumerating a finite subset of an increasing enumeration agrees with enumerating its image. -/
theorem Finset.orderEmbOfFin_comp_image
    {α : Type*} [LinearOrder α] {m k : ℕ} (S : Finset α) (hS : S.card = m)
    (B : Finset (Fin m)) (hB : B.card = k) (i : Fin k) :
    (S.orderEmbOfFin hS) (B.orderEmbOfFin hB i) =
      ((B.map (S.orderEmbOfFin hS).toEmbedding).orderEmbOfFin
        (by simp [hB])) i := by
  classical
  let e := S.orderEmbOfFin hS
  let T := B.map e.toEmbedding
  have hcard : T.card = k := by simp [T, hB]
  have hmem (j : Fin k) : e (B.orderEmbOfFin hB j) ∈ T := by
    exact Finset.mem_map.mpr
      ⟨B.orderEmbOfFin hB j, Finset.orderEmbOfFin_mem B hB j, rfl⟩
  have hmono : StrictMono (fun j : Fin k => e (B.orderEmbOfFin hB j)) :=
    e.strictMono.comp (B.orderEmbOfFin hB).strictMono
  have hu := Finset.orderEmbOfFin_unique hcard hmem hmono
  exact congrFun hu i
