module

public import SchubertCounting.Paper.CountingOptimizerSpan

/-!
# Images of lattices under coefficient maps

For a ring homomorphism `φ : D((π)) → D'((π))` preserving integral series, applied to columns
entry by entry (`vecMap φ`):
* `image_rSpan_subset`: `φ(rSpan S) ⊆ rSpan (φ S)`; with an inverse preserving integral series,
  equality (`image_rSpan`), hence `φ(latOf G) = latOf (φ G)` (`image_latOf`);
* `extendSet_latOf`: extending the constants of a lattice with basis `G` gives the lattice with
  basis `G` read over `𝔻_K`;
* `latOf_mul_unit`: right multiplication of a basis by a unit over `𝒪` does not change the
  lattice; `isIntUnit_map`: units over `𝒪` are preserved.
-/

@[expose] public section

namespace Counting

open SkewFields Matrix

section Image

variable {D D' : Type*} [DivisionRing D] [DivisionRing D'] {n m : Type*}

/-- A map of series applied to a column entry by entry. -/
def vecMap (φ : Laur D →+* Laur D') (x : n → Laur D) : n → Laur D' := fun i => φ (x i)

/-- `vecMap` preserves `0`. -/
theorem vecMap_zero (φ : Laur D →+* Laur D') : vecMap φ (0 : n → Laur D) = 0 :=
  funext fun _ => map_zero φ

/-- `vecMap` is additive. -/
theorem vecMap_add (φ : Laur D →+* Laur D') (x y : n → Laur D) :
    vecMap φ (x + y) = vecMap φ x + vecMap φ y :=
  funext fun _ => map_add φ _ _

/-- `vecMap` commutes with right multiplication by a scalar series. -/
theorem vecMap_rMul (φ : Laur D →+* Laur D') (x : n → Laur D) (o : Laur D) :
    vecMap φ (rMul x o) = rMul (vecMap φ x) (φ o) :=
  funext fun _ => map_mul φ _ _

/-- `vecMap` of a matrix-vector product. -/
theorem vecMap_mulVec [Fintype n] (φ : Laur D →+* Laur D') (M : Matrix m n (Laur D))
    (x : n → Laur D) : vecMap φ (M *ᵥ x) = M.map φ *ᵥ vecMap φ x :=
  funext fun i => RingHom.map_mulVec φ M x i

/-- `φ(rSpan S) ⊆ rSpan (φ S)` when `φ` preserves integral series. -/
theorem image_rSpan_subset (φ : Laur D →+* Laur D') (hφ : ∀ x, IsIntL x → IsIntL (φ x))
    (S : Set (n → Laur D)) : vecMap φ '' rSpan S ⊆ rSpan (vecMap φ '' S) := by
  have hR := isRClosed_rSpan (vecMap φ '' S)
  have hle : rSpan S ⊆ vecMap φ ⁻¹' rSpan (vecMap φ '' S) := by
    refine rSpan_min ⟨?_, ?_, ?_⟩ fun x hx => subset_rSpan _ ⟨x, hx, rfl⟩
    · rw [Set.mem_preimage, vecMap_zero]; exact hR.1
    · intro x hx y hy; rw [Set.mem_preimage, vecMap_add]; exact hR.2.1 _ hx _ hy
    · intro x hx o ho
      rw [Set.mem_preimage, vecMap_rMul]
      exact hR.2.2 _ hx _ (hφ o ho)
  rintro _ ⟨x, hx, rfl⟩
  exact hle hx

/-- `φ(rSpan S) = rSpan (φ S)` when `φ` has a right inverse, both preserving integral series. -/
theorem image_rSpan (φ : Laur D →+* Laur D') (ψ : Laur D' →+* Laur D)
    (hφ : ∀ x, IsIntL x → IsIntL (φ x)) (hψ : ∀ x, IsIntL x → IsIntL (ψ x))
    (hφψ : ∀ x, φ (ψ x) = x) (S : Set (n → Laur D)) :
    vecMap φ '' rSpan S = rSpan (vecMap φ '' S) := by
  refine subset_antisymm (image_rSpan_subset φ hφ S) (rSpan_min ⟨?_, ?_, ?_⟩
    (Set.image_mono (subset_rSpan S)))
  · exact ⟨0, (isRClosed_rSpan S).1, vecMap_zero φ⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨x + y, (isRClosed_rSpan S).2.1 _ hx _ hy, vecMap_add φ x y⟩
  · rintro _ ⟨x, hx, rfl⟩ o ho
    refine ⟨rMul x (ψ o), (isRClosed_rSpan S).2.2 _ hx _ (hψ o ho), ?_⟩
    rw [vecMap_rMul, hφψ]

/-- The image of the column set of `G` is the column set of `φ(G)`. -/
theorem image_colSet (φ : Laur D →+* Laur D') (G : Matrix m n (Laur D)) :
    vecMap φ '' colSet G = colSet (G.map φ) := by
  rw [colSet, colSet, ← Set.range_comp]
  rfl

/-- `φ(latOf G) = latOf (φ G)`. -/
theorem image_latOf [Fintype n] [DecidableEq n] (φ : Laur D →+* Laur D') (ψ : Laur D' →+* Laur D)
    (hφ : ∀ x, IsIntL x → IsIntL (φ x)) (hψ : ∀ x, IsIntL x → IsIntL (ψ x))
    (hφψ : ∀ x, φ (ψ x) = x) (G : Matrix m n (Laur D)) :
    vecMap φ '' latOf G = latOf (G.map φ) := by
  rw [latOf_eq_rSpan, latOf_eq_rSpan, image_rSpan φ ψ hφ hψ hφψ, image_colSet]

/-- `rSpan (φ (rSpan S)) = rSpan (φ S)`. -/
theorem rSpan_image_rSpan (φ : Laur D →+* Laur D') (hφ : ∀ x, IsIntL x → IsIntL (φ x))
    (S : Set (n → Laur D)) : rSpan (vecMap φ '' rSpan S) = rSpan (vecMap φ '' S) := by
  refine subset_antisymm ?_ (rSpan_mono (Set.image_mono (subset_rSpan S)))
  rw [← rSpan_rSpan (vecMap φ '' S)]
  exact rSpan_mono (image_rSpan_subset φ hφ S)

/-- `rSpan (φ (latOf G)) = latOf (φ G)`. -/
theorem rSpan_image_latOf [Fintype n] [DecidableEq n] (φ : Laur D →+* Laur D')
    (hφ : ∀ x, IsIntL x → IsIntL (φ x)) (G : Matrix m n (Laur D)) :
    rSpan (vecMap φ '' latOf G) = latOf (G.map φ) := by
  rw [latOf_eq_rSpan, latOf_eq_rSpan, rSpan_image_rSpan φ hφ, image_colSet]

/-- Units over `𝒪` are preserved by maps preserving integral series. -/
theorem isIntUnit_map [Fintype n] [DecidableEq n] (φ : Laur D →+* Laur D')
    (hφ : ∀ x, IsIntL x → IsIntL (φ x)) {P : Matrix n n (Laur D)} (hP : IsIntUnit P) :
    IsIntUnit (P.map φ) := by
  obtain ⟨hPi, P', hP'i, h1, h2⟩ := hP
  refine ⟨fun i j => hφ _ (hPi i j), P'.map φ, fun i j => hφ _ (hP'i i j), ?_, ?_⟩
  · rw [← Matrix.map_mul, h1, Matrix.map_one φ (map_zero φ) (map_one φ)]
  · rw [← Matrix.map_mul, h2, Matrix.map_one φ (map_zero φ) (map_one φ)]

end Image

section Unit

variable {D : Type*} [DivisionRing D] {n m : Type*} [Fintype n] [DecidableEq n]

/-- Right multiplication of a basis by a unit over `𝒪` does not change the lattice. -/
theorem latOf_mul_unit (G : Matrix m n (Laur D)) {U : Matrix n n (Laur D)} (hU : IsIntUnit U) :
    latOf (G * U) = latOf G := by
  obtain ⟨hUi, U', hU'i, h1, -⟩ := hU
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨U *ᵥ v, fun i => isIntL_sum _ fun j _ => isIntL_mul (hUi i j) (hv j), by
      rw [mulVec_mulVec]⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨U' *ᵥ v, fun i => isIntL_sum _ fun j _ => isIntL_mul (hU'i i j) (hv j), by
      rw [mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]⟩

end Unit

section Extension

variable {k : Type} [Field k] {r s : ℕ} (K : Type) [Field K] [Algebra k K]

/-- Extending the constants of the lattice with basis `G`. -/
theorem extendSet_latOf (G : Matrix (Fin s) (Fin s) (Laur (SkewD k r))) :
    extendSet K (latOf G) = latOf (G.map (extendL (k := k) K r)) := by
  exact rSpan_image_latOf (extendL (k := k) K r)
    (fun _ hx => isIntL_mapL (φ := extendD (k := k) K r) hx) G

end Extension

end Counting
