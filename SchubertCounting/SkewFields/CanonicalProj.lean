module

public import SchubertCounting.SkewFields.CanonicalTest

/-! # Comparing reached rows by restriction to the suffix span

The canonical form of a representation `(α, M, β)` of dimension `R` is computed by comparing the
reached rows `α M_w` by restriction to the suffix span, since this identifies exactly those giving
the same function. Two linear maps on rows have the same kernel:
`SkewFields.derivMap M β` sends a row `x` to the function `s ↦ x · M_s β` (so the row `α M_w`
goes to the derivative at `w`), and `SkewFields.projMap c` sends it to its values
`x · c_k` on a spanning family `c` of the suffix span (`SkewFields.ker_projMap_eq`). Linear maps
with equal kernels select the same first independent members of any list
(`SkewFields.firstIndep_map_eq`) and transfer span membership
(`SkewFields.mem_span_image_of_ker_eq`).
-/

@[expose] public section

namespace SkewFields

open Submodule Matrix

section Transfer

variable {K X W W' α : Type*} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup W]
  [Module K W] [AddCommGroup W'] [Module K W']

/-- An image lies in the image of a subspace exactly when the preimage lies in the subspace plus the
kernel. -/
theorem map_mem_map_iff (Φ : X →ₗ[K] W) (U : Submodule K X) (y : X) :
    Φ y ∈ U.map Φ ↔ y ∈ U ⊔ LinearMap.ker Φ := by
  rw [← mem_comap, comap_map_eq]

/-- Linear maps with equal kernels select the same first independent members. -/
theorem firstIndep_map_eq (Φ : X →ₗ[K] W) (Ψ : X →ₗ[K] W')
    (hker : LinearMap.ker Φ = LinearMap.ker Ψ) (g : α → X) (xs : List α) :
    ∀ U : Submodule K X, firstIndep (fun a => Φ (g a)) (U.map Φ) xs =
      firstIndep (fun a => Ψ (g a)) (U.map Ψ) xs := by
  induction xs with
  | nil => intro U; simp [firstIndep]
  | cons x xs ih =>
    intro U
    have hiff : Φ (g x) ∈ U.map Φ ↔ Ψ (g x) ∈ U.map Ψ := by
      rw [map_mem_map_iff, map_mem_map_iff, hker]
    have hΦ : U.map Φ ⊔ K ∙ Φ (g x) = (U ⊔ K ∙ g x).map Φ := by
      rw [Submodule.map_sup, map_span, Set.image_singleton]
    have hΨ : U.map Ψ ⊔ K ∙ Ψ (g x) = (U ⊔ K ∙ g x).map Ψ := by
      rw [Submodule.map_sup, map_span, Set.image_singleton]
    rw [firstIndep, firstIndep]
    split_ifs with h1 h2 h2
    · exact ih U
    · exact absurd (hiff.1 h1) h2
    · exact absurd (hiff.2 h2) h1
    · rw [hΦ, hΨ, ih]

/-- Linear maps with equal kernels transfer span membership. -/
theorem mem_span_image_of_ker_eq (Φ : X →ₗ[K] W) (Ψ : X →ₗ[K] W')
    (hker : LinearMap.ker Φ = LinearMap.ker Ψ) {S : Set X} {y : X}
    (h : Ψ y ∈ span K (Ψ '' S)) : Φ y ∈ span K (Φ '' S) := by
  rw [← map_span, map_mem_map_iff, hker, ← map_mem_map_iff, map_span]
  exact h

end Transfer

variable {A K : Type*} [Field K] {R m : ℕ}

/-- The row functional `v ↦ x · v`. -/
def dotLeft (x : Fin R → K) : (Fin R → K) →ₗ[K] K where
  toFun v := x ⬝ᵥ v
  map_add' u v := dotProduct_add x u v
  map_smul' c v := by simp [dotProduct_smul]

/-- Rows to functions: `x ↦ (s ↦ x · M_s β)`; the row `α M_w` goes to the derivative at `w`. -/
def derivMap (M : A → Matrix (Fin R) (Fin R) K) (β : Fin R → K) :
    (Fin R → K) →ₗ[K] (List A → K) where
  toFun x s := x ⬝ᵥ ((s.map M).prod *ᵥ β)
  map_add' x y := by funext s; simp [add_dotProduct]
  map_smul' c x := by funext s; simp [smul_dotProduct]

/-- Rows to their values on a family `c`: `x ↦ (k ↦ x · c_k)`. -/
def projMap (c : Fin m → Fin R → K) : (Fin R → K) →ₗ[K] (Fin m → K) where
  toFun x k := x ⬝ᵥ c k
  map_add' x y := by funext k; simp [add_dotProduct]
  map_smul' a x := by funext k; simp [smul_dotProduct]

/-- The derivative map sends the reached row `α M_w` to the derivative at `w`. -/
theorem derivMap_row (α : Fin R → K) (M : A → Matrix (Fin R) (Fin R) K) (β : Fin R → K)
    (w : List A) :
    derivMap M β (α ᵥ* (w.map M).prod) = fun s => (α ᵥ* ((w ++ s).map M).prod) ⬝ᵥ β := by
  funext s
  rw [eval_append]
  rfl

/-- A row vanishes on a spanning set of a subspace exactly when it vanishes on the subspace. -/
theorem dotProduct_eq_zero_span {x : Fin R → K} {S : Set (Fin R → K)}
    (h : ∀ v ∈ S, x ⬝ᵥ v = 0) : ∀ v ∈ span K S, x ⬝ᵥ v = 0 := by
  have : span K S ≤ LinearMap.ker (dotLeft x) := by
    rw [span_le]; intro v hv; exact h v hv
  exact fun v hv => this hv

/-- Restriction to a spanning family of the suffix span identifies rows with their functions. -/
theorem ker_projMap_eq {M : A → Matrix (Fin R) (Fin R) K} {β : Fin R → K}
    {c : Fin m → Fin R → K} (hc : span K (Set.range c) = suffixSpace M β) :
    LinearMap.ker (projMap c) = LinearMap.ker (derivMap M β) := by
  ext x
  simp only [LinearMap.mem_ker]
  constructor
  · intro hx
    funext s
    refine dotProduct_eq_zero_span (S := Set.range c) ?_ _ ?_
    · rintro _ ⟨k, rfl⟩; exact congrFun hx k
    · rw [hc]; exact subset_span ⟨s, rfl⟩
  · intro hx
    funext k
    exact dotProduct_eq_zero_of_suffix (fun s => congrFun hx s) (hc ▸ subset_span ⟨k, rfl⟩)

end SkewFields
