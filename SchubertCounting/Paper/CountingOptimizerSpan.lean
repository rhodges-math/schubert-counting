module

public import SchubertCounting.Paper.CountingRankOptFormula

/-!
# Right `𝒪`-spans of columns

Tools for the generating lists of the least maximizing pair and of the generators
`(H⁻¹A_{f_r}) ⋯ (H⁻¹A_{f_1}) H⁻¹ Σ e_j`, used in the proof of the lattice optimizer. For a division
ring `D`, `rSpan S` is the right `𝒪`-span of a set `S` of columns over `D((π))`, `𝒪 = D[[π]]`.

* `rSpan_min`: `rSpan S` is the least set containing `S` and `0` and closed under sums and right
  multiplication by integral series; `rSpan_rSpan`, `rSpan_union_rSpan`;
* `rSpan_image_mulVec`: matrices commute with right `𝒪`-spans; `rSpan_famImg` for families;
* `latOf_eq_rSpan`: the lattice of a basis is the right `𝒪`-span of its columns.
-/

@[expose] public section

namespace Counting

open Matrix

variable {D : Type*} [DivisionRing D] {n m : Type*}

/-- Right multiplication of a column by a scalar. -/
noncomputable def rMul (x : n → Laur D) (o : Laur D) : n → Laur D := fun i => x i * o

/-- A set of columns is **right `𝒪`-closed**: it contains `0` and is closed under sums and right
multiplication by integral series. -/
def IsRClosed (T : Set (n → Laur D)) : Prop :=
  (0 : n → Laur D) ∈ T ∧ (∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) ∧ ∀ x ∈ T, ∀ o, IsIntL o → rMul x o ∈ T

/-- The sum of a list of right multiples. -/
theorem rSpan_sum_cons (p : (n → Laur D) × Laur D) (l : List ((n → Laur D) × Laur D)) :
    ((p :: l).map fun p => fun i => p.1 i * p.2).sum =
      rMul p.1 p.2 + (l.map fun p => fun i => p.1 i * p.2).sum := by
  rw [List.map_cons, List.sum_cons]; rfl

/-- `S ⊆ rSpan S`. -/
theorem subset_rSpan (S : Set (n → Laur D)) : S ⊆ rSpan S := fun x hx =>
  ⟨[(x, 1)], by simpa using ⟨hx, isIntL_one⟩, by ext i; simp⟩

/-- **`rSpan S` is the least right `𝒪`-closed set containing `S`.** -/
theorem rSpan_min {S T : Set (n → Laur D)} (hT : IsRClosed T) (hST : S ⊆ T) : rSpan S ⊆ T := by
  rintro _ ⟨l, hl, rfl⟩
  induction l with
  | nil => simpa using hT.1
  | cons p l ih =>
    rw [rSpan_sum_cons]
    have hp := hl p (List.mem_cons_self ..)
    exact hT.2.1 _ (hT.2.2 _ (hST hp.1) _ hp.2) _
      (ih fun q hq => hl q (List.mem_cons_of_mem _ hq))

/-- `rSpan S` is right `𝒪`-closed. -/
theorem isRClosed_rSpan (S : Set (n → Laur D)) : IsRClosed (rSpan S) := by
  refine ⟨⟨[], by simp, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨l₁, h₁, rfl⟩ _ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun p hp => ?_, by rw [List.map_append, List.sum_append]⟩
    rcases List.mem_append.mp hp with hp | hp
    exacts [h₁ p hp, h₂ p hp]
  · rintro _ ⟨l, hl, rfl⟩ o ho
    refine ⟨l.map fun p => (p.1, p.2 * o), ?_, ?_⟩
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      exact ⟨(hl p hp).1, isIntL_mul (hl p hp).2 ho⟩
    · induction l with
      | nil => ext i; simp [rMul]
      | cons p l ih =>
        rw [rSpan_sum_cons, List.map_cons, rSpan_sum_cons,
          ← ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]
        ext i; simp only [rMul, Pi.add_apply, add_mul, mul_assoc]

/-- `rSpan` is monotone. -/
theorem rSpan_mono {S T : Set (n → Laur D)} (h : S ⊆ T) : rSpan S ⊆ rSpan T :=
  rSpan_min (isRClosed_rSpan T) (h.trans (subset_rSpan T))

/-- A right `𝒪`-closed set is its own span. -/
theorem rSpan_eq_self {T : Set (n → Laur D)} (hT : IsRClosed T) : rSpan T = T :=
  (rSpan_min hT subset_rfl).antisymm (subset_rSpan T)

/-- `rSpan (rSpan S) = rSpan S`. -/
theorem rSpan_rSpan (S : Set (n → Laur D)) : rSpan (rSpan S) = rSpan S :=
  rSpan_eq_self (isRClosed_rSpan S)

/-- `rSpan (rSpan S ∪ rSpan T) = rSpan (S ∪ T)`. -/
theorem rSpan_union_rSpan (S T : Set (n → Laur D)) :
    rSpan (rSpan S ∪ rSpan T) = rSpan (S ∪ T) := by
  refine (rSpan_min (isRClosed_rSpan _) (Set.union_subset ?_ ?_)).antisymm
    (rSpan_mono (Set.union_subset_union (subset_rSpan S) (subset_rSpan T)))
  exacts [rSpan_mono Set.subset_union_left, rSpan_mono Set.subset_union_right]

variable [Fintype n]

/-- Matrices commute with right multiplication by scalars. -/
theorem mulVec_rMul (M : Matrix m n (Laur D)) (x : n → Laur D) (o : Laur D) :
    M *ᵥ rMul x o = rMul (M *ᵥ x) o := by
  ext i
  simp only [rMul, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- The image of a right `𝒪`-span under a matrix lies in the span of the image. -/
theorem image_mulVec_rSpan_subset (M : Matrix m n (Laur D)) (S : Set (n → Laur D)) :
    (M *ᵥ ·) '' rSpan S ⊆ rSpan ((M *ᵥ ·) '' S) := by
  have hT : IsRClosed {x : n → Laur D | M *ᵥ x ∈ rSpan ((M *ᵥ ·) '' S)} := by
    refine ⟨by simpa using (isRClosed_rSpan _).1, fun x hx y hy => ?_, fun x hx o ho => ?_⟩
    · simpa [mulVec_add] using (isRClosed_rSpan _).2.1 _ hx _ hy
    · simpa [Set.mem_ofPred_eq, mulVec_rMul] using (isRClosed_rSpan _).2.2 _ hx o ho
  rintro _ ⟨x, hx, rfl⟩
  exact rSpan_min hT (fun y hy => subset_rSpan _ ⟨y, hy, rfl⟩) hx

/-- **Matrices commute with right `𝒪`-spans.** -/
theorem rSpan_image_mulVec (M : Matrix m n (Laur D)) (S : Set (n → Laur D)) :
    rSpan ((M *ᵥ ·) '' rSpan S) = rSpan ((M *ᵥ ·) '' S) :=
  (rSpan_min (isRClosed_rSpan _) (image_mulVec_rSpan_subset M S)).antisymm
    (rSpan_mono (Set.image_mono (subset_rSpan S)))

/-- The images of a set of columns under a family of matrices. -/
def famImg {ι : Type*} (M : ι → Matrix m n (Laur D)) (V : Set (n → Laur D)) :
    Set (m → Laur D) :=
  {y | ∃ f x, x ∈ V ∧ y = M f *ᵥ x}

/-- `rSpan (∑_f M_f rSpan G) = rSpan (∑_f M_f G)`. -/
theorem rSpan_famImg {ι : Type*} (M : ι → Matrix m n (Laur D)) (G : Set (n → Laur D)) :
    rSpan (famImg M (rSpan G)) = rSpan (famImg M G) := by
  refine (rSpan_min (isRClosed_rSpan _) ?_).antisymm
    (rSpan_mono fun y ⟨f, x, hx, hy⟩ => ⟨f, x, subset_rSpan G hx, hy⟩)
  rintro _ ⟨f, x, hx, rfl⟩
  refine rSpan_mono ?_ (image_mulVec_rSpan_subset (M f) G ⟨x, hx, rfl⟩)
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨f, z, hz, rfl⟩

/-- `N (∑_f M_f V) = ∑_f (N M_f) V`. -/
theorem image_famImg {ι : Type*} {p : Type*} [Fintype m] (N : Matrix p m (Laur D))
    (M : ι → Matrix m n (Laur D)) (V : Set (n → Laur D)) :
    (N *ᵥ ·) '' famImg M V = famImg (fun f => N * M f) V := by
  ext y
  simp only [famImg, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨f, x, hx, rfl⟩, rfl⟩
    exact ⟨f, x, hx, by rw [mulVec_mulVec]⟩
  · rintro ⟨f, x, hx, rfl⟩
    exact ⟨_, ⟨f, x, hx, rfl⟩, by rw [mulVec_mulVec]⟩

/-- The columns of a matrix. -/
def colSet (G : Matrix m n (Laur D)) : Set (m → Laur D) := Set.range fun j i => G i j

/-- A lattice `latOf G` is right `𝒪`-closed. -/
theorem isRClosed_latOf (G : Matrix m n (Laur D)) : IsRClosed (latOf G) := by
  refine ⟨⟨0, fun _ => isIntL_zero, by simp⟩, ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    exact ⟨v + w, fun i => isIntL_add (hv i) (hw i), by rw [mulVec_add]⟩
  · rintro _ ⟨v, hv, rfl⟩ o ho
    exact ⟨rMul v o, fun i => isIntL_mul (hv i) ho, (mulVec_rMul G v o).symm⟩

/-- **`latOf G` is the right `𝒪`-span of the columns of `G`.** -/
theorem latOf_eq_rSpan [DecidableEq n] (G : Matrix m n (Laur D)) :
    latOf G = rSpan (colSet G) := by
  refine subset_antisymm ?_ (rSpan_min (isRClosed_latOf G) ?_)
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨Finset.univ.toList.map fun j => ((fun i => G i j), v j), ?_, ?_⟩
    · intro p hp
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
      exact ⟨⟨j, rfl⟩, hv j⟩
    · rw [List.map_map, Finset.sum_map_toList]
      ext i
      simp [mulVec, dotProduct, Finset.sum_apply]
  · rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, fun i => ?_, ?_⟩
    · by_cases h : i = j
      · subst h; simpa using isIntL_one
      · simpa [h] using isIntL_zero
    · ext i
      simp [mulVec, dotProduct, Pi.single_apply]

end Counting
