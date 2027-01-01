module

public import SchubertCounting.SkewFields.ProductCancel

/-! # The representation of a product

* `SkewFields.splitSum w F` is the sum of `F u v` over the cuts `w = u v`.
* `SkewFields.LinRep.cutRep R₁ R₂ C` has start row `(α, α C)`, transitions
  `[[M_ℓ, M_ℓ C], [0, N_ℓ]]` and terminal column `(0, d)`; it represents the cut sum
  `w ↦ ∑_{w = u v} α M_u C N_v d` (`SkewFields.LinRep.eval_cutRep`).
* `SkewFields.LinRep.filter R` is the reduction filter: it remembers the last letter (or the empty
  start) and omits transitions that would introduce an inverse pair. It represents `R` on reduced
  words and zero on unreduced ones (`SkewFields.LinRep.eval_filter`).
* Every closed walk of `cutRep` lies in one diagonal block, by upper triangularity, so positive
  cycles of the factors give positive cycles of `cutRep` and of its filter
  (`SkewFields.LinRep.positiveCycles_filter_cutRep`).
-/

@[expose] public section

namespace SkewFields

open Matrix FreeGroup

section Split

variable {L M : Type*} [AddCommMonoid M]

/-- The sum of `F u v` over the cuts `w = u v`. -/
def splitSum (w : List L) (F : List L → List L → M) : M :=
  ∑ i ∈ Finset.range (w.length + 1), F (w.take i) (w.drop i)

/-- The cut sum of the empty word is `F [] []`. -/
theorem splitSum_nil (F : List L → List L → M) : splitSum [] F = F [] [] := by
  simp [splitSum]

/-- The cut sum of `ℓ w`: the cut before `ℓ` and the cuts of `w` with `ℓ` added to the first part.
-/
theorem splitSum_cons (ℓ : L) (w : List L) (F : List L → List L → M) :
    splitSum (ℓ :: w) F = F [] (ℓ :: w) + splitSum w (fun u v => F (ℓ :: u) v) := by
  rw [splitSum, List.length_cons, Finset.sum_range_succ', add_comm]
  simp [splitSum]

/-- The cut sum as a sum over all pairs `(u, v)` with `u v = w`. -/
theorem splitSum_eq_finsum [DecidableEq L] (w : List L) (F : List L → List L → M) :
    splitSum w F = ∑ᶠ p : List L × List L, if p.1 ++ p.2 = w then F p.1 p.2 else 0 := by
  have hinj : Set.InjOn (fun i => (w.take i, w.drop i))
      (Finset.range (w.length + 1) : Set ℕ) := fun i hi j hj h => by
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have := congrArg (fun p => p.1.length) h
    simp only [List.length_take] at this
    omega
  rw [finsum_eq_sum_of_support_subset (s := (Finset.range (w.length + 1)).image
    fun i => (w.take i, w.drop i)), Finset.sum_image hinj, splitSum]
  · exact Finset.sum_congr rfl fun i _ => by simp
  · intro p hp
    have h : p.1 ++ p.2 = w := by by_contra h; exact hp (by simp [h])
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    refine ⟨p.1.length, by rw [← h, List.length_append]; omega, ?_⟩
    rw [← h]; simp

end Split

namespace LinRep

variable {K L σ₁ σ₂ : Type*} [Field K] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂]
  [DecidableEq σ₂]

/-- The representation of the cut sum for a matrix `C`. -/
def cutRep (R₁ : LinRep K L σ₁) (R₂ : LinRep K L σ₂) (C : Matrix σ₁ σ₂ K) :
    LinRep K L (σ₁ ⊕ σ₂) where
  start := Sum.elim R₁.start (R₁.start ᵥ* C)
  trans ℓ := fromBlocks (R₁.trans ℓ) (R₁.trans ℓ * C) 0 (R₂.trans ℓ)
  term := Sum.elim 0 R₂.term

variable (R₁ : LinRep K L σ₁) (R₂ : LinRep K L σ₂) (C : Matrix σ₁ σ₂ K)

/-- The matrices of the cut representation are block upper triangular with the cut sum in the
corner. -/
theorem mat_cutRep (w : List L) : (cutRep R₁ R₂ C).mat w = fromBlocks (R₁.mat w)
    (splitSum w (fun u v => R₁.mat u * C * R₂.mat v) - C * R₂.mat w) 0 (R₂.mat w) := by
  induction w with
  | nil => simp [splitSum_nil, fromBlocks_one]
  | cons ℓ w ih =>
    rw [mat_cons, ih, mat_cons, mat_cons, splitSum_cons]
    change fromBlocks (R₁.trans ℓ) (R₁.trans ℓ * C) 0 (R₂.trans ℓ) * _ = _
    rw [fromBlocks_multiply]
    congr 1
    · simp
    · have : splitSum w (fun u v => R₁.mat (ℓ :: u) * C * R₂.mat v) =
          R₁.trans ℓ * splitSum w (fun u v => R₁.mat u * C * R₂.mat v) := by
        rw [splitSum, splitSum, Matrix.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mat_cons]; simp only [Matrix.mul_assoc]
      rw [this]
      simp only [mat_cons, mat_nil, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    · simp
    · simp

/-- `cutRep` represents the cut sum `w ↦ ∑_{w = u v} α M_u C N_v d`. -/
theorem eval_cutRep (w : List L) : (cutRep R₁ R₂ C).eval w =
    splitSum w (fun u v => R₁.start ⬝ᵥ (R₁.mat u *ᵥ (C *ᵥ (R₂.mat v *ᵥ R₂.term)))) := by
  have h1 : (splitSum w fun u v => R₁.mat u * C * R₂.mat v) *ᵥ R₂.term =
      splitSum w (fun u v => R₁.mat u *ᵥ (C *ᵥ (R₂.mat v *ᵥ R₂.term))) := by
    rw [splitSum, splitSum, Matrix.sum_mulVec]
    exact Finset.sum_congr rfl fun i _ => by simp only [← Matrix.mulVec_mulVec]
  have h2 : (R₁.start ᵥ* C) ⬝ᵥ (R₂.mat w *ᵥ R₂.term) =
      R₁.start ⬝ᵥ ((C * R₂.mat w) *ᵥ R₂.term) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec R₁.start C]
  rw [eval, mat_cutRep]
  change Sum.elim R₁.start (R₁.start ᵥ* C) ⬝ᵥ (fromBlocks _ _ _ _ *ᵥ Sum.elim 0 R₂.term) = _
  rw [fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, mulVec_zero, zero_add,
    sumElim_dotProduct_sumElim, Matrix.sub_mulVec, dotProduct_sub]
  rw [h2, sub_add_cancel, h1, splitSum, splitSum, dotProduct_sum]

end LinRep

end SkewFields
