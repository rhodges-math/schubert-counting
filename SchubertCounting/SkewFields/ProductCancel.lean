module

public import SchubertCounting.SkewFields.ProductWalk

/-! # The cancellation matrix

Let `(α, M, β)` and `(c, N, d)` be linear representations. The cancellation matrix `C`
satisfies `C = β c + ∑_ℓ M_ℓ C N_{ℓ⁻¹}`; expanding gives `C = ∑_h M_h β c N_{h⁻¹}`, where
`h⁻¹` reverses the word and inverts its letters.

* `SkewFields.LinRep.cancelIter`: the iteration `C ↦ β c + ∑_ℓ M_ℓ C N_{ℓ⁻¹}` from zero; its
  `t`-th value is the sum over words of length `< t` (`SkewFields.LinRep.cancelIter_eq`).
* If both factors have positive cycles, the dependency graph is acyclic, so the terms with
  `|h| ≥ r₁ r₂` vanish (`SkewFields.LinRep.cancelTerm_eq_zero`). The iteration is then stationary
  from step `r₁ r₂` on, and `SkewFields.LinRep.cancelMat` (step `r₁ r₂`) solves this equation
  and equals the finite sum
  (`SkewFields.LinRep.cancelMat_eq_finsum`).

Cost: `r₁ r₂` iterations, each with `2 |𝒜|` products of an `r₁ × r₁`, an `r₁ × r₂` and an
`r₂ × r₂` matrix.
-/

@[expose] public section

namespace SkewFields

open Matrix FreeGroup

section Words

variable {L : Type*} [Fintype L] [DecidableEq L]

/-- The words of length less than `t`. -/
def wordsLt : ℕ → Finset (List L)
  | 0 => ∅
  | t + 1 => insert [] (Finset.univ.biUnion fun ℓ => (wordsLt t).image (List.cons ℓ))

/-- A word lies in `wordsLt t` exactly when its length is less than `t`. -/
theorem mem_wordsLt {t : ℕ} {h : List L} : h ∈ wordsLt t ↔ h.length < t := by
  induction t generalizing h with
  | zero => simp [wordsLt]
  | succ t ih =>
    rcases h with _ | ⟨ℓ, h⟩
    · simp [wordsLt]
    · simp [wordsLt, ih]

/-- The words of length less than `s` are among those of length less than `t ≥ s`. -/
theorem wordsLt_mono {s t : ℕ} (hst : s ≤ t) : wordsLt (L := L) s ⊆ wordsLt t := fun h hh => by
  rw [mem_wordsLt] at hh ⊢; omega

/-- A sum over the words of length less than `t + 1`, split at the first letter. -/
theorem sum_wordsLt_succ {M : Type*} [AddCommMonoid M] (t : ℕ) (X : List L → M) :
    ∑ h ∈ wordsLt (t + 1), X h = X [] + ∑ ℓ, ∑ h ∈ wordsLt t, X (ℓ :: h) := by
  rw [wordsLt, Finset.sum_insert (by simp), Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_image fun x _ y _ hxy => List.cons_injective hxy]
  · intro ℓ _ ℓ' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro h h₁ h₂
    simp only [Finset.mem_image] at h₁ h₂
    obtain ⟨x, -, rfl⟩ := h₁
    obtain ⟨y, -, hy⟩ := h₂
    exact hne (List.cons_eq_cons.mp hy).1.symm

end Words

namespace LinRep

variable {K ι σ₁ σ₂ : Type*} [Field K]
  [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₂] [DecidableEq σ₂]
  (R₁ : LinRep K (ι × Bool) σ₁) (R₂ : LinRep K (ι × Bool) σ₂)

/-- The term `M_h β c N_{h⁻¹}` of the cancellation matrix. -/
def cancelTerm (h : Word ι) : Matrix σ₁ σ₂ K :=
  R₁.mat h * vecMulVec R₁.term R₂.start * R₂.mat (invRev h)

/-- The matrix of a one-letter word is its transition matrix. -/
theorem mat_singleton {L σ : Type*} [Fintype σ] [DecidableEq σ] (R : LinRep K L σ) (ℓ : L) :
    R.mat [ℓ] = R.trans ℓ := by
  rw [mat_cons, mat_nil, mul_one]

/-- The term of the empty word is `β c`. -/
theorem cancelTerm_nil : cancelTerm R₁ R₂ [] = vecMulVec R₁.term R₂.start := by
  simp [cancelTerm, show invRev ([] : Word ι) = [] from rfl]

/-- The term of `ℓ h` is `M_ℓ (M_h β c N_{h⁻¹}) N_{ℓ⁻¹}`. -/
theorem cancelTerm_cons (ℓ : ι × Bool) (h : Word ι) :
    cancelTerm R₁ R₂ (ℓ :: h) = R₁.trans ℓ * cancelTerm R₁ R₂ h * R₂.trans (letterInv ℓ) := by
  rw [cancelTerm, cancelTerm, invRev_cons, invRev_singleton, mat_append, mat_singleton, mat_cons]
  simp only [Matrix.mul_assoc]

section Order

variable [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ}

/-- With positive cycles in both factors, the terms with `|h| ≥ r₁ r₂` vanish. -/
theorem cancelTerm_eq_zero (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) {h : Word ι}
    (hh : Fintype.card σ₁ * Fintype.card σ₂ ≤ h.length) : cancelTerm R₁ R₂ h = 0 := by
  ext i j
  by_contra hne
  rw [cancelTerm, Matrix.mul_apply] at hne
  obtain ⟨j', -, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hA := left_ne_zero_of_mul hj'
  have hN := right_ne_zero_of_mul hj'
  rw [Matrix.mul_apply] at hA
  obtain ⟨i', -, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  have hM := left_ne_zero_of_mul hi'
  have hw := pairWalk_of R₁ R₂ (R₁.walk_of_mat_ne_zero hM) (R₂.walk_of_mat_ne_zero hN)
  have := hw.length_lt (pairEdge_acyclic R₁ R₂ h₁ h₂)
  rw [Fintype.card_prod] at this
  omega

end Order

variable [Fintype ι] [DecidableEq ι]

/-- The iteration `C ↦ β c + ∑_ℓ M_ℓ C N_{ℓ⁻¹}`, started at zero. -/
def cancelIter : ℕ → Matrix σ₁ σ₂ K
  | 0 => 0
  | t + 1 => vecMulVec R₁.term R₂.start +
      ∑ ℓ, R₁.trans ℓ * cancelIter t * R₂.trans (letterInv ℓ)

/-- The cancellation matrix: the iteration after `r₁ r₂` steps. -/
def cancelMat : Matrix σ₁ σ₂ K := cancelIter R₁ R₂ (Fintype.card σ₁ * Fintype.card σ₂)

/-- The iterate at step `t` is the sum of the terms of the words of length less than `t`. -/
theorem cancelIter_eq (t : ℕ) : cancelIter R₁ R₂ t = ∑ h ∈ wordsLt t, cancelTerm R₁ R₂ h := by
  induction t with
  | zero => simp [cancelIter, wordsLt]
  | succ t ih =>
    rw [cancelIter, sum_wordsLt_succ, cancelTerm_nil, ih]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun h _ => (cancelTerm_cons R₁ R₂ ℓ h).symm

variable [LinearOrder ι] [WellFoundedLT ι] {a : ι → ℤ}

/-- With positive cycles in both factors, the iteration is stationary from step `r₁ r₂` on. -/
theorem cancelIter_stable (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) {t : ℕ}
    (ht : Fintype.card σ₁ * Fintype.card σ₂ ≤ t) : cancelIter R₁ R₂ t = cancelMat R₁ R₂ := by
  rw [cancelMat, cancelIter_eq, cancelIter_eq]
  symm
  refine Finset.sum_subset (wordsLt_mono ht) fun h _ hh => ?_
  rw [mem_wordsLt, not_lt] at hh
  exact cancelTerm_eq_zero R₁ R₂ h₁ h₂ hh

/-- The cancellation matrix is the finite sum `∑_h M_h β c N_{h⁻¹}`. -/
theorem cancelMat_eq_finsum (h₁ : R₁.PositiveCycles a) (h₂ : R₂.PositiveCycles a) :
    cancelMat R₁ R₂ = ∑ᶠ h, cancelTerm R₁ R₂ h := by
  rw [cancelMat, cancelIter_eq, finsum_eq_sum_of_support_subset]
  intro h hh
  rw [Finset.mem_coe, mem_wordsLt]
  by_contra hlt
  exact hh (cancelTerm_eq_zero R₁ R₂ h₁ h₂ (not_lt.mp hlt))

end LinRep

end SkewFields
