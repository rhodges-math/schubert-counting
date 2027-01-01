module

public import SchubertCounting.Paper.CountingChartsLevel

/-!
# From a shorter product to the next insertion (recovery of the chart parameters)

Let `G` be the product of the factors of Construction 2.22 for the letters inserted before `m + 1`,
so `G` is the identity beyond position `m`, and let `L` be the factors of the insertion block
`s_m ⋯ s_i` of `m + 1`. A prefix of length `l ≤ i` is unchanged by `L`. For `i < l ≤ m + 1` the
prefix of length `l + 1` of `G L` spans the prefix of length `l` of `G` and one column with
invertible block in row `m + 1`, while the prefix of `G` vanishes in that row. A prefix solve there
is therefore a full prefix solve with the last row adjoined to the chosen rows
(`observation_liftObs`).
-/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q] {n : ℕ}

/-- The inverse of the product of the factors of Construction 2.22: the inverse factors in reverse
order. -/
def factorInv : List (Fin (n - 1)) → List Bool → (ℕ → Q) → Matrix (Fin n) (Fin n) Q
  | [], _, _ => 1
  | _ :: _, [], _ => 1
  | i :: word, true :: choices, q => factorInv word choices q * permBlock (adjSwap i)
  | i :: word, false :: choices, q =>
      factorInv word choices (fun j => q (j + 1)) * shear (letterRight i) (letterLeft i) (-(q 0))

/-- `factorInv` is a two-sided inverse of `factorProd`. -/
theorem factorProd_mul_factorInv (word : List (Fin (n - 1))) (cs : List Bool) (q : ℕ → Q) :
    factorProd word cs q * factorInv word cs q = 1 ∧
      factorInv word cs q * factorProd word cs q = 1 := by
  induction word generalizing cs q with
  | nil => simp [factorProd, factorInv]
  | cons i word ih =>
    cases cs with
    | nil => simp [factorProd, factorInv]
    | cons b cs =>
      have hne : letterRight i ≠ letterLeft i := (letterLeft_ne_letterRight i).symm
      cases b
      · obtain ⟨h1, h2⟩ := ih cs fun j => q (j + 1)
        simp only [factorProd, factorInv]
        constructor
        · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (factorProd _ _ _), h1, Matrix.one_mul,
            shear_mul_shear hne, add_neg_cancel, shear_zero]
        · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (shear _ _ _), shear_mul_shear hne,
            neg_add_cancel, shear_zero, Matrix.one_mul, h2]
      · obtain ⟨h1, h2⟩ := ih cs q
        simp only [factorProd, factorInv]
        constructor
        · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (factorProd _ _ _), h1, Matrix.one_mul,
            permBlock_adjSwap_mul_self]
        · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (permBlock _), permBlock_adjSwap_mul_self,
            Matrix.one_mul, h2]

/-- The inverse factors along letters below `l` fix the positions above `l`. -/
theorem fixesOutside_factorInv (l : ℕ) (word : List (Fin (n - 1))) (cs : List Bool)
    (hw : ∀ i ∈ word, i.val < l) (q : ℕ → Q) : FixesOutside l (factorInv word cs q) := by
  induction word generalizing cs q with
  | nil => intro r c _; rfl
  | cons i word ih =>
    have hi : i.val < l := hw i (by simp)
    have hrest := fun cs q => ih cs (fun j hj => hw j (by simp [hj])) q
    have hne : ∀ r : Fin n, l < r.val → r ≠ letterLeft i ∧ r ≠ letterRight i := fun r hr =>
      ⟨fun h => by subst h; simp [letterLeft] at hr; omega,
        fun h => by subst h; simp [letterRight] at hr; omega⟩
    cases cs with
    | nil => intro r c _; rfl
    | cons b cs =>
      cases b
      · exact mul_apply_of_fixes (P := fun r : Fin n => l < r.val) (hrest cs _)
          (fun r c h => shear_apply_of_ne i _ r c (h.imp (hne r) (hne c)))
      · exact mul_apply_of_fixes (P := fun r : Fin n => l < r.val) (hrest cs _)
          (fun r c h => permBlock_adjSwap_apply_of_ne i r c (h.imp (hne r) (hne c)))

/-- The top left square of the positions `0, …, l`. -/
def topBlock (l : ℕ) (hl : l + 1 ≤ n) (M : Matrix (Fin n) (Fin n) Q) :
    Matrix (Fin (l + 1)) (Fin (l + 1)) Q :=
  M.submatrix (Fin.castLE hl) (Fin.castLE hl)

/-- The top left square of a product, when the left factor fixes the positions above `l`. -/
theorem topBlock_mul {l : ℕ} (hl : l + 1 ≤ n) {M : Matrix (Fin n) (Fin n) Q}
    (hM : FixesOutside l M) (N : Matrix (Fin n) (Fin n) Q) :
    topBlock l hl (M * N) = topBlock l hl M * topBlock l hl N := by
  ext r c
  simp only [topBlock, Matrix.submatrix_apply, Matrix.mul_apply]
  refine (Fintype.sum_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) _ _
    (fun x hx => ?_) (fun x => rfl)).symm
  have : l < x.val := by
    by_contra h
    exact hx ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
  rw [hM _ _ (Or.inr this), Matrix.one_apply_ne (Fin.ne_of_val_ne (by simp; omega)), zero_mul]

/-- The top left square of the product of the factors along letters below `l` is invertible. -/
theorem isUnit_topBlock_factorProd {l : ℕ} (hl : l + 1 ≤ n) (word : List (Fin (n - 1)))
    (cs : List Bool) (hw : ∀ i ∈ word, i.val < l) (q : ℕ → Q) :
    IsUnit (topBlock l hl (factorProd word cs q)) := by
  obtain ⟨h1, h2⟩ := factorProd_mul_factorInv word cs q
  have hone : topBlock l hl (1 : Matrix (Fin n) (Fin n) Q) = 1 := by
    ext r c
    simp [topBlock, Matrix.one_apply, Fin.ext_iff]
  refine ⟨⟨topBlock l hl (factorProd word cs q), topBlock l hl (factorInv word cs q), ?_, ?_⟩,
    rfl⟩
  · rw [← topBlock_mul hl (fixesOutside_factorProd l word cs hw q), h1, hone]
  · rw [← topBlock_mul hl (fixesOutside_factorInv l word cs hw q), h2, hone]

end Counting
