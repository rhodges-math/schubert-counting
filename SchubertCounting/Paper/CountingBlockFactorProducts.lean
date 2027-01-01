module

public import SchubertCounting.Paper.CountingBlockScanPrefix
public import SchubertCounting.Paper.CountingChartsStabilizer

/-! # Factoring chart products on consecutive blocks -/

@[expose] public section

namespace Counting

open Matrix

variable {Q : Type*} [Ring Q]

/-- Include a square matrix as the initial diagonal block, with the identity
on the remaining positions. -/
def prefixChartMatrix {m : ℕ} (n : ℕ) (A : Matrix (Fin m) (Fin m) Q) :
    Matrix (Fin (m + n)) (Fin (m + n)) Q :=
  (fromBlocks A 0 0 (1 : Matrix (Fin n) (Fin n) Q)).submatrix finSumFinEquiv.symm
    finSumFinEquiv.symm

/-- The block-diagonal inclusion `A ↦ diag(A, 1)` sends the identity to the identity. -/
@[simp] theorem prefixChartMatrix_one (m n : ℕ) :
    prefixChartMatrix n (1 : Matrix (Fin m) (Fin m) Q) = 1 := by
  rw [prefixChartMatrix, fromBlocks_one, submatrix_one_equiv]

/-- The block-diagonal inclusion `A ↦ diag(A, 1)` is multiplicative. -/
@[simp] theorem prefixChartMatrix_mul {m : ℕ} (n : ℕ) (A B : Matrix (Fin m) (Fin m) Q) :
    prefixChartMatrix n (A * B) = prefixChartMatrix n A * prefixChartMatrix n B := by
  simp [prefixChartMatrix, submatrix_mul_equiv, fromBlocks_multiply]

private theorem castBlockLetter_swap {m n : ℕ} (i : Fin (m - 1)) :
    adjSwap (castBlockLetter (n := n) i) = blockSumPerm (adjSwap i) (1 : Equiv.Perm (Fin n)) := by
  apply Equiv.ext
  intro j
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · rw [finSumFinEquiv_apply_left, blockSumPerm_left]
    have hi : Function.Injective (Fin.castAdd n : Fin m → Fin (m + n)) := fun _ _ h =>
      Fin.ext (congrArg (fun i : Fin (m + n) => i.val) h)
    exact (hi.map_swap (letterLeft i) (letterRight i) j).symm
  · rw [finSumFinEquiv_apply_right, blockSumPerm_right]
    change Equiv.swap (letterLeft (castBlockLetter (n := n) i))
      (letterRight (castBlockLetter (n := n) i)) (Fin.natAdd m j) = Fin.natAdd m j
    have hBound : i.val + 1 < m := by
      have hi := i.isLt
      omega
    apply Equiv.swap_apply_of_ne_of_ne
    · intro h
      have h₀ := congrArg Fin.val h
      change m + j.val = i.val at h₀
      omega
    · intro h
      have h₀ := congrArg Fin.val h
      change m + j.val = i.val + 1 at h₀
      omega

private theorem prefixChartMatrix_permBlock {m : ℕ} (n : ℕ) (p : Equiv.Perm (Fin m)) :
    prefixChartMatrix n (permBlock p : Matrix (Fin m) (Fin m) Q) =
      permBlock (blockSumPerm p (1 : Equiv.Perm (Fin n))) := by
  ext i j
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · simp [prefixChartMatrix, permBlock_apply]
  · have h : Fin.castAdd n i ≠ Fin.natAdd m j := by
      intro he
      have h₀ := congrArg (fun t : Fin (m + n) => t.val) he
      have hi := i.isLt
      change i.val = m + j.val at h₀
      omega
    simp [prefixChartMatrix, permBlock_apply, h]
  · have h : Fin.natAdd m i ≠ Fin.castAdd n (p j) := by
      intro he
      have h₀ := congrArg (fun t : Fin (m + n) => t.val) he
      have hj := (p j).isLt
      change m + i.val = (p j).val at h₀
      omega
    simp [prefixChartMatrix, permBlock_apply, h]
  · simp [prefixChartMatrix, permBlock_apply, Matrix.one_apply]

private theorem prefixChartMatrix_shear {m : ℕ} (n : ℕ) (r c : Fin m) (x : Q) :
    prefixChartMatrix n (shear r c x) = shear (Fin.castAdd n r) (Fin.castAdd n c) x := by
  ext i j
  obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
    obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j
  · simp [prefixChartMatrix, shear, Matrix.single_apply, Matrix.one_apply]
  · have h₁ : Fin.castAdd n i ≠ Fin.natAdd m j := by
      intro he
      have hi := i.isLt
      have hVal := congrArg (fun t : Fin (m + n) => t.val) he
      change i.val = m + j.val at hVal
      omega
    have h₂ : Fin.castAdd n c ≠ Fin.natAdd m j := by
      intro he
      have hc := c.isLt
      have hVal := congrArg (fun t : Fin (m + n) => t.val) he
      change c.val = m + j.val at hVal
      omega
    simp [prefixChartMatrix, shear, h₁, h₂]
  · have h₁ : Fin.natAdd m i ≠ Fin.castAdd n j := by
      intro he
      have hj := j.isLt
      have hVal := congrArg (fun t : Fin (m + n) => t.val) he
      change m + i.val = j.val at hVal
      omega
    have h₂ : Fin.castAdd n r ≠ Fin.natAdd m i := by
      intro he
      have hr := r.isLt
      have hVal := congrArg (fun t : Fin (m + n) => t.val) he
      change r.val = m + i.val at hVal
      omega
    simp [prefixChartMatrix, shear, h₁, h₂]
  · have h₂ : Fin.castAdd n r ≠ Fin.natAdd m i := by
      intro he
      have hr := r.isLt
      have hVal := congrArg (fun t : Fin (m + n) => t.val) he
      change r.val = m + i.val at hVal
      omega
    simp [prefixChartMatrix, shear, Matrix.one_apply, h₂]

/-- Factors read from prefix letters are the component factors in the initial diagonal block. -/
theorem factorProd_castBlockLetter {m n : ℕ} (word : List (Fin (m - 1)))
    (choices : List Bool) (q : ℕ → Q) :
    factorProd (word.map (castBlockLetter (n := n))) choices q =
      prefixChartMatrix n (factorProd word choices q) := by
  induction word generalizing choices q with
  | nil => simp [factorProd]
  | cons i word ih =>
    cases choices with
    | nil => simp [factorProd]
    | cons c choices =>
      cases c
      · have hL : letterLeft (castBlockLetter (n := n) i) = Fin.castAdd n (letterLeft i) := rfl
        have hR : letterRight (castBlockLetter (n := n) i) = Fin.castAdd n (letterRight i) := rfl
        simp only [List.map_cons, factorProd, ih, prefixChartMatrix_mul, prefixChartMatrix_shear,
          hL, hR]
      · simp only [List.map_cons, factorProd, ih, prefixChartMatrix_mul,
          prefixChartMatrix_permBlock, castBlockLetter_swap]

variable {n : ℕ}

/-- A word whose letters lie beyond a position fixes that position. -/
theorem wordPerm_preserves_prefix (r : ℕ) (word : List (Fin (n - 1)))
    (hWord : ∀ i ∈ word, r ≤ i.val) (j : Fin n) (hj : j.val < r) : wordPerm word j = j := by
  induction word with
  | nil => rfl
  | cons i word ih =>
    have hi := hWord i List.mem_cons_self
    have hL : j ≠ letterLeft i := fun h => by
      have he : j.val = i.val := congrArg Fin.val h
      omega
    have hR : j ≠ letterRight i := fun h => by
      have he : j.val = i.val + 1 := congrArg Fin.val h
      omega
    change adjSwap i (wordPerm word j) = j
    rw [ih (fun l h => hWord l (List.mem_cons_of_mem _ h)),
      adjSwap, Equiv.swap_apply_of_ne_of_ne hL hR]

/-- Selecting every letter gives the permutation matrix of the word. -/
theorem factorProd_all_selected (word : List (Fin (n - 1))) (q : ℕ → Q) :
    factorProd word (List.replicate word.length true) q = permBlock (wordPerm word) := by
  induction word with
  | nil => simp [factorProd, wordPerm, permBlock_one]
  | cons i word ih =>
    simp only [List.length_cons, List.replicate_succ, factorProd, ih, permBlock_mul]
    rfl

/-- A permutation matrix commutes with every factor in a chart word if it fixes
the endpoints of each letter. -/
theorem permBlock_mul_factorProd_comm (p : Equiv.Perm (Fin n)) (word : List (Fin (n - 1)))
    (choices : List Bool) (q : ℕ → Q)
    (hFix : ∀ i ∈ word, p (letterLeft i) = letterLeft i ∧ p (letterRight i) = letterRight i) :
    permBlock p * factorProd word choices q = factorProd word choices q * permBlock p := by
  induction word generalizing choices q with
  | nil => simp [factorProd]
  | cons i word ih =>
    obtain ⟨hl, hr⟩ := hFix i List.mem_cons_self
    have hTail (j) (hj : j ∈ word) := hFix j (List.mem_cons_of_mem _ hj)
    cases choices with
    | nil => simp [factorProd]
    | cons c choices =>
      cases c
      · simp only [factorProd, ← mul_assoc, permBlock_mul_shear, hl, hr]
        rw [mul_assoc, ih choices _ hTail, ← mul_assoc]
      · have hPerm : p * adjSwap i = adjSwap i * p := by
          apply Equiv.ext
          intro j
          change p (Equiv.swap (letterLeft i) (letterRight i) j) =
            Equiv.swap (letterLeft i) (letterRight i) (p j)
          simpa only [hl, hr] using p.injective.map_swap (letterLeft i) (letterRight i) j
        have hM : (permBlock p : Matrix (Fin n) (Fin n) Q) * permBlock (adjSwap i) =
            permBlock (adjSwap i) * permBlock p := by
          rw [permBlock_mul, permBlock_mul, hPerm]
        simp only [factorProd]
        rw [← mul_assoc, hM, mul_assoc, ih choices q hTail, ← mul_assoc]

end Counting
