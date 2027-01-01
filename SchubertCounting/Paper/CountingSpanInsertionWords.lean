module

public import SchubertCounting.Paper.CountingSpanInsertionBlock
public import SchubertCounting.Paper.CountingSpanInsertionLeading
public import Mathlib.Data.List.GetD

/-! # The full insertion product as a word with all swaps omitted -/

@[expose] public section

namespace Counting

open Matrix

variable {n : ℕ} {K : Type*} [DivisionRing K]

/-- The lower shears along a word, with one given coefficient per letter. -/
def insertionWordProduct (w : List (Fin (n - 1))) (q : List K) : Matrix (Fin n) (Fin n) K :=
  (List.zipWith (fun i a => shear (letterRight i) (letterLeft i) a) w q).prod

/-- The word product splits into products of matching prefixes and suffixes. -/
theorem insertionWordProduct_append {w : List (Fin (n - 1))} {q : List K}
    (h : w.length = q.length) (w' : List (Fin (n - 1))) (q' : List K) :
    insertionWordProduct (w ++ w') (q ++ q') =
      insertionWordProduct w q * insertionWordProduct w' q' := by
  unfold insertionWordProduct
  rw [List.zipWith_append h, List.prod_append]

/-- The product of a word with one omission at each letter gives these shears. -/
theorem deodharProd_all_stay {w : List (Fin (n - 1))} {q : List K}
    (h : w.length = q.length) :
    deodharProd (n := n) w (List.replicate w.length .stay) (fun i => q.getD i 0) =
      insertionWordProduct w q := by
  induction w generalizing q with
  | nil => rfl
  | cons i w ih =>
    cases q with
    | nil => simp at h
    | cons a q =>
      have h' : w.length = q.length := by simpa using h
      change shear _ _ a * deodharProd (n := n) w (List.replicate w.length .stay)
        (fun i => q.getD i 0) = shear _ _ a * insertionWordProduct w q
      rw [ih h']

/-- A list of nonzero coefficients gives exactly the corresponding nonzero omissions. -/
theorem deodharStayNonzero_all_stay (q : List K) (hq : ∀ x ∈ q, x ≠ 0) :
    DeodharStayNonzero (List.replicate q.length .stay) (fun i => q.getD i 0) := by
  induction q with
  | nil => trivial
  | cons a q ih =>
    refine ⟨hq a (List.mem_cons_self ..), ?_⟩
    simpa using ih (fun x hx => hq x (List.mem_cons_of_mem a hx))

/-- On a word of omissions the coefficients are read back in their original order. -/
theorem omissionCoeffs_all_stay (q : List K) :
    omissionCoeffs (List.replicate q.length .stay) (fun i => q.getD i 0) = q := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    change a :: omissionCoeffs (List.replicate q.length .stay) (fun i => q.getD i 0) = a :: q
    rw [ih]

/-- The insertion word for the reversing permutation uses the full descending block at each row. -/
theorem insertionBlock_rev (j : Fin n) :
    insertionBlock Fin.revPerm j = descBlock j j.val le_rfl := by
  have hz : (Finset.univ.filter
      (fun y : Fin n => y.val < j.val ∧ Fin.revPerm.symm y < Fin.revPerm.symm j)) = ∅ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact fun h => (not_lt_of_gt (show y < j from h.1)) h.2
  have h0 : insertPos Fin.revPerm j = 0 := by rw [insertPos, hz, Finset.card_empty]
  simp only [insertionBlock, h0, Nat.sub_zero]

/-- Insertion blocks from the leading square keep their original indices in the larger matrix. -/
theorem insertionWordUpTo_rev_cast (k : ℕ) (hk : k ≤ n) :
    (insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin n)) k).map (Fin.castLE (Nat.sub_le n 1)) =
      insertionWordUpTo (Fin.revPerm : Equiv.Perm (Fin (n + 1))) k := by
  induction k with
  | zero => simp [insertionWordUpTo]
  | succ k ih =>
    rw [insertionWordUpTo_succ _ k (by omega), insertionWordUpTo_succ _ k (by omega),
      List.map_append, ih (by omega), insertionBlock_rev, insertionBlock_rev]
    simp only [descBlock, List.map_ofFn]
    rfl

/-- The reversing word is the leading reversing word followed by the last descending block. -/
theorem insertionWord_rev_succ :
    (insertionWord (Fin.revPerm : Equiv.Perm (Fin (n + 1))) : List (Fin n)) =
      List.append
        ((insertionWord (Fin.revPerm : Equiv.Perm (Fin n))).map (Fin.castLE (Nat.sub_le n 1)))
        (descBlock (Fin.last n) n le_rfl) := by
  unfold insertionWord
  rw [insertionWordUpTo_succ _ n (Nat.lt_succ_self n), ← insertionWordUpTo_rev_cast n le_rfl,
    insertionBlock_rev]
  rfl

/-- Embedding the leading square preserves the value of a word of lower shears. -/
theorem insertionWordProduct_cast (w : List (Fin (n - 1))) (q : List K) :
    insertionWordProduct (n := n + 1) (w.map (Fin.castLE (Nat.sub_le n 1))) q =
      insertionExtendLeading (insertionWordProduct w q) := by
  induction w generalizing q with
  | nil => simp [insertionWordProduct, insertionExtendLeading_one]
  | cons i w ih =>
    cases q with
    | nil => simp [insertionWordProduct, insertionExtendLeading_one]
    | cons a q =>
      simp only [List.map_cons, insertionWordProduct, List.zipWith_cons_cons, List.prod_cons,
        insertionExtendLeading_mul, insertionExtendLeading_shear]
      rw [show (letterRight i).castSucc =
          letterRight (n := n + 1) (Fin.castLE (Nat.sub_le n 1) i) from rfl,
        show (letterLeft i).castSucc =
          letterLeft (n := n + 1) (Fin.castLE (Nat.sub_le n 1) i) from rfl]
      change _ * insertionWordProduct (n := n + 1) (w.map (Fin.castLE (Nat.sub_le n 1))) q =
        _ * insertionExtendLeading (insertionWordProduct w q)
      rw [ih q]

/-- The coefficients for the full descending block, read from right to left in its row. -/
def fullInsertionCoeffs (q : Fin n → K) (k : ℕ) (hk : k ≤ n) : List K :=
  List.ofFn (fun j : Fin k => q (Fin.castLE hk j.rev))

/-- The full insertion block is the product along its descending word with these coefficients. -/
theorem insertionWordProduct_fullBlock (q : Fin n → K) (k : ℕ) (hk : k ≤ n) :
    insertionWordProduct (n := n + 1) (descBlock ⟨k, Nat.lt_succ_of_le hk⟩ k le_rfl)
      (fullInsertionCoeffs q k hk) = (fullInsertionBlock q k hk).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hw : descBlock (n := n + 1) ⟨k + 1, Nat.lt_succ_of_le hk⟩ (k + 1) le_rfl =
        ⟨k, hk⟩ :: descBlock ⟨k, by omega⟩ k le_rfl := by
      simp only [descBlock, List.ofFn_succ, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero]
      congr 1
      congr 1
      funext i
      apply Fin.ext
      simp only [Fin.val_succ]
      omega
    have hq : fullInsertionCoeffs q (k + 1) hk =
        q ⟨k, hk⟩ :: fullInsertionCoeffs q k (Nat.le_of_succ_le hk) := by
      simp only [fullInsertionCoeffs, List.ofFn_succ]
      congr 1
      congr 1
      funext i
      congr 1
      apply Fin.ext
      simp only [Fin.val_castLE, Fin.val_rev, Fin.val_succ]
      omega
    rw [hw, hq]
    change shear _ _ (q ⟨k, hk⟩) *
      insertionWordProduct (n := n + 1) (descBlock ⟨k, by omega⟩ k le_rfl)
        (fullInsertionCoeffs q k (Nat.le_of_succ_le hk)) = _
    rw [ih (Nat.le_of_succ_le hk)]
    rfl

end Counting
