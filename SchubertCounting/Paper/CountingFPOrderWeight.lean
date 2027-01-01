module

public import SchubertCounting.Paper.CountingFPMagnusCost
public import SchubertCounting.Paper.CountingSkewLayers

/-!
# Primary values of canonical states

State words and terminal entries are read from the canonical code. The primary value of
the first state with a nonzero terminal entry gives the least value of the series.
-/

@[expose] public section

namespace Counting

namespace SkewFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity CanonFP

/-- A state word read from the code of a full canonical form. -/
theorem wordAt_canonCode {F : FieldCode} {z : List Bool} {g D : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (hX : X.dim ≤ D) (i : Fin X.dim) :
    wordAt g D (canonCode F z g D X) i = wordCode g D (X.words i) := by
  unfold wordAt canonCode
  simp only [List.append_assoc]
  rw [List.drop_left' (length_ucode (Nat.le_succ_of_le hX))]
  rw [blockOf_append_of_le _ _ _ _ (by
    rw [length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _]
    exact Nat.mul_le_mul_right _ (i.2.trans_le hX)),
    blockOf_flatMap (fun _ => length_wordCode _ _ _) D i (i.2.trans_le hX),
    padWord, dite_eq_left i.2]

/-- The primary value of a canonical state word, read on codes. -/
def canonWeightS (W g D : ℕ) (A code : List Bool) (i : ℕ) : List Bool :=
  wordWeightS W g D A (wordAt g D code i)

/-- The state word value on codes is its encoded primary value. -/
theorem canonWeightS_code {F : FieldCode} {z : List Bool} {W g D : ℕ}
    (a : Fin g → ℤ) (X : CanonData (Fin g × Bool) (F.K z)) (hX : X.dim ≤ D)
    (i : Fin X.dim) (hi : (X.words i).length ≤ D) :
    canonWeightS W g D (vecStr W (padVec a) g) (canonCode F z g D X) i =
      word W (wordPot a X.words i) := by
  rw [canonWeightS, wordAt_canonCode X hX, wordWeightS_code a _ hi, wordPot, rho_mk_eq_costSum]

/-- Reading the primary value of a canonical state is polynomial-time. -/
theorem canonWeightS_FP {W G D I : List Bool → ℕ} {A X : List Bool → List Bool}
    (hW : UnaryFn W) (hG : UnaryFn G) (hD : UnaryFn D) (hI : UnaryFn I)
    (hA : A ∈ FP) (hX : X ∈ FP) :
    (fun q => canonWeightS (W q) (G q) (D q) (A q) (X q) (I q)) ∈ FP :=
  wordWeightS_FP hW hG hD hA (wordAt_FP hG hD hX hI)

/-- The primary value of a signed letter of a given index. -/
def letterWeightS (W : ℕ) (A : List Bool) (l : ℕ) : List Bool :=
  let x := blockOf W A (l / 2)
  if l % 2 = 0 then x else wneg x

/-- The signed letter value on codes is its encoded primary value. -/
theorem letterWeightS_code {W g l : ℕ} (a : Fin g → ℤ) (hl : l < 2 * g) :
    letterWeightS W (vecStr W (padVec a) g) l =
      word W (rho a (FreeGroup.mk [letOf l hl])) := by
  have hi : l / 2 < g := by omega
  rw [letterWeightS]
  dsimp only
  rw [blockOf_vecStr hi, padVec, dite_eq_left hi, rho_mk_eq_costSum]
  by_cases h : l % 2 = 0 <;> simp [h, costSum, letOf, wneg_word]

/-- Reading the primary value of a signed letter is polynomial-time. -/
theorem letterWeightS_FP {W L : List Bool → ℕ} {A : List Bool → List Bool}
    (hW : UnaryFn W) (hL : UnaryFn L) (hA : A ∈ FP) :
    (fun q => letterWeightS (W q) (A q) (L q)) ∈ FP := by
  have hx := blockOf_mem_FP hW hA (hL.div (UnaryFn.const 2))
  exact FPPred.ite_mem_FP (FPPred.eq (hL.mod (UnaryFn.const 2)) (UnaryFn.const 0)) hx
    (wneg_mem_FP hx)

/-- The first nonzero terminal entry of a canonical code, or the dimension if none exists. -/
def firstTermS (F : FieldCode) (z code : List Bool) (g D : ℕ) : ℕ :=
  firstIdx (fun i => F.isZero z (entAt F z code (termOff F z g D) i) = false) (uval code)

private theorem nonzero_term_code {F : FieldCode} {z : List Bool} {g D : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (hX : X.dim ≤ D) (i : ℕ) (hi : i < X.dim) :
    F.isZero z (entAt F z (canonCode F z g D X) (termOff F z g D) i) = false ↔
      X.rep.term ⟨i, hi⟩ ≠ 0 := by
  rw [entAt_term X hX (hi.trans_le hX), padVec, dite_eq_left hi, F.isZero_enc,
    decide_eq_false_iff_not]

/-- When the first term exists, the coded search returns its index. -/
theorem firstTermS_some {F : FieldCode} {z : List Bool} {g D : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (hX : X.dim ≤ D) {j : Fin X.dim}
    (hj : firstTerm X.rep.term = some j) : firstTermS F z (canonCode F z g D X) g D = j := by
  rw [firstTerm] at hj
  split_ifs at hj with h
  rw [firstTermS, uval_canonCode X hX]
  cases hj
  refine firstIdx_eq_of (Fin.find _ h).2.le (fun i hi hne => ?_) (fun hi => ?_)
  · exact Fin.find_min h (j := ⟨i, hi.trans (Fin.find _ h).2⟩) hi
      ((nonzero_term_code X hX i (hi.trans (Fin.find _ h).2)).1 hne)
  · exact (nonzero_term_code X hX _ hi).2 (Fin.find_spec h)

/-- When all terminal entries vanish, the coded search returns the dimension. -/
theorem firstTermS_none {F : FieldCode} {z : List Bool} {g D : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (hX : X.dim ≤ D)
    (hj : firstTerm X.rep.term = none) : firstTermS F z (canonCode F z g D X) g D = X.dim := by
  rw [firstTerm] at hj
  split_ifs at hj with h
  rw [firstTermS, uval_canonCode X hX]
  exact firstIdx_eq_of le_rfl (fun i hi hne => h ⟨⟨i, hi⟩, (nonzero_term_code X hX i hi).1 hne⟩)
    (fun hi => absurd hi (lt_irrefl _))

/-- Finding the first nonzero terminal entry on codes is polynomial-time. -/
theorem firstTermS_unary {F : FieldCode} {Z X : List Bool → List Bool} {G D : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hG : UnaryFn G) (hD : UnaryFn D) :
    UnaryFn fun q => firstTermS F (Z q) (X q) (G q) (D q) := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have he := entAt_FP (F := F) hZ' (mem_FP_comp pairFst_mem_FP hX)
    (termOff_unary (F := F) hZ' (hG.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)) UnaryFn.idx
  unfold firstTermS
  refine UnaryFn.firstIdx_of_iff (uval_unary hX) (FPPred.of_flag (F.isZero_FP hZ' he)).not ?_
  intro q i _
  simp

end SkewFP

end Counting
