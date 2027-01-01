module

public import SchubertCounting.Paper.CountingFPCanonWordOrd
public import SchubertCounting.Paper.CountingFPCanonRow

/-!
# Reading and writing linear representation codes

The product and inverse algorithms read individual entries or construct new representations
from arrays of entries. A canonical representation becomes an ordinary representation code
by removing its list of state words.
-/

@[expose] public section

namespace Counting
namespace CanonFP

open SkewFields FPLinearAlgebra LinearProgramming Complexity SkewFP

/-- Delete the word slots of a canonical code. -/
def repSFromCanon (g R : ℕ) (s : List Bool) : List Bool :=
  s.take (R + 1) ++ s.drop (startOff g R)

/-- Removing the word slots gives the code of the underlying representation. -/
theorem repSFromCanon_code {F : FieldCode} {z : List Bool} {g R : ℕ}
    (X : CanonData (Fin g × Bool) (F.K z)) (h : X.dim ≤ R) :
    repSFromCanon g R (canonCode F z g R X) = repCode F z g R X.rep := by
  unfold repSFromCanon canonCode repCode
  simp only [List.append_assoc]
  rw [List.take_left' (length_ucode (by omega))]
  rw [drop_append_two (by rw [length_ucode (by omega),
    length_flatMap_range_const _ _ _ fun _ => length_wordCode _ _ _, startOff])]

/-- Removing the list of state words is polynomial-time. -/
theorem repSFromCanon_FP {G R : List Bool → ℕ} {S : List Bool → List Bool}
    (hG : UnaryFn G) (hR : UnaryFn R) (hS : S ∈ FP) :
    (fun q => repSFromCanon (G q) (R q) (S q)) ∈ FP := by
  have h1 := hR.add (UnaryFn.const 1)
  have h2 := hR.mul (hR.mul (((UnaryFn.const 2).mul hG).add (UnaryFn.const 1)))
  exact Cobham.appendFn_mem_FP (take_mem_FP hS h1) (drop_mem_FP hS (h1.add h2))

/-- The entry of the start row at a state of a representation. -/
theorem stE_repCode_fin {F : FieldCode} {z : List Bool} {g R d : ℕ}
    (P : LinRep (F.K z) (Fin g × Bool) (Fin d)) (h : d ≤ R) (i : Fin d) :
    stE F z (repCode F z g R P) R i = F.enc z (P.start i) := by
  rw [stE_repCode P h (i.isLt.trans_le h), padVec, dite_eq_left i.isLt]

/-- The transition entry at two states of a representation. -/
theorem trE_repCode_fin {F : FieldCode} {z : List Bool} {g R d : ℕ}
    (P : LinRep (F.K z) (Fin g × Bool) (Fin d)) (h : d ≤ R) (l : Fin g × Bool) (i j : Fin d) :
    trE F z (repCode F z g R P) R (letIdx l) i j = F.enc z (P.trans l i j) := by
  rw [trE_repCode P h (letIdx_lt l) (i.isLt.trans_le h) (j.isLt.trans_le h),
    padTrans, dite_eq_left (letIdx_lt l), letOf_letIdx, padMat,
    dite_eq_left ⟨i.isLt, j.isLt⟩]

/-- The terminal entry at a state of a representation. -/
theorem tmE_repCode_fin {F : FieldCode} {z : List Bool} {g R d : ℕ}
    (P : LinRep (F.K z) (Fin g × Bool) (Fin d)) (h : d ≤ R) (i : Fin d) :
    tmE F z (repCode F z g R P) g R i = F.enc z (P.term i) := by
  rw [tmE_repCode P h (i.isLt.trans_le h), padVec, dite_eq_left i.isLt]

/-- A sum over states, identified by the values inside the unary range. -/
theorem sumC_fin (F : FieldCode) (z : List Bool) {n : ℕ} {c : ℕ → List Bool} {v : Fin n → F.K z}
    (h : ∀ i : Fin n, c i = F.enc z (v i)) : F.sumC z c n = F.enc z (∑ i, v i) := by
  rw [F.sumC_enc z (h := padVec v) (fun i hi => h ⟨i, hi⟩ |>.trans
    (congrArg (F.enc z) (show padVec v i = v ⟨i, hi⟩ from dite_eq_left hi)).symm)]
  rw [← Fin.sum_univ_eq_sum_range]
  exact congrArg (F.enc z) (Finset.sum_congr rfl fun i _ => by simp [padVec, i.isLt])

/-- The signed alphabet is numbered by the letter index. -/
def letterNum (g : ℕ) : (Fin g × Bool) ≃ Fin (2 * g) where
  toFun l := ⟨letIdx l, letIdx_lt l⟩
  invFun i := letOf i i.isLt
  left_inv := letOf_letIdx
  right_inv i := Fin.ext (letIdx_letOf i.isLt)

/-- Number of the inverse of letter number `l`, with numbers starting at zero. -/
def invLetterNum (l : ℕ) : ℕ := invSlot (l + 1) - 1

/-- Letter inversion on codes agrees with letter inversion in the alphabet. -/
theorem invLetterNum_letIdx {g : ℕ} (l : Fin g × Bool) :
    invLetterNum (letIdx l) = letIdx (letterInv l) := by
  rw [invLetterNum, invSlot_letIdx, Nat.add_sub_cancel]

/-- Taking the inverse letter number is polynomial-time. -/
theorem invLetterNum_unary {I : List Bool → ℕ} (hI : UnaryFn I) :
    UnaryFn fun q => invLetterNum (I q) := by
  have h := hI.add (UnaryFn.const 1)
  exact (UnaryFn.ite (FPPred.eq (h.mod (UnaryFn.const 2)) (UnaryFn.const 0))
    (h.sub (UnaryFn.const 1)) (h.add (UnaryFn.const 1))).sub (UnaryFn.const 1)

/-- Assemble the code of a representation with dimension `d` from its padded entries. -/
def repFromEntries (g R d : ℕ) (st : ℕ → List Bool) (tr : ℕ → ℕ → ℕ → List Bool)
    (tm : ℕ → List Bool) : List Bool :=
  ucode (R + 1) d ++ (List.range R).flatMap st ++
    (List.range (2 * g * (R * R))).flatMap
      (fun t => tr (t / (R * R)) (t % (R * R) / R) (t % (R * R) % R)) ++
    (List.range R).flatMap tm

/-- Entrywise-correct arrays give the declared representation code. -/
theorem repFromEntries_eq {F : FieldCode} {z : List Bool} {g R d : ℕ}
    (P : LinRep (F.K z) (Fin g × Bool) (Fin d))
    {st tm : ℕ → List Bool} {tr : ℕ → ℕ → ℕ → List Bool}
    (hs : ∀ i < R, st i = F.enc z (padVec P.start i))
    (ht : ∀ l i j, l < 2 * g → i < R → j < R → tr l i j = F.enc z (padTrans P.trans l i j))
    (hm : ∀ i < R, tm i = F.enc z (padVec P.term i)) :
    repFromEntries g R d st tr tm = repCode F z g R P := by
  have hst : (List.range R).flatMap st = F.vecEnc z (padVec P.start) R :=
    List.flatMap_congr fun i hi => hs i (List.mem_range.1 hi)
  have htm : (List.range R).flatMap tm = F.vecEnc z (padVec P.term) R :=
    List.flatMap_congr fun i hi => hm i (List.mem_range.1 hi)
  unfold repFromEntries repCode transCode
  rw [hst, htm]
  congr 2
  refine List.flatMap_congr fun t ht' => ?_
  have hx := List.mem_range.1 ht'
  have hR : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · simp [h] at hx
    · exact h
  have hRR : 0 < R * R := Nat.mul_pos hR hR
  exact ht _ _ _ ((Nat.div_lt_iff_lt_mul hRR).2 hx)
    ((Nat.div_lt_iff_lt_mul hR).2 (Nat.mod_lt _ hRR)) (Nat.mod_lt _ hR)

/-- Assembling a representation code from entries is polynomial-time. -/
theorem repFromEntries_FP {G R D : List Bool → ℕ} {st tm : List Bool → ℕ → List Bool}
    {tr : List Bool → ℕ → ℕ → ℕ → List Bool}
    (hG : UnaryFn G) (hR : UnaryFn R) (hD : UnaryFn D)
    (hst : (fun q => st (pairFst q) (pairSnd q).length) ∈ FP)
    (htr : (fun q => tr (pairFst q) ((pairSnd q).length / (R (pairFst q) * R (pairFst q)))
      ((pairSnd q).length % (R (pairFst q) * R (pairFst q)) / R (pairFst q))
      ((pairSnd q).length % (R (pairFst q) * R (pairFst q)) % R (pairFst q))) ∈ FP)
    (htm : (fun q => tm (pairFst q) (pairSnd q).length) ∈ FP) :
    (fun q => repFromEntries (G q) (R q) (D q) (st q) (tr q) (tm q)) ∈ FP :=
  Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP (ucode_FP (hR.add (UnaryFn.const 1)) hD)
        (flatMap_range_mem_FP' hR hst))
      (flatMap_range_mem_FP' (((UnaryFn.const 2).mul hG).mul (hR.mul hR)) htr))
    (flatMap_range_mem_FP' hR htm)

end CanonFP
end Counting
