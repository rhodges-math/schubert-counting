
module

public import SchubertCounting.Paper.CountingFixedJoinWindowCode
public import SchubertCounting.LinearProgramming.Words.Add

/-! # Packed coefficient tables and the order update -/

@[expose] public section

namespace Counting.FixedJoin

open Complexity FPLinearAlgebra LinearProgramming Matrix

variable (F : FieldCode)

/-- A fixed-size slot for one coefficient window. -/
def coeffTableWidth (z : List Bool) (m n N : ℕ) : ℕ := (m * N) * n * F.w z

/-- Read a whole window from its slot in the packed table. -/
def coeffTableSlotS (z X : List Bool) (m n N p : ℕ) : List Bool :=
  blockOf (coeffTableWidth F z m n N) X p

/-- Double each stored window, keeping the table point order. -/
def doubleCoeffTablesS (z X : List Bool) (m n N points : ℕ) : List Bool :=
  (List.range points).flatMap fun p =>
    doubleCoeffWindowS F z (coeffTableSlotS F z X m n N p) m n N

/-- Drop the same leading indices from all stored windows. -/
def dropCoeffTablesS (z X : List Bool) (m n N M points d : ℕ) : List Bool :=
  (List.range points).flatMap fun p =>
    dropCoeffWindowS F z (coeffTableSlotS F z X m n N p) m n N M d

/-- Scan the base slot, update the signed order word, and normalize every window. -/
def normalizeCoeffTablesS (z X A : List Bool) (m n N M points base b correction : ℕ) : List Bool :=
  let d := coeffWindowLeadS F z (coeffTableSlotS F z X m n N base) m n N
  let U := A.length
  if d < N then
    [true] ++ (wadd (wsub (wadd A (word U d)) (word U (2 * (b : ℤ)))) (word U correction)) ++
      dropCoeffTablesS F z X m n N M points d
  else [false]

section Complexity

variable {Z X A : List Bool → List Bool} {m n N M P I B C D : List Bool → ℕ}

/-- Reading a window slot takes polynomial time. -/
theorem coeffTableSlotS_FP (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N) (hI : UnaryFn I) :
    (fun q => coeffTableSlotS F (Z q) (X q) (m q) (n q) (N q) (I q)) ∈ FP :=
  blockOf_mem_FP (((hm.mul hN).mul hn).mul (F.w_unary.comp hZ)) hX hI

/-- Doubling every stored window takes polynomial time. -/
theorem doubleCoeffTablesS_FP (hZ : Z ∈ FP) (hX : X ∈ FP)
    (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N) (hp : UnaryFn P) :
    (fun q => doubleCoeffTablesS F (Z q) (X q) (m q) (n q) (N q) (P q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hx := mem_FP_comp pairFst_mem_FP hX
  have hs := coeffTableSlotS_FP F hz hx hm.lift hn.lift hN.lift UnaryFn.idx
  exact flatMap_range_mem_FP' hp (doubleCoeffWindowS_FP F hz hs hm.lift hn.lift hN.lift)

/-- Dropping leading indices from every stored window takes polynomial time. -/
theorem dropCoeffTablesS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hm : UnaryFn m) (hn : UnaryFn n)
    (hN : UnaryFn N) (hM : UnaryFn M) (hp : UnaryFn P) (hd : UnaryFn D) :
    (fun q => dropCoeffTablesS F (Z q) (X q) (m q) (n q) (N q) (M q) (P q) (D q)) ∈ FP := by
  have hz := mem_FP_comp pairFst_mem_FP hZ
  have hx := mem_FP_comp pairFst_mem_FP hX
  have hs := coeffTableSlotS_FP F hz hx hm.lift hn.lift hN.lift UnaryFn.idx
  exact flatMap_range_mem_FP' hp
      (dropCoeffWindowS_FP F hz hs hm.lift hn.lift hN.lift hM.lift hd.lift)

/-- Normalizing the stored windows takes polynomial time. -/
theorem normalizeCoeffTablesS_FP (hZ : Z ∈ FP) (hX : X ∈ FP) (hA : A ∈ FP)
    (hm : UnaryFn m) (hn : UnaryFn n) (hN : UnaryFn N) (hM : UnaryFn M)
    (hp : UnaryFn P) (hi : UnaryFn I) (hb : UnaryFn B) (hc : UnaryFn C) :
    (fun q => normalizeCoeffTablesS F (Z q) (X q) (A q) (m q) (n q)
      (N q) (M q) (P q) (I q) (B q) (C q)) ∈ FP := by
  have hs := coeffTableSlotS_FP F hZ hX hm hn hN hi
  have hd := coeffWindowLeadS_unary F hZ hs hm hn hN
  have hU := UnaryFn.length hA
  have hShift : WordFn (fun q => (A q).length) fun q => 2 * (B q : ℤ) :=
    (WordFn.ofNat hU ((UnaryFn.const 2).mul hb)).of_eq fun q => by push_cast; rfl
  have hOrder := wadd_mem_FP
    (wsub_mem_FP (wadd_mem_FP hA (WordFn.ofNat hU hd)) hShift) (WordFn.ofNat hU hc)
  have hTables := dropCoeffTablesS_FP F hZ hX hm hn hN hM hp hd
  exact FPPred.ite_mem_FP (FPPred.lt hd hN)
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hOrder) hTables)
    (constFn_mem_FP [false])

end Complexity

section Correctness

variable {z : List Bool} {m n N M P : ℕ}

/-- Pack the normalized windows into fixed-width slots. -/
def coeffTablesCode (S : Fin P → Matrix (Fin m × Fin N) (Fin n) (F.K z)) : List Bool :=
  (List.range P).flatMap fun p =>
    if hp : p < P then coeffWindowCode F (S ⟨p, hp⟩) else
      List.replicate (coeffTableWidth F z m n N) false

/-- A window code has the fixed slot width. -/
theorem coeffWindowCode_length (S : Matrix (Fin m × Fin N) (Fin n) (F.K z)) :
    (coeffWindowCode F S).length = coeffTableWidth F z m n N := by
  simp [coeffWindowCode, congruenceMatrixCode, coeffTableWidth]

/-- The slot `p` of the packed table is the code of window `p`. -/
theorem coeffTableSlotS_enc (S : Fin P → Matrix (Fin m × Fin N) (Fin n) (F.K z)) (p : Fin P) :
    coeffTableSlotS F z (coeffTablesCode F S) m n N p.val = coeffWindowCode F (S p) := by
  unfold coeffTableSlotS coeffTablesCode
  rw [blockOf_flatMap _ _ _ p.isLt]
  · rw [dite_eq_left p.isLt]
  · intro i
    split_ifs
    · exact coeffWindowCode_length F _
    · exact List.length_replicate

/-- Doubling on codes doubles each window. -/
theorem doubleCoeffTablesS_enc (S : Fin P → Matrix (Fin m × Fin N) (Fin n) (F.K z)) :
    doubleCoeffTablesS F z (coeffTablesCode F S) m n N P =
      coeffTablesCode F (fun p => doubleCoeffWindow (S p)) := by
  unfold doubleCoeffTablesS
  conv_rhs => unfold coeffTablesCode
  refine List.flatMap_congr fun p hp => ?_
  have hx := List.mem_range.mp hp
  rw [dite_eq_left hx, coeffTableSlotS_enc F S ⟨p, hx⟩, doubleCoeffWindowS_enc]

/-- Dropping on codes drops the leading indices of each window. -/
theorem dropCoeffTablesS_enc (S : Fin P → Matrix (Fin m × Fin N) (Fin n) (F.K z)) (d : ℕ) :
    dropCoeffTablesS F z (coeffTablesCode F S) m n N M P d =
      coeffTablesCode F (fun p => dropCoeffWindow (M := M) d (S p)) := by
  unfold dropCoeffTablesS
  conv_rhs => unfold coeffTablesCode
  refine List.flatMap_congr fun p hp => ?_
  have hx := List.mem_range.mp hp
  rw [dite_eq_left hx, coeffTableSlotS_enc F S ⟨p, hx⟩, dropCoeffWindowS_enc]

end Correctness

end Counting.FixedJoin
