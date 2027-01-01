module

public import SchubertCounting.Paper.CountingFPImpApply
public import SchubertCounting.Paper.CountingFPCanonWord

/-!
# Codes for the chain matrices

Directions are letters indexed by the position of their matrix unit. Each chain is a word
code in the order of application, and the reading maps use one slot per chain.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open SkewFields Matrix Module FPLinearAlgebra Complexity LinearProgramming SkewFP CanonFP

/-- A matrix-unit direction of a substitution of size `h` with `e` coefficient matrices. -/
abbrev Direction (e h : ℕ) := Fin e × Fin h × Fin h

/-- The row-major index of a direction. -/
def impDirEquiv (e h : ℕ) : Direction e h ≃ Fin (e * (h * h)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

/-- The letter code for a direction. -/
def dirLetter {e h : ℕ} (d : Direction e h) : Fin (e * (h * h)) × Bool :=
  (impDirEquiv e h d, true)

/-- The slot value for a direction given its row-major coordinates. -/
def dirDigit (h f a b : ℕ) : ℕ := 2 * (f * (h * h) + (a * h + b)) + 1

/-- The slot value of a direction's letter. -/
theorem letIdx_dirLetter {e h : ℕ} (d : Direction e h) :
    letIdx (dirLetter d) + 1 = dirDigit h d.1 d.2.1 d.2.2 := by
  simp [dirLetter, letIdx, impDirEquiv, finProdFinEquiv, dirDigit, Nat.mul_comm, Nat.add_comm]

/-- Equal slot values identify the same direction. -/
theorem dirDigit_eq_iff {e h : ℕ} (d d' : Direction e h) :
    dirDigit h d.1 d.2.1 d.2.2 = dirDigit h d'.1 d'.2.1 d'.2.2 ↔ d = d' := by
  rw [← letIdx_dirLetter, ← letIdx_dirLetter]
  simp only [letIdx, dirLetter, ite_true, Nat.add_zero]
  refine ⟨fun he => (impDirEquiv e h).injective (Fin.ext (by omega)), fun he => by rw [he]⟩

/-- The directions of a chain in the order of application. -/
def chainWord {e h : ℕ} (js : List (Direction e h)) : List (Fin (e * (h * h)) × Bool) :=
  js.reverse.map dirLetter

/-- Extending a chain appends one letter to its word. -/
theorem chainWord_cons {e h : ℕ} (j : Direction e h) (js : List (Direction e h)) :
    chainWord (j :: js) = chainWord js ++ [dirLetter j] := by
  simp [chainWord]

/-- The words for the chain rows, stored at a common slot width. -/
def chainRowsCode {e h : ℕ} (N : ℕ) (Ls : List (List (Direction e h) × Option (Direction e h))) :
    List Bool :=
  listCode (e * (h * h)) N (Ls.map fun l => chainWord l.1)

/-- A reading map's slot value is zero for the current substitution, or a direction's digit. -/
def chainTagVal {e h : ℕ} (o : Option (Direction e h)) : ℕ :=
  o.elim 0 fun d => letIdx (dirLetter d) + 1

/-- The codes of the reading maps, one slot per chain. -/
def chainTagsCode {e h : ℕ} (N : ℕ) (Ls : List (List (Direction e h) × Option (Direction e h))) :
    List Bool :=
  (List.range N).flatMap fun i =>
    ucode (2 * (e * (h * h)) + 1) (chainTagVal (Ls[i]?.bind Prod.snd))

variable {e h N : ℕ} (Ls : List (List (Direction e h) × Option (Direction e h)))

/-- Reading a chain word from its row code. -/
theorem wordAt_chainRowsCode (hLs : Ls.length ≤ N) (i : Fin Ls.length) :
    wordAt (e * (h * h)) N (chainRowsCode N Ls) i =
      wordCode (e * (h * h)) N (chainWord (Ls.get i).1) := by
  unfold chainRowsCode
  rw [wordAt_listCode _ (by simpa using hLs) (i.2.trans_le hLs)]
  simp [List.getD_eq_getElem?_getD, List.get_eq_getElem]

/-- Reading the length of a chain from its row code. -/
theorem wlenS_chainRowsCode (hLs : Ls.length ≤ N) (i : Fin Ls.length)
    (hi : (Ls.get i).1.length ≤ N) :
    wlenS (e * (h * h)) N (wordAt (e * (h * h)) N (chainRowsCode N Ls) i) =
      (Ls.get i).1.length := by
  rw [wordAt_chainRowsCode Ls hLs i, wlenS_wordCode _ (by simpa [chainWord] using hi)]
  simp [chainWord]

/-- Reading a chain's direction from its row code. -/
theorem slotS_chainRowsCode (hLs : Ls.length ≤ N) (i : Fin Ls.length) {p : ℕ} (hp : p < N) :
    slotS (e * (h * h)) (wordAt (e * (h * h)) N (chainRowsCode N Ls) i) p =
      chainTagVal ((Ls.get i).1.reverse[p]?) := by
  rw [wordAt_chainRowsCode Ls hLs i, slotS_wordCode _ hp]
  unfold slotVal chainWord chainTagVal
  rw [List.getElem?_map]
  cases (Ls.get i).1.reverse[p]? <;> rfl

/-- Reading a chain's terminal map from its tag code. -/
theorem slotS_chainTagsCode (hLs : Ls.length ≤ N) (i : Fin Ls.length) :
    slotS (e * (h * h)) (chainTagsCode N Ls) i = chainTagVal (Ls.get i).2 := by
  unfold slotS chainTagsCode
  have htag (j : ℕ) : chainTagVal (Ls[j]?.bind Prod.snd) ≤ 2 * (e * (h * h)) + 1 := by
    unfold chainTagVal
    cases Ls[j]?.bind Prod.snd with
    | none => simp
    | some d =>
      simp only [Option.elim_some]
      have := letIdx_lt (dirLetter d)
      omega
  rw [blockOf_flatMap (fun j => length_ucode (htag j)) N i (i.2.trans_le hLs),
    uval_ucode _ _, List.getElem?_eq_getElem i.2, Option.bind_some, List.get_eq_getElem]

/-- The number of a slot, with zero reserved for the reading slot. -/
def impSlotNum {r N : ℕ} : Option (Fin r × Fin N) → ℕ
  | none => 0
  | some (i, j) => i.val * N + j.val + 1

/-- The row-major value of each slot and second-tensor coordinate. -/
theorem impSlotEquiv_val {r N h : ℕ} (u : Option (Fin r × Fin N)) (a : Fin h) :
    (impSlotEquiv r N h (u, a)).val = impSlotNum u * h + a := by
  rcases u with _ | ⟨i, j⟩
  · simp [impSlotEquiv, impSlotNum, finProdFinEquiv]
  · simp [impSlotEquiv, impSlotNum, finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

/-- Division and remainder recover the slot number and second-tensor coordinate. -/
theorem impSlotEquiv_div_mod {r N h : ℕ} (u : Option (Fin r × Fin N)) (a : Fin h) :
    (impSlotEquiv r N h (u, a)).val / h = impSlotNum u ∧
      (impSlotEquiv r N h (u, a)).val % h = a := by
  rw [impSlotEquiv_val]
  exact FieldCode.div_mod_pos a.2

end FPNormRank

end Counting
