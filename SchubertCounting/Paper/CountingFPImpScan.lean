module

public import SchubertCounting.Paper.CountingFPImpState

/-!
# Row-major scans of chain extensions

Scanning the pairs of retained chains and directions is a bounded search over a product
of two finite ranges.
-/

@[expose] public section

namespace Counting

namespace FPNormRank

open FPLinearAlgebra LinearProgramming SkewFP CanonFP

/-- The matrix-unit directions, in row-major order. -/
def impDirections (e h : ℕ) : List (Direction e h) := List.ofFn (impDirEquiv e h).symm

/-- Every direction occurs in the scan. -/
theorem mem_impDirections {e h : ℕ} (d : Direction e h) : d ∈ impDirections e h := by
  exact List.mem_ofFn.2 ⟨impDirEquiv e h d, Equiv.symm_apply_apply _ _⟩

/-- A retained-chain and direction pair in the row-major scan. -/
def impCandidate {e h : ℕ} (Rs : List (List (Direction e h)))
    (i : Fin (Rs.length * (e * (h * h)))) : List (Direction e h) × Direction e h :=
  let p := finProdFinEquiv.symm i
  (Rs.get p.1, (impDirEquiv e h).symm p.2)

/-- Division and remainder give the two coordinates of a scanned pair. -/
theorem impCandidate_mk {e h : ℕ} (Rs : List (List (Direction e h)))
    {i : ℕ} (hi : i < Rs.length * (e * (h * h))) :
    impCandidate Rs ⟨i, hi⟩ =
      (Rs.get ⟨i / (e * (h * h)), div_lt_of_lt_mul' hi⟩,
        (impDirEquiv e h).symm ⟨i % (e * (h * h)), mod_lt_of_lt_mul' hi⟩) := rfl

/-- The list scan orders the pairs in row-major order. -/
theorem impCandidates_ofFn {e h : ℕ} (Rs : List (List (Direction e h))) :
    (Rs.flatMap fun js => (impDirections e h).map fun j => (js, j)) =
      List.ofFn (impCandidate Rs) := by
  rw [List.ofFn_mul]
  change (Rs.map fun js => (impDirections e h).map fun j => (js, j)).flatten = _
  have he : (Rs.map fun js => (impDirections e h).map fun j => (js, j)) =
      List.ofFn (fun i : Fin Rs.length => (impDirections e h).map fun j => (Rs.get i, j)) := by
    conv_lhs => rw [← List.ofFn_get Rs]
    rw [List.map_ofFn]
    rfl
  rw [he]
  congr 1
  congr 1
  funext i
  rw [impDirections, List.map_ofFn]
  congr 1
  funext j
  rw [impCandidate_mk]
  have hd := FieldCode.div_mod_pos (a := i.val) j.2
  apply Prod.ext
  · exact congrArg Rs.get (Fin.ext hd.1).symm
  · exact congrArg (impDirEquiv e h).symm (Fin.ext hd.2).symm

/-- Translating a bounded list search to the first accepted index of a numerical range. -/
theorem find?_ofFn_firstIdx {α : Type*} {n : ℕ} (f : Fin n → α) (p : α → Bool) (t : ℕ → Bool)
    (ht : ∀ i (hi : i < n), t i = true ↔ p (f ⟨i, hi⟩) = true) :
    (List.ofFn f).find? p = if h : firstIdx (fun i => t i = true) n < n then
      some (f ⟨firstIdx (fun i => t i = true) n, h⟩) else none := by
  have hle : (List.ofFn f).findIdx p ≤ n := by
    simpa only [List.length_ofFn] using List.findIdx_le_length (xs := List.ofFn f) (p := p)
  have he : firstIdx (fun i => t i = true) n = (List.ofFn f).findIdx p := by
    refine firstIdx_eq_of hle (fun i hi hit => ?_) (fun hi => ?_)
    · have hn := List.not_of_lt_findIdx hi
      rw [List.getElem_ofFn] at hn
      exact Bool.false_ne_true (hn.symm.trans ((ht i (hi.trans_le hle)).1 hit))
    · have hp := List.findIdx_getElem (xs := List.ofFn f) (p := p)
        (w := by simpa only [List.length_ofFn] using hi)
      rw [List.getElem_ofFn] at hp
      exact (ht _ hi).2 hp
  rw [List.find?_eq_getElem?_findIdx, ← he, List.getElem?_ofFn]

/-- Reading a scanned chain's word from the encoded retained list. -/
theorem wordAt_impCandidate {e h N : ℕ} (Rs : List (List (Direction e h))) (hRs : Rs.length ≤ N)
    {i : ℕ} (hi : i < Rs.length * (e * (h * h))) :
    wordAt (e * (h * h)) N (listCode (e * (h * h)) N (Rs.map chainWord))
        (i / (e * (h * h))) =
      wordCode (e * (h * h)) N (chainWord (impCandidate Rs ⟨i, hi⟩).1) := by
  have hj := div_lt_of_lt_mul' hi
  rw [wordAt_listCode _ (by simpa using hRs) (hj.trans_le hRs), impCandidate_mk]
  simp [List.getD_eq_getElem?_getD, List.get_eq_getElem, List.getElem?_eq_getElem hj]

/-- The searched index gives the scanned letter index by taking its direction coordinate. -/
theorem letIdx_impCandidate {e h : ℕ} (Rs : List (List (Direction e h)))
    {i : ℕ} (hi : i < Rs.length * (e * (h * h))) :
    letIdx (dirLetter (impCandidate Rs ⟨i, hi⟩).2) = 2 * (i % (e * (h * h))) := by
  rw [impCandidate_mk]
  simp [dirLetter, letIdx]

end FPNormRank

end Counting
