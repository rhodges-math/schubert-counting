module

public import SchubertCounting.SkewFields.MagnusAutomaton
public import SchubertCounting.LinearProgramming.Matrix.Gram
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.Data.List.GetD

/-! # Independence of integer vectors by Gram determinants

The span tests of the Magnus comparison keep a list `B` of independent integer vectors of length
`D`. A candidate `c` is independent of `B` exactly when the Gram determinant of `B ++ [c]` is
nonzero (`SkewFields.leadMinor_gram_ne_zero_iff`). Since the Gram matrix of independent rows has
positive leading principal minors, fraction-free elimination without pivoting
(`LinearProgramming.bareiss`) computes this determinant exactly over the integers
(`SkewFields.indepTest_iff`). Its entries are minors of the Gram matrix, bounded by Hadamard's
inequality.

If `c` is rejected, it is a rational combination of `B`, so every integer row vanishing on `B`
vanishes on `c` (`SkewFields.dot_eq_zero_of_not_indep`). The greedy pass `SkewFields.greedyBasis`
keeps the independent candidates; a row vanishing on the kept vectors vanishes on all candidates
(`SkewFields.greedyBasis_spec`).
-/

@[expose] public section

namespace SkewFields

open LinearProgramming Matrix

variable {D : ℕ}

/-- A list of integer vectors as the rows of an `ℕ`-indexed matrix (zero outside). -/
def rowsOf (B : List (Fin D → ℤ)) (a t : ℕ) : ℤ := if h : t < D then (B.getD a 0) ⟨t, h⟩ else 0

/-- The vectors of `B` are linearly independent over `ℚ`. -/
def IndepList (B : List (Fin D → ℤ)) : Prop := RowsIndep (rowsOf B) B.length D

/-- The independence test: the Gram determinant of `B ++ [c]`, computed by fraction-free
elimination, is nonzero. -/
def indepTest (B : List (Fin D → ℤ)) (c : Fin D → ℤ) : Bool :=
  decide ((bareiss (gram (rowsOf (B ++ [c])) D) (B.length + 1)).2 ≠ 0)

/-- Independence depends only on the first `m` rows. -/
theorem rowsIndep_congr {R R' : ℕ → ℕ → ℤ} {m N : ℕ} (h : ∀ a < m, ∀ t, R a t = R' a t) :
    RowsIndep R m N ↔ RowsIndep R' m N := by
  unfold RowsIndep
  have : ∀ (x : Fin m → ℚ) (j : Fin N), ∑ a : Fin m, x a * (R a j : ℚ) =
      ∑ a : Fin m, x a * (R' a j : ℚ) := fun x j =>
    Finset.sum_congr rfl fun a _ => by rw [h a a.2 j]
  simp only [this]

/-- A nonzero Gram minor gives independent rows. -/
theorem rowsIndep_of_leadMinor_ne_zero {R : ℕ → ℕ → ℤ} {m N : ℕ}
    (h : leadMinor (gram R N) m ≠ 0) : RowsIndep R m N := by
  intro x hx
  have hdet : (Matrix.of fun a b : Fin m => ((gram R N a b : ℤ) : ℚ)).det ≠ 0 := by
    change leadMinor (fun a b => ((gram R N a b : ℤ) : ℚ)) m ≠ 0
    rw [← leadMinor_intCast]
    exact Int.cast_ne_zero.2 h
  refine eq_zero_of_vecMul_eq_zero hdet (funext fun b => ?_)
  simp only [vecMul, dotProduct, Matrix.of_apply, gram, Pi.zero_apply]
  push_cast
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  simp only [← mul_assoc]
  rw [← Finset.sum_mul, hx j, zero_mul]

/-- The Gram determinant is nonzero exactly for independent rows. -/
theorem leadMinor_gram_ne_zero_iff {R : ℕ → ℕ → ℤ} {m N : ℕ} :
    leadMinor (gram R N) m ≠ 0 ↔ RowsIndep R m N :=
  ⟨rowsIndep_of_leadMinor_ne_zero, fun h => (gram_leadMinor_pos h le_rfl).ne'⟩

/-- Appending vectors keeps the earlier rows. -/
theorem rowsOf_append {B C : List (Fin D → ℤ)} {a : ℕ} (ha : a < B.length) (t : ℕ) :
    rowsOf (B ++ C) a t = rowsOf B a t := by
  simp only [rowsOf, List.getD_append _ _ _ _ ha]

/-- **The independence test is correct** when `B` is independent. -/
theorem indepTest_iff {B : List (Fin D → ℤ)} (hB : IndepList B) (c : Fin D → ℤ) :
    indepTest B c = true ↔ IndepList (B ++ [c]) := by
  have hB' : RowsIndep (rowsOf (B ++ [c])) B.length D :=
    (rowsIndep_congr fun a ha t => rowsOf_append ha t).2 hB
  have hlead : ∀ l, 1 ≤ l → l < B.length + 1 → leadMinor (gram (rowsOf (B ++ [c])) D) l ≠ 0 :=
    fun l _ hl => (gram_leadMinor_pos hB' (by omega)).ne'
  rw [indepTest, decide_eq_true_iff, (bareiss_int_eq_borderedMinor _ _ hlead).2,
    leadMinor_gram_ne_zero_iff, IndepList, List.length_append, List.length_singleton]

/-- A rejected candidate is a rational combination of `B`. -/
theorem exists_comb_of_not_indep {B : List (Fin D → ℤ)} (hB : IndepList B) {c : Fin D → ℤ}
    (hc : ¬IndepList (B ++ [c])) : ∃ y : Fin B.length → ℚ,
      ∀ t : Fin D, (c t : ℚ) = ∑ a, y a * (rowsOf B a t : ℚ) := by
  rw [IndepList, List.length_append, List.length_singleton] at hc
  unfold RowsIndep at hc
  simp only [not_forall] at hc
  obtain ⟨x, hx, hx0⟩ := hc
  have hlast : x (Fin.last B.length) ≠ 0 := by
    intro h0
    apply hx0
    have := hB (fun a => x a.castSucc) fun j => by
      have := hx j
      rw [Fin.sum_univ_castSucc, h0, zero_mul, add_zero] at this
      rw [← this]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.val_castSucc, rowsOf_append a.2]
    funext a
    refine Fin.lastCases h0 (fun a => congrFun this a) a
  refine ⟨fun a => -x a.castSucc / x (Fin.last B.length), fun t => ?_⟩
  have h := hx t
  rw [Fin.sum_univ_castSucc] at h
  have hcl : rowsOf (B ++ [c]) (Fin.last B.length) t = c t := by
    simp [rowsOf, t.2]
  simp only [Fin.val_last] at hcl
  rw [show ((Fin.last B.length : Fin (B.length + 1)) : ℕ) = B.length from rfl, hcl] at h
  have hsum : ∑ a : Fin B.length, x a.castSucc * (rowsOf (B ++ [c]) a.castSucc t : ℚ) =
      ∑ a : Fin B.length, x a.castSucc * (rowsOf B a t : ℚ) :=
    Finset.sum_congr rfl fun a _ => by rw [Fin.val_castSucc, rowsOf_append a.2]
  rw [hsum] at h
  have hq : ∑ a : Fin B.length, -x a.castSucc / x (Fin.last B.length) * (rowsOf B a t : ℚ) =
      -(∑ a : Fin B.length, x a.castSucc * (rowsOf B a t : ℚ)) / x (Fin.last B.length) := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hq, eq_div_iff hlast]
  linear_combination h

/-- A row vanishing on `B` vanishes on every rejected candidate. -/
theorem dot_eq_zero_of_not_indep {B : List (Fin D → ℤ)} (hB : IndepList B) {c : Fin D → ℤ}
    (hc : ¬IndepList (B ++ [c])) (r : Fin D → ℤ) (hr : ∀ b ∈ B, r ⬝ᵥ b = 0) : r ⬝ᵥ c = 0 := by
  obtain ⟨y, hy⟩ := exists_comb_of_not_indep hB hc
  have hrow : ∀ a : Fin B.length, ∑ t : Fin D, (r t : ℚ) * (rowsOf B a t : ℚ) = 0 := by
    intro a
    have := hr (B.getD a 0) (by rw [List.getD_eq_getElem _ _ a.2]; exact List.getElem_mem _)
    simp only [dotProduct] at this
    simp only [rowsOf, Fin.is_lt, dite_true, Fin.eta]
    exact_mod_cast this
  have : ((r ⬝ᵥ c : ℤ) : ℚ) = 0 := by
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [← mul_zero (y a), ← hrow a, Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  exact_mod_cast this

/-- Add a candidate if it passes the independence test. -/
def greedyIns (B : List (Fin D → ℤ)) (c : Fin D → ℤ) : List (Fin D → ℤ) :=
  if indepTest B c then B ++ [c] else B

/-- The greedy pass: the candidates independent of the earlier kept ones. -/
def greedyBasis (cs : List (Fin D → ℤ)) : List (Fin D → ℤ) := cs.foldl greedyIns []

/-- The greedy pass from an independent list `B`. -/
theorem foldl_greedyIns (cs : List (Fin D → ℤ)) {B : List (Fin D → ℤ)} (hB : IndepList B) :
    IndepList (cs.foldl greedyIns B) ∧ (∀ b ∈ cs.foldl greedyIns B, b ∈ B ∨ b ∈ cs) ∧
      ∀ r : Fin D → ℤ, (∀ b ∈ cs.foldl greedyIns B, r ⬝ᵥ b = 0) →
        (∀ b ∈ B, r ⬝ᵥ b = 0) ∧ ∀ c ∈ cs, r ⬝ᵥ c = 0 := by
  induction cs generalizing B with
  | nil => exact ⟨hB, fun b hb => Or.inl hb, fun r hr => ⟨hr, by simp⟩⟩
  | cons c cs ih =>
    have hB1 : IndepList (greedyIns B c) := by
      unfold greedyIns
      split_ifs with h
      · exact (indepTest_iff hB c).1 h
      · exact hB
    obtain ⟨h1, h2, h3⟩ := ih hB1
    refine ⟨h1, fun b hb => ?_, fun r hr => ?_⟩
    · rcases h2 b hb with h | h
      · unfold greedyIns at h
        split_ifs at h
        · rcases List.mem_append.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (by simp at h; simp [h])
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · obtain ⟨hB1r, hcs⟩ := h3 r hr
      have hBr : ∀ b ∈ B, r ⬝ᵥ b = 0 := fun b hb => hB1r b (by
        unfold greedyIns; split_ifs
        · exact List.mem_append_left _ hb
        · exact hb)
      refine ⟨hBr, fun c' hc' => ?_⟩
      rcases List.mem_cons.1 hc' with rfl | hc'
      · by_cases h : indepTest B c' = true
        · exact hB1r c' (by simp [greedyIns, h])
        · exact dot_eq_zero_of_not_indep hB (fun h' => h ((indepTest_iff hB c').2 h')) r hBr
      · exact hcs c' hc'

/-- **The greedy basis**: independent, made of candidates, and a row vanishing on it vanishes on
every candidate. -/
theorem greedyBasis_spec (cs : List (Fin D → ℤ)) :
    IndepList (greedyBasis cs) ∧ (∀ b ∈ greedyBasis cs, b ∈ cs) ∧
      ∀ r : Fin D → ℤ, (∀ b ∈ greedyBasis cs, r ⬝ᵥ b = 0) → ∀ c ∈ cs, r ⬝ᵥ c = 0 := by
  have h0 : IndepList ([] : List (Fin D → ℤ)) := fun x _ => funext fun a => a.elim0
  obtain ⟨h1, h2, h3⟩ := foldl_greedyIns cs h0
  exact ⟨h1, fun b hb => (h2 b hb).resolve_left (by simp), fun r hr => (h3 r hr).2⟩

end SkewFields
