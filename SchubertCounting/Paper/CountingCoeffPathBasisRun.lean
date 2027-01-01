module

public import SchubertCounting.Paper.CountingCoeffPathBasisSpan

/-!
# Correctness of a scan using rank on independent lists

An encoded rank increase test only has to agree with extension of span when the
current list is independent. Every prefix of the exact scan satisfies that
hypothesis, including when rejected candidates have value zero.
-/

@[expose] public section

namespace Counting

open SkewFields SkewFP CanonFP OptFP FPNormRank LinearProgramming

variable {R M : Type*} [DivisionRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
  {g d : ℕ}

private theorem retainCoeffPaths_append {A : Type*} (test : List (List A) → List A → Bool)
    (xs ys acc : List (List A)) :
    retainScan test acc (xs ++ ys) = retainScan test (retainScan test acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, retainScan, ih, retainScan]

private theorem mem_of_retainCoeffPaths {A : Type*} (test : List (List A) → List A → Bool)
    (C P : List (List A)) {p : List A} (hp : p ∈ retainScan test P C) : p ∈ P ++ C := by
  induction C generalizing P with
  | nil => simpa [retainScan] using hp
  | cons c C ih =>
    unfold retainScan at hp
    split_ifs at hp
    · simpa only [List.append_assoc, List.cons_append, List.nil_append] using ih _ hp
    · exact List.mem_append.2 ((List.mem_append.1 (ih _ hp)).imp id (List.mem_cons_of_mem _))

/-- The span of an independently retained list is the span of the codes scanned.
Every returned word occurs among the candidate words. -/
theorem retainCoeffPathsS_spec (C : List (Word (Fin g))) (hDim : Module.finrank R M ≤ d)
    (ev : Word (Fin g) → M)
    (candidate : ℕ → List Bool) (testS : List Bool → List Bool → Bool)
    (hCode : ∀ i (hi : i < C.length), candidate i = wordCode g d C[i])
    (hTest : ∀ P p, P.length ≤ d → (∀ w ∈ P, w ∈ C) → p ∈ C →
      LinearIndependent R (evaluateCoeffPathList ev P) →
      (testS (listCode g d P) (wordCode g d p) = true ↔
        ev p ∉ coeffPathListSpan (R := R) ev P)) :
    ∃ B : List (Word (Fin g)), B.length ≤ d ∧
      retainScanS g d C.length candidate testS = listCode g d B ∧
      LinearIndependent R (evaluateCoeffPathList ev B) ∧
      coeffPathListSpan (R := R) ev B = coeffPathListSpan (R := R) ev C ∧
      ∀ p ∈ B, p ∈ C := by
  classical
  let test : List (Word (Fin g)) → Word (Fin g) → Bool :=
    fun P p => decide (ev p ∉ coeffPathListSpan (R := R) ev P)
  have hExact (P : List (Word (Fin g))) (p : Word (Fin g)) :
      test P p = true ↔ ev p ∉ coeffPathListSpan (R := R) ev P := decide_eq_true_iff
  let B := fun j => retainScan test [] (C.take j)
  let _ : IsEmpty (Fin ([] : List (Word (Fin g))).length) := inferInstanceAs (IsEmpty (Fin 0))
  have hi : LinearIndependent R (evaluateCoeffPathList ev []) := linearIndependent_empty_type
  have hI (j : ℕ) : LinearIndependent R (evaluateCoeffPathList ev (B j)) :=
    (retainCoeffPaths_spec ev test hExact (C.take j) [] hi).1
  have hBD (j : ℕ) : (B j).length ≤ d := by
    have h := (hI j).fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    exact h.trans hDim
  have hBC (j : ℕ) (p : Word (Fin g)) (hp : p ∈ B j) : p ∈ C := by
    have hm := mem_of_retainCoeffPaths test (C.take j) [] hp
    rw [List.nil_append] at hm
    exact (List.take_sublist j C).subset hm
  have hLoop (j : ℕ) (hj : j ≤ C.length) :
      retainScanS g d j candidate testS = listCode g d (B j) := by
    induction j with
    | zero => exact emptyRowsS_eq g d
    | succ j ih =>
      have hj' : j < C.length := by omega
      have ht : C.take (j + 1) = C.take j ++ [C[j]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj', Option.toList_some]
      rw [retainScanS, loopN_succ, ← retainScanS, ih hj'.le, hCode j hj']
      have hB : B (j + 1) = if test (B j) C[j] then B j ++ [C[j]] else B j := by
        simp only [B, ht, retainCoeffPaths_append, retainScan]
      have hE : testS (listCode g d (B j)) (wordCode g d C[j]) = test (B j) C[j] := by
        apply Bool.eq_iff_iff.mpr
        rw [hExact]
        exact hTest (B j) C[j] (hBD j) (hBC j) (List.getElem_mem hj') (hI j)
      rw [hE, hB]
      split_ifs with h
      · have hb := hBD (j + 1)
        rw [hB, ite_eq_left h, List.length_append, List.length_singleton] at hb
        exact appendWordS_listCode (B j) (by omega) C[j]
      · rfl
  refine ⟨B C.length, hBD _, hLoop _ le_rfl, hI _, ?_, hBC _⟩
  have h := (retainCoeffPaths_spec ev test hExact (C.take C.length) [] hi).2
  simpa only [B, List.take_length, List.nil_append] using h

end Counting
