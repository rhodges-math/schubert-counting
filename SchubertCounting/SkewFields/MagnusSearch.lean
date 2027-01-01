module

public import SchubertCounting.SkewFields.MagnusIndep
public import SchubertCounting.SkewFields.MagnusRuns
public import Mathlib.Data.Finset.Sort

/-! # The Magnus comparison with the identity

For a word `x` of length `L`, the coefficient of `[x]` at a monomial `μ` is the first entry of the
word column `N_μ β` (`SkewFields.wordCol`, `SkewFields.magnus_coeff_eq_wordCol`). Starting from
`β`, `SkewFields.colBasis x m` keeps independent word columns of exact length `m` by prepending
each index to the previous basis (`SkewFields.greedyBasis`). A row vanishes on all word columns
of length `m` exactly when it vanishes on this basis (`SkewFields.degTest_iff`).

Testing the first unit row on these bases detects the first nonzero positive degree `m ≤ L`, or
shows that every coefficient in degrees `1, …, L` vanishes, and then `[x] = 1` by the run
argument (`SkewFields.exists_magnus_coeff_ne_zero`). At degree `m`, `SkewFields.magnusDescend`
chooses the least index at each step whose row still detects a nonzero coefficient on the basis
for the remaining length; this spells the first monomial with nonzero coefficient
(`SkewFields.magnusDescend_spec`). The sign of that coefficient decides `1 < [x]` in the Magnus
order (`SkewFields.magnusPos_iff`). All arithmetic is over `ℤ`.
-/

@[expose] public section

namespace SkewFields

open NCSeries Matrix Finset

variable {ι : Type*} [LinearOrder ι]

/-- The word column `N_μ β` of a monomial `μ`. -/
def wordCol (x : List (ι × Bool)) (μ : List ι) : Fin (x.length + 1) → ℤ :=
  (μ.map (magnusMat x)).prod *ᵥ fun _ => 1

/-- The column of the empty monomial is `β`. -/
theorem wordCol_nil (x : List (ι × Bool)) : wordCol x [] = fun _ => 1 := by
  simp [wordCol]

/-- Prepending an index applies its transition matrix. -/
theorem wordCol_cons (x : List (ι × Bool)) (j : ι) (μ : List ι) :
    wordCol x (j :: μ) = magnusMat x j *ᵥ wordCol x μ := by
  simp [wordCol, Matrix.mulVec_mulVec]

/-- The coefficient of `[x]` at `μ` is the first entry of the word column. -/
theorem magnus_coeff_eq_wordCol (x : List (ι × Bool)) (μ : List ι) :
    (magnusSeries (FreeGroup.mk x)).coeff μ = wordCol x μ 0 :=
  magnus_coeff_eq x μ

/-- The first unit row. -/
def firstRow (x : List (ι × Bool)) : Fin (x.length + 1) → ℤ := fun t => if t = 0 then 1 else 0

omit [LinearOrder ι] in
/-- The first unit row reads the first entry. -/
theorem firstRow_dot (x : List (ι × Bool)) (v : Fin (x.length + 1) → ℤ) :
    firstRow x ⬝ᵥ v = v 0 := by
  simp [firstRow, dotProduct]

/-- A row times the column of `j :: μ` is the row times `N_j`, times the column of `μ`. -/
theorem dot_wordCol_cons (x : List (ι × Bool)) (r : Fin (x.length + 1) → ℤ) (j : ι)
    (μ : List ι) : r ⬝ᵥ wordCol x (j :: μ) = (r ᵥ* magnusMat x j) ⬝ᵥ wordCol x μ := by
  rw [wordCol_cons, dotProduct_mulVec]

variable [Fintype ι]

/-- The indices in increasing order. -/
def allIdx : List ι := (Finset.univ : Finset ι).sort (· ≤ ·)

/-- Every index occurs in `allIdx`. -/
theorem mem_allIdx (j : ι) : j ∈ (allIdx : List ι) := by
  simp [allIdx]

/-- Bases of the spans of the word columns of exact length `m`. -/
def colBasis (x : List (ι × Bool)) : ℕ → List (Fin (x.length + 1) → ℤ)
  | 0 => [fun _ => 1]
  | m + 1 =>
    let B := colBasis x m
    greedyBasis (allIdx.flatMap fun j => B.map (magnusMat x j *ᵥ ·))

/-- The basis consists of word columns of length `m`. -/
theorem mem_colBasis {x : List (ι × Bool)} {m : ℕ} {b : Fin (x.length + 1) → ℤ}
    (hb : b ∈ colBasis x m) : ∃ μ : List ι, μ.length = m ∧ b = wordCol x μ := by
  induction m generalizing b with
  | zero =>
    simp only [colBasis, List.mem_singleton] at hb
    exact ⟨[], rfl, by rw [hb, wordCol_nil]⟩
  | succ m ih =>
    have := (greedyBasis_spec _).2.1 b hb
    simp only [List.mem_flatMap, List.mem_map] at this
    obtain ⟨j, -, c, hc, rfl⟩ := this
    obtain ⟨μ, hμ, rfl⟩ := ih hc
    exact ⟨j :: μ, by simp [hμ], (wordCol_cons x j μ).symm⟩

/-- A row vanishing on the basis vanishes on every word column of length `m`. -/
theorem dot_wordCol_eq_zero {x : List (ι × Bool)} {m : ℕ} {r : Fin (x.length + 1) → ℤ}
    (hr : ∀ b ∈ colBasis x m, r ⬝ᵥ b = 0) {μ : List ι} (hμ : μ.length = m) :
    r ⬝ᵥ wordCol x μ = 0 := by
  induction m generalizing r μ with
  | zero =>
    rw [List.length_eq_zero_iff] at hμ
    subst hμ
    exact hr _ (by simp [colBasis, wordCol_nil])
  | succ m ih =>
    obtain ⟨j, ν, rfl⟩ := List.exists_cons_of_length_eq_add_one hμ
    rw [wordCol_cons, dotProduct_mulVec]
    refine ih (fun b hb => ?_) (by simpa using hμ)
    rw [← dotProduct_mulVec]
    refine (greedyBasis_spec _).2.2 r hr _ ?_
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨j, mem_allIdx j, b, hb, rfl⟩

/-- Does the row `r` detect a nonzero word column of length `m`? -/
def degTest (x : List (ι × Bool)) (r : Fin (x.length + 1) → ℤ) (m : ℕ) : Bool :=
  (colBasis x m).any fun b => r ⬝ᵥ b != 0

/-- The test detects exactly a nonzero word column of length `m` under the row. -/
theorem degTest_iff {x : List (ι × Bool)} {r : Fin (x.length + 1) → ℤ} {m : ℕ} :
    degTest x r m = true ↔ ∃ μ : List ι, μ.length = m ∧ r ⬝ᵥ wordCol x μ ≠ 0 := by
  constructor
  · intro h
    simp only [degTest, List.any_eq_true, bne_iff_ne] at h
    obtain ⟨b, hb, hrb⟩ := h
    obtain ⟨μ, hμ, rfl⟩ := mem_colBasis hb
    exact ⟨μ, hμ, hrb⟩
  · rintro ⟨μ, hμ, hne⟩
    by_contra h
    simp only [degTest, List.any_eq_true, bne_iff_ne, not_exists, not_and, not_not] at h
    exact hne (dot_wordCol_eq_zero (fun b hb => by simpa using h b hb) hμ)

/-- The indices whose transition keeps a nonzero word column of length `k` detected. -/
def nextSet (x : List (ι × Bool)) (r : Fin (x.length + 1) → ℤ) (k : ℕ) : Finset ι :=
  Finset.univ.filter fun j => degTest x (r ᵥ* magnusMat x j) k = true

/-- The greedy descent: at each step the least index keeping a nonzero coefficient. -/
def magnusDescend (x : List (ι × Bool)) : (Fin (x.length + 1) → ℤ) → ℕ → List ι
  | _, 0 => []
  | r, k + 1 =>
    if h : (nextSet x r k).Nonempty then
      (nextSet x r k).min' h :: magnusDescend x (r ᵥ* magnusMat x ((nextSet x r k).min' h)) k
    else []

/-- **The descent spells the first monomial of length `k` with nonzero coefficient.** -/
theorem magnusDescend_spec {x : List (ι × Bool)} (k : ℕ) {r : Fin (x.length + 1) → ℤ}
    (h : degTest x r k = true) : (magnusDescend x r k).length = k ∧
      r ⬝ᵥ wordCol x (magnusDescend x r k) ≠ 0 ∧
      ∀ μ : List ι, μ.length = k → List.Lex (· < ·) μ (magnusDescend x r k) →
        r ⬝ᵥ wordCol x μ = 0 := by
  induction k generalizing r with
  | zero =>
    obtain ⟨μ, hμ, hne⟩ := degTest_iff.1 h
    rw [List.length_eq_zero_iff] at hμ
    subst hμ
    exact ⟨rfl, hne, fun μ _ hlex => absurd hlex (by simp [magnusDescend])⟩
  | succ k ih =>
    obtain ⟨μ, hμ, hne⟩ := degTest_iff.1 h
    obtain ⟨j, ν, rfl⟩ := List.exists_cons_of_length_eq_add_one hμ
    have hne' : (nextSet x r k).Nonempty := ⟨j, by
      simp only [nextSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [dot_wordCol_cons] at hne
      exact degTest_iff.2 ⟨ν, by simpa using hμ, hne⟩⟩
    set j₀ := (nextSet x r k).min' hne' with hj₀
    have hj₀m : degTest x (r ᵥ* magnusMat x j₀) k = true := by
      have := Finset.min'_mem _ hne'
      simp only [nextSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    obtain ⟨h1, h2, h3⟩ := ih hj₀m
    have hd : magnusDescend x r (k + 1) = j₀ :: magnusDescend x (r ᵥ* magnusMat x j₀) k := by
      rw [magnusDescend]
      split_ifs
      rfl
    rw [hd]
    refine ⟨by simp [h1], by rwa [dot_wordCol_cons], fun μ hμ hlex => ?_⟩
    obtain ⟨j', μ', rfl⟩ := List.exists_cons_of_length_eq_add_one hμ
    rw [dot_wordCol_cons]
    cases hlex with
    | cons hl => exact h3 μ' (by simpa using hμ) hl
    | rel hlt =>
      have hnot : j' ∉ nextSet x r k := fun hm =>
        absurd (Finset.min'_le _ _ hm) (not_le.2 hlt)
      simp only [nextSet, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      by_contra hz
      exact hnot (degTest_iff.2 ⟨μ', by simpa using hμ, hz⟩)

end SkewFields
